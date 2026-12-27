import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s38281 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211577) (lf 57349) (lf 57349)) (node (lf 11611185285) (lf 95667712540696) (lf 11611185285) (lf 11611185285)) (node (lf 869299194305118384) (lf 1130534357749841932) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 17248821471) (lf 8560117987306438590472) (lf 17248821471) (lf 17248821471))) (node (node (lf 7305658333200028598407) (lf 3375473) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 90673421238059478307651596) (lf 117659958689846) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128107132035269) (lf 891797948437413910) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781959) (lf 9076680871163843870740) (lf 16577781959) (lf 16577781959))) (node (node (lf 7748434236364146507923) (lf 14362001443) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 7379409283991684235292) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436448841) (lf 1044931880975925296) (lf 5436448841) (lf 5436448841)) (node (lf 2023543) (lf 6789194543922755797030) (lf 2023543) (lf 2023543))) (node (node (lf 31337759301641) (lf 1144001175226966046) (lf 31337759301641) (lf 31337759301641)) (node (lf 516123) (lf 9371954894725486215220) (lf 516123) (lf 516123)) (node (lf 1745049) (lf 1130531063778312272) (lf 1745049) (lf 1745049)) (node (lf 141304291655872) (lf 8560226107782356140102) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 1335435) (lf 3293509) (lf 1335435) (lf 1335435)) (node (lf 12282290311) (lf 109961632350236) (lf 12282290311) (lf 12282290311)) (node (lf 55531042086981) (lf 891797947900542990) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990887) (lf 9076734907762302648328) (lf 1990887) (lf 1990887))) (node (node (lf 9597722763) (lf 3391869) (lf 9597722763) (lf 9597722763)) (node (lf 61026184060971) (lf 123158993305676) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928820162635) (lf 1130500274499485732) (lf 59928820162635) (lf 59928820162635)) (node (lf 893005) (lf 7305658333195195957270) (lf 893005) (lf 893005))) (node (node (lf 117108525703317) (lf 783715955561054232) (lf 117108525703317) (lf 117108525703317)) (node (lf 65424767508503) (lf 7527172387765978988572) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327135043605) (lf 1130511270958104632) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310192311) (lf 7674737344151785357360) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 237595) (lf 878307492130979886) (lf 237595) (lf 237595)) (node (lf 2056363) (lf 738675560167014408) (lf 2056363) (lf 2056363)) (node (lf 1810587) (lf 1108013062084804712) (lf 1810587) (lf 1810587)) (node (lf 3260681) (lf 1153052360450097232) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9463472261) (lf 3490125) (lf 9463472261) (lf 9463472261)) (node (lf 12416589989) (lf 139648580960286) (lf 12416589989) (lf 12416589989)) (node (lf 12027736550504451858498) (lf 1130493676355878932) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7852564549) (lf 1153035863212032012) (lf 7852564549) (lf 7852564549))) (node (node (lf 112710479093893) (lf 10201096216) (lf 112710479093893) (lf 112710479093893)) (node (lf 7010555477762724118670) (lf 6715326495137909162008) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323533) (lf 1130537657895387172) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718439) (lf 7674737329858134196246) (lf 17114718439) (lf 17114718439))) (node (node (lf 47830836387863) (lf 878297595318222876) (lf 47830836387863) (lf 47830836387863)) (node (lf 1515577) (lf 7822284265248361283614) (lf 1515577) (lf 1515577)) (node (lf 134704470204565) (lf 140754334187576) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443580601) (lf 8560172056890246201400) (lf 16443580601) (lf 16443580601))) (node (node (lf 1302559) (lf 954863187500105782) (lf 1302559) (lf 1302559)) (node (lf 12953559197) (lf 1044920334828765192) (lf 12953559197) (lf 12953559197)) (node (lf 6241820749) (lf 1130538762373087342) (lf 6241820749) (lf 6241820749)) (lf 3522845))) (node (node (node (lf 1543626759) (lf 3490139) (lf 1543626759) (lf 1543626759)) (node (lf 3154485291) (lf 116559910174766) (lf 3154485291) (lf 3154485291)) (node (lf 44535120437257) (lf 1130533258775068692) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986815079) (lf 1153003977911222292) (lf 7986815079) (lf 7986815079))) (node (node (lf 96217938911371) (lf 12215148598) (lf 96217938911371) (lf 96217938911371)) (node (lf 3691421747) (lf 7379517368183718068248) (lf 3691421747) (lf 3691421747)) (node (lf 16040845521) (lf 1130533259983028262) (lf 16040845521) (lf 16040845521)) (node (lf 7986913395) (lf 8707655926492527198244) (lf 7986913395) (lf 7986913395))) (node (node (lf 118208171532435) (lf 878296495940796446) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416639129) (lf 7822320301741961707564) (lf 12416639129) (lf 12416639129)) (node (lf 118211661586583) (lf 140754334285892) (lf 118211661586583) (lf 118211661586583)) (node (lf 1720444884563640414) (lf 1153056756886061112) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 6509797401) (lf 963880277192015939) (lf 6509797401) (lf 6509797401)) (node (lf 12953575599) (lf 747682759690207244) (lf 12953575599) (lf 12953575599)) (node (lf 8523604055) (lf 6124994647185017716744) (lf 8523604055) (lf 8523604055)) (lf 3309863)))) (node (node (node (node (lf 548871) (lf 3391803) (lf 548871) (lf 548871)) (node (lf 15369281669) (lf 109961363914776) (lf 15369281669) (lf 15369281669)) (node (lf 1153027620231119024) (lf 140754333827084) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1153045214564942032) (lf 7674728314962298044424) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9740205143286557491204) (lf 3195253) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 103915728511141) (lf 112163071557696) (lf 103915728511141) (lf 103915728511141)) (node (lf 128106595131529) (lf 1044920335768289302) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 1153030366190682132) (lf 1908841) (lf 1908841))) (node (node (lf 29139004497941) (lf 15033720928) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025317) (lf 7379472334386467536924) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027432137) (lf 1130533260654116912) (lf 14027432137) (lf 14027432137)) (node (lf 13798700558169410289718) (lf 8560226090190170095654) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 3825410057) (lf 819749701120606252) (lf 3825410057) (lf 3825410057)) (node (lf 1548467) (lf 7896125297933001785398) (lf 1548467) (lf 1548467)) (node (lf 1646745) (lf 1130534362313244752) (lf 1646745) (lf 1646745)) (node (lf 3219847) (lf 8707908146763358076998) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 123155772080156) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115941660810297348) (lf 1044920335231418382) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 1153049057083326472) (lf 1925315) (lf 1925315))) (node (node (lf 13624270987) (lf 3506557) (lf 13624270987) (lf 13624270987)) (node (lf 25841409253391) (lf 139652204838996) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162573) (lf 1130511269615927332) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307900154029) (lf 9076590800270807924758) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 99516339626117) (lf 878307490654584856) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407855654) (lf 7822194193255813709854) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726246480931749908) (lf 1130517868027969592) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023669) (lf 1153035865627951152) (lf 2023669) (lf 2023669))) (node (node (lf 1302683) (lf 954858789453594670) (lf 1302683) (lf 1302683)) (node (lf 4362575925) (lf 792718755695558664) (lf 4362575925) (lf 4362575925)) (node (lf 1826971) (lf 1071986461069115419) (lf 1826971) (lf 1826971)) (node (lf 3195149) (lf 9076861061328427384936) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000375941) (lf 3424597) (lf 10000375941) (lf 10000375941)) (node (lf 15637880997) (lf 105564659515436) (lf 15637880997) (lf 15637880997)) (node (lf 14430052551) (lf 792718756500865044) (lf 14430052551) (lf 14430052551)) (node (lf 16443580645) (lf 7674584203072756809742) (lf 16443580645) (lf 16443580645))) (node (node (lf 918820095354028164) (lf 13087506460) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1450033) (lf 7379472332187444281368) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132676) (lf 792724804284579878) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449976937) (lf 8707800033984021921814) (lf 7449976937) (lf 7449976937))) (node (node (lf 84022336846697872777953286) (lf 864776894858919964) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35737953542169) (lf 7896125284738862252062) (lf 35737953542169) (lf 35737953542169)) (node (lf 12618104422856248672326) (lf 936856485035114564) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2105529) (lf 7674737348549831868472) (lf 2105529) (lf 2105529))) (node (node (lf 855771350710796430) (lf 1144014371850010678) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564735) (lf 1071941932593037320) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 140753864188020) (lf 6241755165) (lf 6241755165)) (lf 3211553))) (node (node (node (lf 4764917767) (lf 3490145) (lf 4764917767) (lf 4764917767)) (node (lf 15772000427) (lf 100067638165556) (lf 15772000427) (lf 15772000427)) (node (lf 12101532526851584983048) (lf 1130537656821645332) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7449927751) (lf 8707655917696434176020) (lf 7449927751) (lf 7449927751))) (node (node (lf 10671480967) (lf 12885450816) (lf 10671480967) (lf 10671480967)) (node (lf 12282388627) (lf 7896071238244798824472) (lf 12282388627) (lf 12282388627)) (node (lf 16040681615) (lf 1130537658029604902) (lf 16040681615) (lf 16040681615)) (node (lf 16577880243) (lf 7674728330355460833316) (lf 16577880243) (lf 16577880243))) (node (node (lf 6715326495144419672198) (lf 819744752982736926) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288703129) (lf 7084369475098456277038) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101255893) (lf 1130531063107223622) (lf 15101255893) (lf 15101255893)) (node (lf 14093884494345342271550) (lf 9076689904751377694788) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 303139) (lf 963882476215304259) (lf 303139) (lf 303139)) (node (lf 12819292319) (lf 828747552983023628) (lf 12819292319) (lf 12819292319)) (node (lf 17114603743) (lf 7674521149379438624776) (lf 17114603743) (lf 17114603743)) (lf 3457325)))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 123155503644696) (lf 1368103) (lf 1368103)) (node (lf 614467) (lf 747682759824424974) (lf 614467) (lf 614467)) (node (lf 843843) (lf 1153029265873731592) (lf 843843) (lf 843843))) (node (node (lf 1188989885655097348) (lf 3162487) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 130304007577741) (lf 139650862661696) (lf 130304007577741) (lf 130304007577741)) (node (lf 8560226109437932765320) (lf 1071941933532561430) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908937) (lf 1153035863748902932) (lf 1908937) (lf 1908937))) (node (node (lf 83418980840614172431630340) (lf 17046986878) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424759956) (lf 6715425576528734748700) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728595) (lf 1098975076504469552) (lf 1728595) (lf 1728595)) (node (lf 17114783975) (lf 9076861025044543668262) (lf 17114783975) (lf 17114783975))) (node (node (lf 10268893321) (lf 918841537910636588) (lf 10268893321) (lf 10268893321)) (node (lf 1564851) (lf 9371909865326282195008) (lf 1564851) (lf 1564851)) (node (lf 778315) (lf 140751448268880) (lf 778315) (lf 778315)) (node (lf 3350935) (lf 8707908152260916215888) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3375433) (lf 2483101701) (lf 2483101701)) (node (lf 11208532105) (lf 98966650126366) (lf 11208532105) (lf 11208532105)) (node (lf 117111478853765) (lf 1071941932995690510) (lf 117111478853765) (lf 117111478853765)) (node (lf 8929278100447367282850) (lf 1153051256106614792) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42333143932939) (lf 3408255) (lf 42333143932939) (lf 42333143932939)) (node (lf 91277957943850287122169894) (lf 5829873772398985314328) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827885064449117683724) (lf 1130517866685792292) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307833036972) (lf 7674674279463350894614) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 7822122132367603810436) (lf 954870333587488792) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802102669463) (lf 7527082316872943042590) (lf 135802102669463) (lf 135802102669463)) (node (lf 117112149942421) (lf 1130533261190987832) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249001657) (lf 9076861030542101807152) (lf 17249001657) (lf 17249001657))) (node (node (lf 1946329101) (lf 819754099167117364) (lf 1946329101) (lf 1946329101)) (node (lf 4094074925) (lf 882780298318929928) (lf 4094074925) (lf 4094074925)) (node (lf 2056395) (lf 1130537662727225452) (lf 2056395) (lf 2056395)) (node (lf 3391763) (lf 1153052362329145452) (lf 3391763) (lf 3391763)))) (node (node (node (lf 13221666949) (lf 3408215) (lf 13221666949) (lf 13221666949)) (node (lf 15637815433) (lf 117659287601196) (lf 15637815433) (lf 15637815433)) (node (lf 1646665) (lf 1130511268542185492) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 1153052356020912142) (lf 15906676933) (lf 15906676933))) (node (node (lf 918828892453707908) (lf 11544059948) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4362477613) (lf 6715398552731947221016) (lf 4362477613) (lf 4362477613)) (node (lf 8707854107422429315212) (lf 1130511269750145062) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449944113) (lf 1153049058022850582) (lf 7449944113) (lf 7449944113))) (node (node (lf 87421443301523) (lf 918841536836894748) (lf 87421443301523) (lf 87421443301523)) (node (lf 1405158271937314840) (lf 7379508371979579588652) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 103367511432038389123694614) (lf 1062957274601717828) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056435) (lf 8560226100085774745656) (lf 2056435) (lf 2056435))) (node (node (lf 8191210140077751713934) (lf 954870336271843392) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523358271) (lf 1107970729612066824) (lf 8523358271) (lf 8523358271)) (node (lf 15101304989) (lf 5534689829625983565832) (lf 15101304989) (lf 15101304989)) (lf 3227941))) (node (node (node (lf 11208302727) (lf 3309923) (lf 11208302727) (lf 11208302727)) (node (lf 1417261) (lf 116560312827956) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 738675561106538518) (lf 110514274869385) (lf 110514274869385)) (node (lf 6912794663) (lf 7674674278363839266836) (lf 6912794663) (lf 6912794663))) (node (node (lf 1204243) (lf 13423370312) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 9371846792941266337816) (lf 1482805) (lf 1482805)) (node (lf 1071978771065159878) (lf 828759098861748272) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7852679253) (lf 8781587017975575740452) (lf 7852679253) (lf 7852679253))) (node (node (lf 7896026205551489900678) (lf 918821190502998046) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416622745) (lf 7379562416274619760686) (lf 12416622745) (lf 12416622745)) (node (lf 1843415) (lf 1130534361642156102) (lf 1843415) (lf 1843415)) (node (lf 9445881521099734106334) (lf 8781587035567761784900) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1400995) (lf 1008922877850550356) (lf 1400995) (lf 1400995)) (node (lf 17114325151) (lf 1130512367516958732) (lf 17114325151) (lf 17114325151)) (node (lf 14967038111) (lf 7674584199774221926408) (lf 14967038111) (lf 14967038111)) (lf 3244337)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 10847144907794593103878) (lf 95667980976156) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663171) (lf 828747553117241358) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 9076689871766028861448) (lf 1990885) (lf 1990885))) (node (node (lf 13490135177) (lf 3449251) (lf 13490135177) (lf 13490135177)) (node (lf 8707709976289488486540) (lf 123158724870216) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980235) (lf 140754333909014) (lf 13758980235) (lf 13758980235)) (node (lf 15906726091) (lf 1153051256911921172) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516339626131) (lf 878287699444989976) (lf 99516339626131) (lf 99516339626131)) (node (lf 1499191) (lf 7896026204447548293148) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 140749299908635) (lf 14430134419) (lf 14430134419)) (node (lf 16577781943) (lf 9076626843361478115376) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416393365) (lf 1144008874291871788) (lf 12416393365) (lf 12416393365)) (node (lf 1466539) (lf 698139315229851656) (lf 1466539) (lf 1466539)) (node (lf 1827037) (lf 1071984265065775208) (lf 1827037) (lf 1827037)) (node (lf 3547567) (lf 8781713142954398154832) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3375437) (lf 4630618117) (lf 4630618117)) (node (lf 15637815463) (lf 112160789856286) (lf 15637815463) (lf 15637815463)) (node (lf 8412634141899923931268) (lf 140754333843470) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 8707691942095406694412) (lf 7047258181) (lf 7047258181))) (node (node (lf 9887797121270128132100) (lf 3539327) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 131403519221927) (lf 7084252369413516525592) (lf 131403519221927) (lf 131403519221927)) (node (lf 112713566560397) (lf 1130533259848810532) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735087) (lf 8560172038198548529174) (lf 8523735087) (lf 8523735087))) (node (node (lf 7822230220957885309060) (lf 1143997876692082712) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076653869361651925142) (lf 7527091324072197799966) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14295802005) (lf 1130537659237564472) (lf 14295802005) (lf 14295802005)) (node (lf 17248985321) (lf 1153055656837546032) (lf 17248985321) (lf 17248985321))) (node (node (lf 990878240020267148) (lf 1008905283517022260) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 499757) (lf 891797947497889800) (lf 499757) (lf 499757)) (node (lf 6510321749) (lf 140753326931995) (lf 6510321749) (lf 6510321749)) (lf 3293463))) (node (node (node (lf 1006706695) (lf 3359067) (lf 1006706695) (lf 1006706695)) (node (lf 1044931881714614408) (lf 100067235512366) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 57729796874311) (lf 1130517865612050452) (lf 57729796874311) (lf 57729796874311)) (node (lf 15369543845) (lf 7674521155976508391444) (lf 15369543845) (lf 15369543845))) (node (node (lf 1215988393071165446) (lf 13087653934) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 12953460911) (lf 6715425574329711493144) (lf 12953460911) (lf 12953460911)) (node (lf 14027415695) (lf 1130517866820010022) (lf 14027415695) (lf 14027415695)) (node (lf 7315529777) (lf 7674593222366639472676) (lf 7315529777) (lf 7315529777))) (node (node (lf 118208171548823) (lf 1008913529384468508) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639157) (lf 7084369473998944649260) (lf 12416639157) (lf 12416639157)) (node (lf 14967038151) (lf 1098986071620747332) (lf 14967038151) (lf 14967038151)) (node (lf 208914994659388) (lf 1153049060304551992) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 4362330137) (lf 918844280247222307) (lf 4362330137) (lf 4362330137)) (node (lf 4228243487) (lf 698136016963354636) (lf 4228243487) (lf 4228243487)) (node (lf 1826911) (lf 7674512142180183867400) (lf 1826911) (lf 1826911)) (lf 3162407))) (node (node (node (lf 13355835527) (lf 3260777) (lf 13355835527) (lf 13355835527)) (node (lf 59926672416781) (lf 105565330604086) (lf 59926672416781) (lf 59926672416781)) (node (lf 15638012103) (lf 1130500273559961622) (lf 15638012103) (lf 15638012103)) (node (lf 15638257831) (lf 7305793440084505690132) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013707411) (lf 13691805772) (lf 12013707411) (lf 12013707411)) (node (lf 31339638464533) (lf 6346391615862070296604) (lf 31339638464533) (lf 31339638464533)) (node (lf 1071978771065127054) (lf 891809493645049904) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16443662517) (lf 8707908128071660404772) (lf 16443662517) (lf 16443662517))) (node (node (lf 13745439023113) (lf 963857187447791646) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515673) (lf 9371765743541136310324) (lf 1515673) (lf 1515673)) (node (lf 1843413) (lf 1130538759688732742) (lf 1843413) (lf 1843413)) (node (lf 17249067233) (lf 1153049061109858372) (lf 17249067233) (lf 17249067233))) (node (node (lf 10773132750418740527108) (lf 1144037461594194016) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 106115691389105) (lf 1130531059214909452) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843297) (lf 8707655911099364409352) (lf 1843297) (lf 1843297)) (lf 3424567))))) (node (node (node (node (node (lf 90117) (lf 3277113) (lf 90117) (lf 90117)) (node (lf 15369347237) (lf 98966247473176) (lf 15369347237) (lf 15369347237)) (node (lf 9445602264933595545776) (lf 1098963530625744908) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101305041) (lf 8707691939896383438856) (lf 15101305041) (lf 15101305041))) (node (node (lf 1122313) (lf 3408241) (lf 1122313) (lf 1122313)) (node (lf 97318390292645) (lf 123157516910646) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455598217) (lf 1130512368188047382) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781927) (lf 7674737328758622568468) (lf 16577781927) (lf 16577781927))) (node (node (lf 1220629) (lf 14362632278) (lf 1220629) (lf 1220629)) (node (lf 93091568025196665124454420) (lf 7895918118056491204636) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510223437) (lf 1130531061630828592) (lf 6510223437) (lf 6510223437)) (node (lf 69826975260727) (lf 8707655927592038826022) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1677893641) (lf 783720904101576748) (lf 1677893641) (lf 1677893641)) (node (lf 417835) (lf 7379562420672666271798) (lf 417835) (lf 417835)) (node (lf 1843401) (lf 1062963871671484496) (lf 1843401) (lf 1843401)) (node (lf 3162371) (lf 8707800060372300988486) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3342661) (lf 1597579) (lf 1597579)) (node (lf 15503646887) (lf 112160655638556) (lf 15503646887) (lf 15503646887)) (node (lf 46734412128261) (lf 1130512367651176462) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892547) (lf 1153035862943596552) (lf 1892547) (lf 1892547))) (node (node (lf 11476770955) (lf 3416479) (lf 11476770955) (lf 11476770955)) (node (lf 26941189316623) (lf 139651667968076) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388921869) (lf 828752501791981604) (lf 44535388921869) (lf 44535388921869)) (node (lf 892973) (lf 1153012774138593302) (lf 892973) (lf 892973))) (node (node (lf 99516071190661) (lf 810737553325326360) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424633258023) (lf 6641602572536254922782) (lf 65424633258023) (lf 65424633258023)) (node (lf 12544308438262509879364) (lf 891813891691561016) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9372058511608756486326) (lf 8560226095687728234544) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 253979) (lf 900815593925050414) (lf 253979) (lf 253979)) (node (lf 2056347) (lf 1130493675550572552) (lf 2056347) (lf 2056347)) (node (lf 1827027) (lf 1130538761970434152) (lf 1827027) (lf 1827027)) (node (lf 3293449) (lf 1153056758496673872) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000343173) (lf 3178833) (lf 10000343173) (lf 10000343173)) (node (lf 11879620745) (lf 95669054717996) (lf 11879620745) (lf 11879620745)) (node (lf 12027736542807803314182) (lf 747682760227078164) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852564517) (lf 9076861010750892507148) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552835717) (lf 13087473688) (lf 112711552835717) (lf 112711552835717)) (node (lf 8781505959783715651750) (lf 7379409281792660979736) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306960629957) (lf 1130538757407031332) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203773452463) (lf 8560181045397803286550) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 47832447000599) (lf 810733699330375708) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953558581) (lf 7896071241543333707806) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002017000365523092) (lf 891820483057057819) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007225) (lf 8707746009480191049784) (lf 2007225) (lf 2007225))) (node (node (lf 2080563215) (lf 954863182198366262) (lf 2080563215) (lf 2080563215)) (node (lf 12685058221) (lf 1130531058946473992) (lf 12685058221) (lf 12685058221)) (node (lf 761941) (lf 140753461534830) (lf 761941) (lf 761941)) (lf 3359007))) (node (node (node (lf 2617368583) (lf 3318163) (lf 2617368583) (lf 2617368583)) (node (lf 7181017131) (lf 117659421818926) (lf 7181017131) (lf 7181017131)) (node (lf 57729259970569) (lf 1071941933398343700) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274567) (lf 7674584206371291693076) (lf 7047274567) (lf 7047274567))) (node (node (lf 10671480971) (lf 12214362166) (lf 10671480971) (lf 10671480971)) (node (lf 12282405043) (lf 7379562404179991855128) (lf 12282405043) (lf 12282405043)) (node (lf 16040730767) (lf 1071947981182058534) (lf 16040730767) (lf 16040730767)) (node (lf 16577896691) (lf 1153018272636338212) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615985488007) (lf 783715955963707422) (lf 100615985488007) (lf 100615985488007)) (node (lf 1515703) (lf 7822338316140471222316) (lf 1515703) (lf 1515703)) (node (lf 135804116164759) (lf 936857584546742342) (lf 135804116164759) (lf 135804116164759)) (node (lf 1720444884563640382) (lf 7674737355146901635140) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 6510092317) (lf 963880284506996808) (lf 6510092317) (lf 6510092317)) (node (lf 12953575583) (lf 1130494775330652172) (lf 12953575583) (lf 12953575583)) (node (lf 6376054815) (lf 6789077433839769534472) (lf 6376054815) (lf 6376054815)) (lf 3326247)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440955) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 112160387203096) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620096901296) (lf 698140415144149006) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 843877) (lf 8560172030501967134728) (lf 843877) (lf 843877))) (node (node (lf 1188989884648439812) (lf 3277173) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 97318390243469) (lf 116561118134336) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638077641) (lf 1130531059885998102) (lf 15638077641) (lf 15638077641)) (node (lf 1621353597059760200) (lf 8560226080294565445652) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 46731190542357) (lf 15033172035) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322458773) (lf 7527046286976412385308) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101206733) (lf 1071953478740197424) (lf 15101206733) (lf 15101206733)) (node (lf 17114783987) (lf 8707800042780114944038) (lf 17114783987) (lf 17114783987))) (node (node (lf 84122774184073) (lf 878307491996762156) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548459) (lf 9371864823832450269238) (lf 1548459) (lf 1548459)) (node (lf 1008923978503880856) (lf 1098992668690514000) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 3227907) (lf 9076843028238220197958) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1089541) (lf 3260743) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 139648446742556) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115943859833552900) (lf 1130531059349127182) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925283) (lf 8781713103371979554824) (lf 1925283) (lf 1925283))) (node (node (lf 7453250302387237781643) (lf 3539325) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34637770711055) (lf 123159664394326) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928551661581) (lf 891802896575283236) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307833233612) (lf 1153018271696814102) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 117108525670533) (lf 900827138058944536) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730989123407855638) (lf 7895981169550786134046) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14295916741) (lf 1044936279022436408) (lf 14295916741) (lf 14295916741)) (node (lf 16577896633) (lf 1153049059767681072) (lf 16577896633) (lf 16577896633))) (node (node (lf 1269907) (lf 963865988708352046) (lf 1269907) (lf 1269907)) (node (lf 4362575917) (lf 1130500272620437512) (lf 4362575917) (lf 4362575917)) (node (lf 1728715) (lf 1071986464089030764) (lf 1728715) (lf 1728715)) (node (lf 3244301) (lf 1153051262549065832) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074117765) (lf 3473749) (lf 11074117765) (lf 11074117765)) (node (lf 15637717129) (lf 109962706092076) (lf 15637717129) (lf 15637717129)) (node (lf 13490512007) (lf 1130500273425743892) (lf 13490512007) (lf 13490512007)) (node (lf 15638241477) (lf 8707800029585975410702) (lf 15638241477) (lf 15638241477))) (node (node (lf 918828891447050372) (lf 10940039198) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35737416622125) (lf 7527046284777389129752) (lf 35737416622125) (lf 35737416622125)) (node (lf 8117504253868195217548) (lf 1130500274633703462) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976913) (lf 8781587010278994346006) (lf 7449976913) (lf 7449976913))) (node (node (lf 84023517438318590189256710) (lf 878307490923020316) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1405158271937331252) (lf 9371864810638310735902) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 12617996332616565440534) (lf 1130517868833275972) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1908921) (lf 8560181064089500958776) (lf 1908921) (lf 1908921))) (node (node (lf 999886538786652302) (lf 1144014369366499382) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592311) (lf 1130534357481406472) (lf 4362592311) (lf 4362592311)) (node (lf 761885) (lf 140754334679156) (lf 761885) (lf 761885)) (lf 3293473))) (node (node (node (lf 4765048839) (lf 3514795) (lf 4765048839) (lf 4765048839)) (node (lf 11745452171) (lf 105565196386356) (lf 11745452171) (lf 11745452171)) (node (lf 114912455614661) (lf 1130538756333289492) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927719) (lf 1153018271562596372) (lf 7449927719) (lf 7449927719))) (node (node (lf 11745222791) (lf 13087801408) (lf 11745222791) (lf 11745222791)) (node (lf 16308953267) (lf 9371810764144247308312) (lf 16308953267) (lf 16308953267)) (node (lf 14966907023) (lf 1130538757541249062) (lf 14966907023) (lf 14966907023)) (node (lf 16309182643) (lf 7674737337554715590692) (lf 16309182643) (lf 16309182643))) (node (node (lf 7895918115861830975622) (lf 819741998096760862) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526453) (lf 7379517380278345973806) (lf 12953526453) (lf 12953526453)) (node (lf 14430150857) (lf 1062958374113345606) (lf 14430150857) (lf 14430150857)) (node (lf 141304358953199) (lf 1153030369411907652) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 319523) (lf 963882483530252364) (lf 319523) (lf 319523)) (node (lf 17114325175) (lf 1130504670935449612) (lf 17114325175) (lf 17114325175)) (node (lf 15101321375) (lf 8559964864919107715080) (lf 15101321375) (lf 15101321375)) (lf 3359023)))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 139648178307096) (lf 56628540203047) (lf 56628540203047)) (node (lf 680003) (lf 1130494775464869902) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 7674737322161552801800) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10268778631) (lf 3252619) (lf 10268778631) (lf 10268778631)) (node (lf 130303739076749) (lf 112163608428616) (lf 130303739076749) (lf 130303739076749)) (node (lf 7181279307) (lf 1130534358420930582) (lf 7181279307) (lf 7181279307)) (node (lf 1925227) (lf 8707908119275567382548) (lf 1925227) (lf 1925227))) (node (node (lf 86321931657363) (lf 17046683715) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002839869819446395028) (lf 7084360458003596869660) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839167571) (lf 1130537658700693552) (lf 5839167571) (lf 5839167571)) (node (lf 17114783959) (lf 1153052357631524902) (lf 17114783959) (lf 17114783959))) (node (node (lf 12416393367) (lf 954857689941966892) (lf 12416393367) (lf 12416393367)) (node (lf 1564843) (lf 698134917183275016) (lf 1564843) (lf 1564843)) (node (lf 778267) (lf 140754334384208) (lf 778267) (lf 778267)) (node (lf 3449251) (lf 9003056057440805912656) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630585349) (lf 3408201) (lf 4630585349) (lf 4630585349)) (node (lf 15637733541) (lf 100066161770526) (lf 15637733541) (lf 15637733541)) (node (lf 117111747289221) (lf 1130534357884059662) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 1153052355618258952) (lf 1876069) (lf 1876069))) (node (node (lf 42334217805837) (lf 3441023) (lf 42334217805837) (lf 42334217805837)) (node (lf 91277957943850287122169870) (lf 6346382606463792283672) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939109294114947084) (lf 1044925283906158628) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1067481769849749676) (lf 1153022669743390742) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7822230220957885309074) (lf 963853888912908312) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135801968320663) (lf 7896017198347805163550) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832804037) (lf 1130534360702631992) (lf 14832804037) (lf 14832804037)) (node (lf 2023657) (lf 1153051258790969392) (lf 2023657) (lf 2023657))) (node (node (lf 85837127663780156267462668) (lf 900827139937992756) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094074909) (lf 882790748243132424) (lf 4094074909) (lf 4094074909)) (node (lf 1663131) (lf 1108015258624950299) (lf 1663131) (lf 1663131)) (node (lf 3277077) (lf 9076897092324469669996) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221798021) (lf 3424599) (lf 13221798021) (lf 13221798021)) (node (lf 15637880969) (lf 123156845821996) (lf 15637880969) (lf 15637880969)) (node (lf 44535120453701) (lf 891797948303196180) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676901) (lf 6789077440436839301140) (lf 15906676901) (lf 15906676901))) (node (node (lf 1171471) (lf 11543273516) (lf 1171471) (lf 1171471)) (node (lf 1369129474381430828) (lf 7084333434206809341976) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8707854109071898083468) (lf 891803996086911014) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449747505) (lf 9076861016248450646038) (lf 7449747505) (lf 7449747505))) (node (node (lf 100615582834835) (lf 954870333855924252) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288719541) (lf 7527082324569524437036) (lf 106115288719541) (lf 106115288719541)) (node (lf 14430134471) (lf 1130533261996294212) (lf 14430134471) (lf 14430134471)) (node (lf 2056427) (lf 8707800052675719594040) (lf 2056427) (lf 2056427))) (node (node (lf 2080612377) (lf 963875879145463872) (lf 2080612377) (lf 2080612377)) (node (lf 4228309039) (lf 1130538755527983112) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 6789068426640514777096) (lf 14832804045) (lf 14832804045)) (lf 3260709))) (node (node (node (lf 13355786375) (lf 3342691) (lf 13355786375) (lf 13355786375)) (node (lf 24741897609229) (lf 117659824472116) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027399367) (lf 747682760361295894) (lf 14027399367) (lf 14027399367)) (node (lf 16040927463) (lf 8560117993903508357140) (lf 16040927463) (lf 16040927463))) (node (node (lf 1543675923) (lf 13690830883) (lf 1543675923) (lf 1543675923)) (node (lf 31339638579237) (lf 7822338305145354944536) (lf 31339638579237) (lf 31339638579237)) (node (lf 999913480043151502) (lf 1130504673351368752) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7852679221) (lf 9002947946860493013028) (lf 7852679221) (lf 7852679221))) (node (node (lf 7896026205551422750854) (lf 918841536971112478) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953526425) (lf 7822239241346715402292) (lf 12953526425) (lf 12953526425)) (node (lf 15101255833) (lf 1098987171132375110) (lf 15101255833) (lf 15101255833)) (node (lf 9445881521099733975230) (lf 9076734940747651481668) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1466531) (lf 1008923970718318659) (lf 1466531) (lf 1466531)) (node (lf 1581121) (lf 936833944040112140) (lf 1581121) (lf 1581121)) (node (lf 2089183) (lf 8707601867903835865096) (lf 2089183) (lf 2089183)) (lf 3424565)))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 1335431) (lf 1335431)) (node (lf 10847144912192639614982) (lf 98966515908636) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1728707) (lf 1130504671069667342) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 1153030365385375752) (lf 1876163) (lf 1876163))) (node (node (lf 900803497552822404) (lf 3187075) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8707709974640019669132) (lf 139651399532616) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663115) (lf 747687708499165220) (lf 1663115) (lf 1663115)) (node (lf 16040943787) (lf 1153052356423565332) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108525670547) (lf 711652308504789016) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772796967) (lf 7379562406379015110684) (lf 31339772796967) (lf 31339772796967)) (node (lf 16309182611) (lf 140749300785200) (lf 16309182611) (lf 16309182611)) (node (lf 16577650871) (lf 1153022671488221232) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416393353) (lf 810743601377476654) (lf 12416393353) (lf 12416393353)) (node (lf 1466523) (lf 1130484879457419272) (lf 1466523) (lf 1466523)) (node (lf 1810643) (lf 1130534363923857512) (lf 1810643) (lf 1810643)) (node (lf 3178761) (lf 9003074071839315427408) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483200005) (lf 3391821) (lf 2483200005) (lf 2483200005)) (node (lf 12416508041) (lf 116558836432926) (lf 12416508041) (lf 12416508041)) (node (lf 8412670170696942895236) (lf 698140415546802196) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258149) (lf 7674737324360576057356) (lf 7047258149) (lf 7047258149))) (node (node (lf 95118293049483) (lf 107214463729699) (lf 95118293049483) (lf 95118293049483)) (node (lf 131403519221903) (lf 7379400274593406222360) (lf 131403519221903) (lf 131403519221903)) (node (lf 121510062301381) (lf 1071946881670430756) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114718443) (lf 8707745990788493377558) (lf 17114718443) (lf 17114718443))) (node (node (lf 1237015) (lf 711654507528044572) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 7896026205547059920926) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16443416725) (lf 1130538758749208632) (lf 16443416725) (lf 16443416725)) (node (lf 2105589) (lf 1153056756349190192) (lf 2105589) (lf 2105589))) (node (node (lf 990895282651873428) (lf 1144013272338382900) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 499741) (lf 1130512367248523272) (lf 499741) (lf 499741)) (node (lf 6510321741) (lf 140754334613612) (lf 6510321741) (lf 6510321741)) (lf 3326231))) (node (node (node (lf 1543577607) (lf 3391835) (lf 1543577607) (lf 1543577607)) (node (lf 1044936279761125512) (lf 105564793733166) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 44535120453641) (lf 1044920335634071572) (lf 44535120453641) (lf 44535120453641)) (node (lf 9003074085041038983332) (lf 8559964871516177481748) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1215997189164187654) (lf 12080930868) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 12953460909) (lf 7084360455804573614104) (lf 12953460909) (lf 12953460909)) (node (lf 14966988999) (lf 1044926383417786406) (lf 14966988999) (lf 14966988999)) (node (lf 7047094321) (lf 8707610890496253411364) (lf 7047094321) (lf 7047094321))) (node (node (lf 100615582834823) (lf 1144000075715338268) (lf 100615582834823) (lf 100615582834823)) (node (lf 12953526455) (lf 7896026213243641315372) (lf 12953526455) (lf 12953526455)) (node (lf 16577650887) (lf 1130537660042870852) (lf 16577650887) (lf 16577650887)) (node (lf 208914457788476) (lf 9076861034940148318264) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 6509813785) (lf 918844286085726280) (lf 6509813785) (lf 6509813785)) (node (lf 8523341871) (lf 698139315498287116) (lf 8523341871) (lf 8523341871)) (node (lf 6510338135) (lf 8559955857719852957704) (lf 6510338135) (lf 6510338135)) (lf 3211559))) (node (node (node (lf 11208417415) (lf 3309929) (lf 11208417415) (lf 11208417415)) (node (lf 59926403915789) (lf 109963377180726) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490512009) (lf 1130504671606538262) (lf 13490512009) (lf 13490512009)) (node (lf 16577847527) (lf 7674728321559367811092) (lf 16577847527) (lf 16577847527))) (node (node (lf 14161191059) (lf 14228414548) (lf 14161191059) (lf 14161191059)) (node (lf 64325255864357) (lf 6641539521041959993372) (lf 64325255864357) (lf 64325255864357)) (node (lf 1071978770662473870) (lf 1130512369932877872) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16443547829) (lf 9003074047650059616292) (lf 16443547829) (lf 16443547829))) (node (node (lf 31337759301653) (lf 1008895937332641822) (lf 31337759301653) (lf 31337759301653)) (node (lf 499763) (lf 7822284277342989189172) (lf 499763) (lf 499763)) (node (lf 15101239449) (lf 140750777180230) (lf 15101239449) (lf 15101239449)) (node (lf 17249067201) (lf 9003074065242245660740) (lf 17249067201) (lf 17249067201))) (node (node (lf 10773348923200854310916) (lf 85772107743256) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 141300197744817) (lf 1062934733606715404) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510338129) (lf 7231952413996934955016) (lf 6510338129) (lf 6510338129)) (lf 3506487))))) (node (node (node (node (node (lf 155653) (lf 3309881) (lf 155653) (lf 155653)) (node (lf 12148056197) (lf 100065759117336) (lf 12148056197) (lf 12148056197)) (node (lf 1153027620231151800) (lf 1130537656284774412) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17248821469) (lf 1153022668803866632) (lf 17248821469) (lf 17248821469))) (node (node (lf 40133852209159) (lf 3457393) (lf 40133852209159) (lf 40133852209159)) (node (lf 97318390292621) (lf 139650191573046) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638012101) (lf 936833944711200790) (lf 15638012101) (lf 15638012101)) (node (lf 15503777959) (lf 8560181044298291658772) (lf 15503777959) (lf 15503777959))) (node (node (lf 15944596496403) (lf 14362001475) (lf 15944596496403) (lf 15944596496403)) (node (lf 99517816152213) (lf 9371657643955939688476) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223433) (lf 1062946276330831899) (lf 6510223433) (lf 6510223433)) (node (lf 69826975031351) (lf 9076590809066900946982) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 3825410069) (lf 878297596391964716) (lf 3825410069) (lf 3825410069)) (node (lf 11584834534455200006170) (lf 7896107283534492270646) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101141145) (lf 1130533262801600592) (lf 15101141145) (lf 15101141145)) (node (lf 3187075) (lf 9076734941847163109446) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 3162439) (lf 1335443) (lf 1335443)) (node (lf 15503515783) (lf 116558702215196) (lf 15503515783) (lf 15503515783)) (node (lf 97926090784102505085681668) (lf 936833944174329870) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892515) (lf 8707908112678497615880) (lf 1892515) (lf 1892515))) (node (node (lf 13624254603) (lf 3441021) (lf 13624254603) (lf 13624254603)) (node (lf 61026184060967) (lf 117661971955796) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928820162629) (lf 1130504672546062372) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315497005) (lf 6789194535126662774806) (lf 7315497005) (lf 7315497005))) (node (node (lf 117108257235077) (lf 810731500307120152) (lf 117108257235077) (lf 117108257235077)) (node (lf 65424633159703) (lf 7084324430306089467934) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544200348022960848916) (lf 1130512370469748792) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 17249001717) (lf 8707800048277673082928) (lf 17249001717) (lf 17249001717))) (node (node (lf 221203) (lf 900827139535339566) (lf 221203) (lf 221203)) (node (lf 9224227824150015983770) (lf 747682759421771784) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827019) (lf 140753058881640) (lf 1827019) (lf 1827019)) (node (lf 3326217) (lf 8781713156148537688168) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074084997) (lf 3375445) (lf 11074084997) (lf 11074084997)) (node (lf 15637815461) (lf 98967589650476) (lf 15637815461) (lf 15637815461)) (node (lf 98531217821732469624815622) (lf 1130494775867523092) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6778560549) (lf 1153051256375050252) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552966797) (lf 10940022812) (lf 112711552966797) (lf 112711552966797)) (node (lf 8781505959783715651726) (lf 6715389545532692463640) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121509793800333) (lf 140748495478820) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718383) (lf 1153030366324899862) (lf 17114718383) (lf 17114718383))) (node (node (lf 30238650327059) (lf 819740898585133084) (lf 30238650327059) (lf 30238650327059)) (node (lf 31339772813337) (lf 9371810767442782191646) (lf 31339772813337) (lf 31339772813337)) (node (lf 1761367) (lf 891820488761327684) (lf 1761367) (lf 1761367)) (node (lf 2105577) (lf 9076680890955053170744) (lf 2105577) (lf 2105577))) (node (node (lf 86441664369572064459407374) (lf 963877534855512118) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12685058205) (lf 1062934733338279944) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 140754334629998) (lf 6241820701) (lf 6241820701)) (lf 3408159))) (node (node (node (lf 4764852231) (lf 3375457) (lf 4764852231) (lf 4764852231)) (node (lf 11745468587) (lf 123156980039726) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874249) (lf 1130534358286712852) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 8707601874500905631764) (lf 7047274535) (lf 7047274535))) (node (node (lf 11745222795) (lf 13087719478) (lf 11745222795) (lf 11745222795)) (node (lf 12148170899) (lf 7527136356769936703512) (lf 12148170899) (lf 12148170899)) (node (lf 16040681671) (lf 1130534359494672422) (lf 16040681671) (lf 16040681671)) (node (lf 16443662547) (lf 7674674287159932289060) (lf 16443662547) (lf 16443662547))) (node (node (lf 118208171532423) (lf 810737553727979550) (lf 118208171532423) (lf 118208171532423)) (node (lf 12416639129) (lf 8265060173910305767468) (lf 12416639129) (lf 12416639129)) (node (lf 135804116066455) (lf 1130517868967493702) (lf 135804116066455) (lf 135804116066455)) (node (lf 1720444884563509310) (lf 8560181070686570725444) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 6510092313) (lf 1144024264971190339) (lf 6510092313) (lf 6510092313)) (node (lf 17114341567) (lf 792718755963994124) (lf 17114341567) (lf 17114341567)) (node (lf 8523603999) (lf 7231799291609604079624) (lf 8523603999) (lf 8523603999)) (lf 3375405)))) (node (node (node (node (lf 1106053) (lf 3473723) (lf 1106053) (lf 1106053)) (node (lf 125906229502117) (lf 116558433779736) (lf 125906229502117) (lf 125906229502117)) (node (lf 565315) (lf 1130485979371716622) (lf 565315) (lf 565315)) (node (lf 942181) (lf 8707745983091911983112) (lf 942181) (lf 942181))) (node (node (lf 9740205143286557491204) (lf 3309941) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 130304007577765) (lf 117660629778496) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027399305) (lf 1062934734277804054) (lf 14027399305) (lf 14027399305)) (node (lf 1908967) (lf 8707800032884510294036) (lf 1908967) (lf 1908967))) (node (node (lf 46732801155093) (lf 15033983072) (lf 46732801155093) (lf 46732801155093)) (node (lf 6936804533563976614036) (lf 8264916049926136627228) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101206729) (lf 1130534360165761072) (lf 15101206729) (lf 15101206729)) (node (lf 16577880279) (lf 1153035864956862502) (lf 16577880279) (lf 16577880279))) (node (node (lf 101715094462613) (lf 900827139401121836) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548443) (lf 7896107289032050409536) (lf 1548443) (lf 1548443)) (node (lf 761931) (lf 1130537660848177232) (lf 761931) (lf 761931)) (node (lf 3293443) (lf 1153049061244076102) (lf 3293443) (lf 3293443)))) (node (node (node (lf 872488965) (lf 3293511) (lf 872488965) (lf 872488965)) (node (lf 11879637157) (lf 94568603549726) (lf 11879637157) (lf 11879637157)) (node (lf 117111747322053) (lf 1062934733740933134) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990851) (lf 9003074032256896827400) (lf 1990851) (lf 1990851))) (node (node (lf 1155085) (lf 3359103) (lf 1155085) (lf 1155085)) (node (lf 61026049777679) (lf 139652339056726) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947140) (lf 1130512369127571492) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307833233580) (lf 7231952421693516349462) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 117110136348821) (lf 918817891968114712) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730988573316399126) (lf 8264916051025648255006) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14295916693) (lf 1130531062167699512) (lf 14295916693) (lf 14295916693)) (node (lf 17249001705) (lf 8781713125362212110384) (lf 17249001705) (lf 17249001705))) (node (node (lf 1269899) (lf 1008901984982138926) (lf 1269899) (lf 1269899)) (node (lf 4362575901) (lf 828747552714588168) (lf 4362575901) (lf 4362575901)) (node (lf 2056403) (lf 1130534364192292972) (lf 2056403) (lf 2056403)) (node (lf 3162383) (lf 1153052362060709992) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221601413) (lf 3539285) (lf 13221601413) (lf 13221601413)) (node (lf 12416589961) (lf 112161729380396) (lf 12416589961) (lf 12416589961)) (node (lf 15503909063) (lf 1130504671472320532) (lf 15503909063) (lf 15503909063)) (node (lf 15638241445) (lf 8707908115977032499214) (lf 15638241445) (lf 15638241445))) (node (node (lf 918828892453707914) (lf 10603749406) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3288719405) (lf 8264916047727113371672) (lf 3288719405) (lf 3288719405)) (node (lf 8707800064226900869260) (lf 1130504672680280102) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976881) (lf 1153035863883120662) (lf 7449976881) (lf 7449976881))) (node (node (lf 84023517546404981246148614) (lf 900805692213452828) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1405154423445291032) (lf 9371909846634584522782) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 12618104422856248672278) (lf 1044942876092203076) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153056760913526968) (lf 8707755016679445807160) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 999903581552459926) (lf 900827140743299136) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592303) (lf 1098963530357309448) (lf 4362592303) (lf 4362592303)) (node (lf 15101305045) (lf 140754334695542) (lf 15101305045) (lf 15101305045)) (lf 3178789))) (node (node (node (lf 9597689991) (lf 3162467) (lf 9597689991) (lf 9597689991)) (node (lf 15772016811) (lf 109963242962996) (lf 15772016811) (lf 15772016811)) (node (lf 13490512069) (lf 140747891441684) (lf 13490512069) (lf 13490512069)) (node (lf 7986798663) (lf 7231952420594004721684) (lf 7986798663) (lf 7986798663))) (node (node (lf 11745353871) (lf 13423108168) (lf 11745353871) (lf 11745353871)) (node (lf 16308920467) (lf 7527172385566955733016) (lf 16308920467) (lf 16308920467)) (node (lf 16040648847) (lf 140748629696550) (lf 16040648847) (lf 16040648847)) (node (lf 9224480056519836713138) (lf 8560226089090658467876) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7896026205551489900690) (lf 864777994370547742) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12416622745) (lf 7527091332868290822190) (lf 12416622745) (lf 12416622745)) (node (lf 1761493) (lf 1130533262130511942) (lf 1761493) (lf 1761493)) (node (lf 141304358887647) (lf 8560226106682844512324) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1351843) (lf 1008918473160097859) (lf 1351843) (lf 1351843)) (node (lf 12819226783) (lf 882790748511567884) (lf 12819226783) (lf 12819226783)) (node (lf 1827031) (lf 8707538817509052563464) (lf 1827031) (lf 1827031)) (lf 3408175)))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 1597573) (lf 1597573)) (node (lf 10846928735012479320070) (lf 86871887822876) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1614019) (lf 792718756098211854) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 8560181037701221892104) (lf 1892581) (lf 1892581))) (node (node (lf 10268778629) (lf 3277175) (lf 10268778629) (lf 10268778629)) (node (lf 6936768500368374268044) (lf 116561655005256) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5167996939) (lf 1130537656955863062) (lf 5167996939) (lf 5167996939)) (node (lf 7449976939) (lf 9003074038853966594068) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516071190675) (lf 17047249022) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857884217955877012) (lf 7379508363183486566428) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430150867) (lf 1107982275759226928) (lf 14430150867) (lf 14430150867)) (node (lf 17114783927) (lf 8707691961886615994416) (lf 17114783927) (lf 17114783927))) (node (node (lf 101715094446217) (lf 963864889196724268) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564827) (lf 698136016694919176) (lf 1564827) (lf 1564827)) (node (lf 680011) (lf 1062977065811017832) (lf 680011) (lf 680011)) (node (lf 3482023) (lf 9076843033735778336848) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409392645) (lf 3424585) (lf 1409392645) (lf 1409392645)) (node (lf 12416589991) (lf 105563719991326) (lf 12416589991) (lf 12416589991)) (node (lf 8412670172896167502018) (lf 1130537656418992142) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315726437) (lf 7674512144379207122956) (lf 7315726437) (lf 7315726437))) (node (node (lf 9887652997285959254020) (lf 3473791) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 97318524510375) (lf 6420169582758764707864) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939109294114897932) (lf 1130531060825522212) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307430383788) (lf 7305793441184017317910) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 7822230218758660702340) (lf 1008913529116033048) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7010591510958326464662) (lf 7084369466302363254814) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832803989) (lf 1098979471933243419) (lf 14832803989) (lf 14832803989)) (node (lf 16577798329) (lf 9003083061446384140336) (lf 16577798329) (lf 16577798329))) (node (node (lf 121506572181645) (lf 954870335466537012) (lf 121506572181645) (lf 121506572181645)) (node (lf 499765) (lf 1130511267736879112) (lf 499765) (lf 499765)) (node (lf 9224371956932425629850) (lf 1108015261108060268) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162391) (lf 1153056760375722092) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7231862348606289805445) (lf 3490135) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 828759099600830600) (lf 139649520484396) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729259987013) (lf 1130512368053829652) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547845) (lf 7231799298206673846292) (lf 16443547845) (lf 16443547845))) (node (node (lf 25840603750411) (lf 13087637548) (lf 25840603750411) (lf 25840603750411)) (node (lf 11879702701) (lf 7379481339386699038744) (lf 11879702701) (lf 11879702701)) (node (lf 14027415751) (lf 1130512369261789222) (lf 14027415751) (lf 14027415751)) (node (lf 7315726417) (lf 1153051257046138902) (lf 7315726417) (lf 7315726417))) (node (node (lf 87421443301511) (lf 963856087936163868) (lf 87421443301511) (lf 87421443301511)) (node (lf 12416639157) (lf 7822230229749414133804) (lf 12416639157) (lf 12416639157)) (node (lf 16577650899) (lf 1071964473856475204) (lf 16577650899) (lf 16577650899)) (node (lf 208914994790492) (lf 9002947957855609290808) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 4362330141) (lf 1008911876090257472) (lf 4362330141) (lf 4362330141)) (node (lf 4228309023) (lf 140747891343368) (lf 4228309023) (lf 4228309023)) (node (lf 14832803997) (lf 7231790284410349322248) (lf 14832803997) (lf 14832803997)) (lf 3309861))) (node (node (node (lf 10134610055) (lf 3178857) (lf 10134610055) (lf 10134610055)) (node (lf 26941055082509) (lf 123157382692916) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107132035271) (lf 1130494776001740822) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 8707691946493453205524) (lf 16577798375) (lf 16577798375))) (node (node (lf 82814444134824463330082835) (lf 13691543628) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64325255864371) (lf 9371900836136794882072) (lf 64325255864371) (lf 64325255864371)) (node (lf 1071971074081079438) (lf 882802294390292528) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7852433461) (lf 9076734923155465437220) (lf 7852433461) (lf 7852433461))) (node (node (lf 1253401) (lf 954849988058832926) (lf 1253401) (lf 1253401)) (node (lf 1581241) (lf 7896026217641687826484) (lf 1581241) (lf 1581241)) (node (lf 1761481) (lf 1130537660177088582) (lf 1761481) (lf 1761481)) (node (lf 9445881521099197104318) (lf 1153035866970128452) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1351717) (lf 1144031961552699459) (lf 1351717) (lf 1351717)) (node (lf 4362543153) (lf 1130517865075179532) (lf 4362543153) (lf 4362543153)) (node (lf 1826975) (lf 7305658325498614562824) (lf 1826975) (lf 1826975)) (lf 3359031)))) (node (node (node (node (lf 1597575) (lf 3195205) (lf 1597575) (lf 1597575)) (node (lf 12282355879) (lf 100066027552796) (lf 12282355879) (lf 12282355879)) (node (lf 1613893) (lf 882790748645785614) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 8560226073697495678984) (lf 1876131) (lf 1876131))) (node (node (lf 1138699) (lf 3219847) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 116561923440716) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 1130494776941264932) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 7674584207470803320854) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 86321931657349) (lf 878288798956634136) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772698647) (lf 7822284264148849655836) (lf 31339772698647) (lf 31339772698647)) (node (lf 8929188018558074372242) (lf 140754334122032) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204310421719) (lf 7674728336952530599984) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 828746454143238280) (lf 819750800632234030) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056371) (lf 698140414741495816) (lf 2056371) (lf 2056371)) (node (lf 1810635) (lf 1099005862830047336) (lf 1810635) (lf 1810635)) (node (lf 3211529) (lf 9076861048134287851600) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630683653) (lf 3440973) (lf 4630683653) (lf 4630683653)) (node (lf 15637880999) (lf 117658348077086) (lf 15637880999) (lf 15637880999)) (node (lf 8412670172895966150788) (lf 1130485979774369812) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693637) (lf 8707800028486463782924) (lf 7315693637) (lf 7315693637))) (node (node (lf 112710479093899) (lf 10200834072) (lf 112710479093899) (lf 112710479093899)) (node (lf 131403384971407) (lf 6346391613663047041048) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306155323589) (lf 1130534359360454692) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773485231) (lf 8781532967083465801750) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 17044108140563) (lf 878288799225069596) (lf 17044108140563) (lf 17044108140563)) (node (lf 9076653869361651826838) (lf 7379562407478526738462) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134705007206597) (lf 140749836845083) (lf 134705007206597) (lf 134705007206597)) (node (lf 17248985273) (lf 7305793459875714990136) (lf 17248985273) (lf 17248985273))) (node (node (lf 990895282651873420) (lf 864791188510081078) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953559221) (lf 936833943771676680) (lf 12953559221) (lf 12953559221)) (node (lf 794717) (lf 1130537662861443182) (lf 794717) (lf 794717)) (lf 3391773))) (node (node (node (lf 2617319431) (lf 3440987) (lf 2617319431) (lf 2617319431)) (node (lf 1044936280432230536) (lf 109962840309806) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 57729259986953) (lf 1130531059751780372) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 8707538824106122330132) (lf 1892455) (lf 1892455))) (node (node (lf 1215997190170861574) (lf 12080144436) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 105564995961004) (lf 7379508360984463310872) (lf 105564995961004) (lf 105564995961004)) (node (lf 16040730823) (lf 1130531060959739942) (lf 16040730823) (lf 16040730823)) (node (lf 1657385143260282928) (lf 6789194542823244169252) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 118209782161559) (lf 1144021518205829148) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288719513) (lf 7527136367765052981292) (lf 106115288719513) (lf 106115288719513)) (node (lf 14430036119) (lf 1130538759554515012) (lf 14430036119) (lf 14430036119)) (node (lf 1711431637323710524) (lf 1153051259327840312) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 6510092319) (lf 918844280247222339) (lf 6510092319) (lf 6510092319)) (node (lf 8523341855) (lf 698140415009931276) (lf 8523341855) (lf 8523341855)) (node (lf 8523620447) (lf 8707529810309797806088) (lf 8523620447) (lf 8523620447)) (lf 3227943))) (node (node (node (lf 13355901063) (lf 3342697) (lf 13355901063) (lf 13355901063)) (node (lf 90671650296583557193433100) (lf 112162400469046) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128106595147913) (lf 882790749182656534) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911047) (lf 8560172037099036901396) (lf 16040911047) (lf 16040911047))) (node (node (lf 12013723795) (lf 14227767363) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864341) (lf 6715326497336932417564) (lf 64325255864341) (lf 64325255864341)) (node (lf 1712209) (lf 936845489918836784) (lf 1712209) (lf 1712209)) (node (lf 16443416757) (lf 9076861023945032040484) (lf 16443416757) (lf 16443416757))) (node (node (lf 1677910025) (lf 1008913529518686238) (lf 1677910025) (lf 1677910025)) (node (lf 516147) (lf 7527172400960118521908) (lf 516147) (lf 516147)) (node (lf 1745097) (lf 140754334302278) (lf 1745097) (lf 1745097)) (node (lf 141304358772929) (lf 9076861041537218084932) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 10773348927598900822020) (lf 86871619387416) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 106115557171377) (lf 1130533258238197772) (lf 106115557171377) (lf 106115557171377)) (node (lf 1585320401457348688) (lf 7305739390291907379208) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3522871))))) (node (node (node (node (node (lf 90119) (lf 3359035) (lf 90119) (lf 90119)) (node (lf 15369412773) (lf 105563317338136) (lf 15369412773) (lf 15369412773)) (node (lf 1153027620231151792) (lf 140747891376140) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 17248821457) (lf 7305793433487435923464) (lf 17248821457) (lf 17248821457))) (node (node (lf 1188963496369373188) (lf 3482023) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 95119232770189) (lf 109964048269376) (lf 95119232770189) (lf 95119232770189)) (node (lf 13490495625) (lf 1130517865746268182) (lf 13490495625) (lf 13490495625)) (node (lf 9076870068535266164902) (lf 8707754996888236507156) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46731190509587) (lf 14362894422) (lf 46731190509587) (lf 46731190509587)) (node (lf 101716973625493) (lf 6641602571436743295004) (lf 101716973625493) (lf 101716973625493)) (node (lf 1513262256791060552) (lf 1062946279485440048) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 65427854778423) (lf 1153018272770555942) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 31337759285257) (lf 810742501865848876) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564861) (lf 9371846809433940754486) (lf 1564861) (lf 1564861)) (node (lf 1843353) (lf 1071971070926241872) (lf 1843353) (lf 1843353)) (node (lf 3195139) (lf 1153035867104346182) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597587) (lf 3211591) (lf 1597587) (lf 1597587)) (node (lf 100617059360903) (lf 117658213859356) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681079912863791333380) (lf 1130517865209397262) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 9076842994153359736840) (lf 1990891) (lf 1990891))) (node (node (lf 11476787339) (lf 3473789) (lf 11476787339) (lf 11476787339)) (node (lf 61026184060943) (lf 123159530176596) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535388872717) (lf 882795697320525860) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 8707655918795945803798) (lf 7315497005) (lf 7315497005))) (node (node (lf 117110136316053) (lf 819738699561877528) (lf 117110136316053) (lf 117110136316053)) (node (lf 93694038668630720082395158) (lf 7527046288075924013086) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12544308438262509879316) (lf 936849887965347896) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577896681) (lf 8781587024572645507120) (lf 16577896681) (lf 16577896681))) (node (node (lf 1286299) (lf 918841538044854318) (lf 1286299) (lf 1286299)) (node (lf 1548349) (lf 1130494775062216712) (lf 1548349) (lf 1548349)) (node (lf 2056415) (lf 140754334580840) (lf 2056415) (lf 2056415)) (node (lf 3178765) (lf 9003074085033454960744) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221568645) (lf 3391829) (lf 13221568645) (lf 13221568645)) (node (lf 12416491657) (lf 100067101294636) (lf 12416491657) (lf 12416491657)) (node (lf 12027736550504384708614) (lf 792714901499109396) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906709733) (lf 1153003977508569102) (lf 15906709733) (lf 15906709733))) (node (node (lf 774704907278172292) (lf 10469531676) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8781505959233624260750) (lf 7084324427007554584600) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886822541) (lf 140754334023716) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144045712696983726) (lf 8560226081394077073430) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 47832447049751) (lf 878301993364799516) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953558553) (lf 7822338308443889827870) (lf 35737953558553) (lf 35737953558553)) (node (lf 65426780905495) (lf 1130512371275055172) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248886969) (lf 1153029269094957112) (lf 17248886969) (lf 17248886969))) (node (node (lf 105014031999119) (lf 1008906383028650038) (lf 105014031999119) (lf 105014031999119)) (node (lf 12684992669) (lf 1130533257969762312) (lf 12684992669) (lf 12684992669)) (node (lf 761933) (lf 1130538762775740532) (lf 761933) (lf 761933)) (lf 3490079))) (node (node (node (lf 2617434119) (lf 3408225) (lf 2617434119) (lf 2617434119)) (node (lf 11611234443) (lf 139649654702126) (lf 11611234443) (lf 11611234443)) (node (lf 12101424440460528091144) (lf 1098963531162615828) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7986864231) (lf 6789194534027151147028) (lf 7986864231) (lf 7986864231))) (node (node (lf 96217938911367) (lf 12886237248) (lf 96217938911367) (lf 96217938911367)) (node (lf 16308936883) (lf 7822284261949826400280) (lf 16308936883) (lf 16308936883)) (node (lf 13624729743) (lf 1098969578946330662) (lf 13624729743) (lf 13624729743)) (node (lf 16577880275) (lf 8707691955289546227748) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782210711) (lf 810734798842003486) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953526453) (lf 7822230230848925761582) (lf 12953526453) (lf 12953526453)) (node (lf 9076798001593970114710) (lf 1044943975603830854) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1720444884026638398) (lf 8707755023276515573828) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1297089473536032792) (lf 1144024269602144328) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 12819292335) (lf 1130500272888872972) (lf 12819292335) (lf 12819292335)) (node (lf 1843423) (lf 7305586267904576503816) (lf 1843423) (lf 1843423)) (lf 3391789)))) (node (node (node (node (lf 1138821) (lf 3522875) (lf 1138821) (lf 1138821)) (node (lf 8412526040113556504708) (lf 117657945423896) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 581699) (lf 738675560569667598) (lf 581699) (lf 581699)) (node (lf 942183) (lf 9076680864566774104072) (lf 942183) (lf 942183))) (node (node (lf 1188989885655097350) (lf 3342709) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 103915728511117) (lf 123158187999296) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638012041) (lf 1130533258909286422) (lf 15638012041) (lf 15638012041)) (node (lf 1908965) (lf 9002947938064399990804) (lf 1908965) (lf 1908965))) (node (node (lf 46732801187861) (lf 17046683683) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759972) (lf 6715398554930970476572) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123159329734856) (lf 1098975073886666779) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577880247) (lf 8707908129171172032550) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268893333) (lf 918828892922937388) (lf 10268893333) (lf 10268893333)) (node (lf 2056381) (lf 9371846814931498893376) (lf 2056381) (lf 2056381)) (node (lf 761883) (lf 1130538760359821392) (lf 761883) (lf 761883)) (node (lf 3318163) (lf 9076861042636729712710) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 3342663) (lf 1409359877) (lf 1409359877)) (node (lf 12416508069) (lf 95668115193886) (lf 12416508069) (lf 12416508069)) (node (lf 112713432342661) (lf 1130533258372415502) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990819) (lf 9076861008551869251592) (lf 1990819) (lf 1990819))) (node (node (lf 24740957888523) (lf 3383707) (lf 24740957888523) (lf 24740957888523)) (node (lf 91276186993368266130636814) (lf 139653010145376) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344237589254090412032012) (lf 936838892849070116) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1067481769849749676) (lf 7305739397988488773654) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 6641530511650192507012) (lf 918841536568459288) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107859607) (lf 6715425577628246376478) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470319301) (lf 1062950677531951160) (lf 134704470319301) (lf 134704470319301)) (node (lf 2105591) (lf 9003074054247129382960) (lf 2105591) (lf 2105591))) (node (node (lf 1286173) (lf 1144009973803499566) (lf 1286173) (lf 1286173)) (node (lf 532541) (lf 1130504670667014152) (lf 532541) (lf 532541)) (node (lf 1728667) (lf 1099008061853302892) (lf 1728667) (lf 1728667)) (node (lf 3244303) (lf 9076870070726705397868) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074183301) (lf 3359063) (lf 11074183301) (lf 11074183301)) (node (lf 15637881009) (lf 116559775957036) (lf 15637881009) (lf 15637881009)) (node (lf 8486466154191170060422) (lf 882790749048438804) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443613413) (lf 9076861011850404134926) (lf 16443613413) (lf 16443613413))) (node (node (lf 7527046286980775231620) (lf 13087522846) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4362477615) (lf 6641611576436974796824) (lf 4362477615) (lf 4362477615)) (node (lf 8707854109071898132620) (lf 882796796832153638) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449944145) (lf 8707908120375079010326) (lf 7449944145) (lf 7449944145))) (node (node (lf 84023517546408279848181766) (lf 918820090991370268) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1405158271937331224) (lf 6641611587432091074604) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 12618104419007622332438) (lf 1130531062973005892) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2089211) (lf 1153030368606601272) (lf 2089211) (lf 2089211))) (node (node (lf 999903581552459918) (lf 918841539252813888) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592287) (lf 1130537656016338952) (lf 4362592287) (lf 4362592287)) (node (lf 15101305037) (lf 8707502788712033533960) (lf 15101305037) (lf 15101305037)) (lf 3195173))) (node (node (node (lf 10134560903) (lf 3195235) (lf 10134560903) (lf 10134560903)) (node (lf 8633859947400709554314) (lf 112162266251316) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147973) (lf 140754333892628) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986798631) (lf 7305739396888977145876) (lf 7986798631) (lf 7986798631))) (node (node (lf 783713206178758790) (lf 13422362691) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8929043885775664726162) (lf 7822320290746845429784) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16040845455) (lf 140754334040102) (lf 16040845455) (lf 16040845455)) (node (lf 2007157) (lf 8707800041680603316260) (lf 2007157) (lf 2007157))) (node (node (lf 7896026202252887867526) (lf 878307491057238046) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1515701) (lf 7896026214343152943150) (lf 1515701) (lf 1515701)) (node (lf 14430150809) (lf 1071965573368102982) (lf 14430150809) (lf 14430150809)) (node (lf 141304358887615) (lf 8707800059272789360708) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1368227) (lf 1144026463994478659) (lf 1368227) (lf 1368227)) (node (lf 17114325167) (lf 891797947766325260) (lf 17114325167) (lf 17114325167)) (node (lf 17114587351) (lf 1153003977105915912) (lf 17114587351) (lf 17114587351)) (lf 3457327)))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 1138823) (lf 1138823)) (node (lf 10847144912193109418018) (lf 94568469331996) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1630403) (lf 1130500273023090702) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 8707754990291166740488) (lf 1925349) (lf 1925349))) (node (node (lf 13490004101) (lf 3342711) (lf 13490004101) (lf 13490004101)) (node (lf 8707709976289488486564) (lf 117661166649416) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679563) (lf 1130538756467507222) (lf 1679563) (lf 1679563)) (node (lf 16040960235) (lf 9076861015148939018260) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108257235091) (lf 702645109250031640) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424645268) (lf 7379517370382741323804) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309215443) (lf 1130538758212337712) (lf 16309215443) (lf 16309215443)) (node (lf 16577781975) (lf 9002839867066505691184) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268876937) (lf 1008900885470511148) (lf 10268876937) (lf 10268876937)) (node (lf 2056383) (lf 1130481580922486792) (lf 2056383) (lf 2056383)) (node (lf 12765570287955020955674) (lf 1130533264412213352) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3514795) (lf 1153049061915164752) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483134469) (lf 3457353) (lf 2483134469) (lf 2483134469)) (node (lf 11879637129) (lf 109961766567966) (lf 11879637129) (lf 11879637129)) (node (lf 7822338331541218279556) (lf 1130538755930636302) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852597349) (lf 7674584201973245181964) (lf 7852597349) (lf 7852597349))) (node (node (lf 9887797112474035109892) (lf 3506559) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 97318524477583) (lf 6641530511643681980440) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724082885) (lf 1062939682415673380) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 7674728322658879438870) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957683957892) (lf 1144003925751349272) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361651925158) (lf 7379517371482252951582) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443416773) (lf 1098979474550980664) (lf 16443416773) (lf 16443416773)) (node (lf 2023609) (lf 1153052358302613552) (lf 2023609) (lf 2023609))) (node (node (lf 846763051944411276) (lf 963869282075697204) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094009373) (lf 891787497707888648) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 1130538762238869612) (lf 1810525) (lf 1810525)) (lf 3277079))) (node (node (node (lf 1105927) (lf 3539287) (lf 1105927) (lf 1105927)) (node (lf 1044936280432230564) (lf 98967723868206) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 40136939708425) (lf 936833944576983060) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547813) (lf 7305586274501646270484) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961448981879698046982) (lf 11678277678) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 106114751783085) (lf 7822203197156533583896) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040730827) (lf 936839992360697894) (lf 16040730827) (lf 16040730827)) (node (lf 7315726385) (lf 1153056754604359702) (lf 7315726385) (lf 7315726385))) (node (node (lf 100615985504407) (lf 963877533110681628) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107974297) (lf 8264952087519248678956) (lf 101717107974297) (lf 101717107974297)) (node (lf 14430134423) (lf 1130534361507938372) (lf 14430134423) (lf 14430134423)) (node (lf 208914994790460) (lf 1153035866164822072) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 6509813789) (lf 1008913531800387648) (lf 6509813789) (lf 6509813789)) (node (lf 8523341879) (lf 140754333794312) (lf 8523341879) (lf 8523341879)) (node (lf 14832738461) (lf 7305577260705321746440) (lf 14832738461) (lf 14832738461)) (lf 3326245))) (node (node (node (lf 11208351879) (lf 3211625) (lf 11208351879) (lf 11208351879)) (node (lf 59926672416805) (lf 139650057355316) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912455614601) (lf 792718756635082774) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 1153022669609173012) (lf 15638257863) (lf 15638257863))) (node (node (lf 10134659219) (lf 13690830915) (lf 10134659219) (lf 10134659219)) (node (lf 64324987412517) (lf 9371909843336049639448) (lf 64324987412517) (lf 64324987412517)) (node (lf 1071978771065159822) (lf 1130511270421233712) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 13724904574675183108148) (lf 1153035864822644772) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1677910037) (lf 954870333990141982) (lf 1677910037) (lf 1677910037)) (node (lf 12953526425) (lf 8264961099116549947444) (lf 12953526425) (lf 12953526425)) (node (lf 1761433) (lf 1107994370387132486) (lf 1761433) (lf 1761433)) (node (lf 9408965512754617893054) (lf 8707908145663846449220) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 55528894341157) (lf 1144031966183538774) (lf 55528894341157) (lf 55528894341157)) (node (lf 11806208975238779568176) (lf 1044920335097200652) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 17114587295) (lf 8707610875103090622472) (lf 17114587295) (lf 17114587295)) (lf 3408183)))) (node (node (node (node (lf 1204363) (lf 3227973) (lf 1204363) (lf 1204363)) (node (lf 11745419399) (lf 105563585773596) (lf 11745419399) (lf 11745419399)) (node (lf 46734412161093) (lf 1130511268139532302) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 8707800026287440527368) (lf 1925351) (lf 1925351))) (node (node (lf 1006739467) (lf 3375485) (lf 1006739467) (lf 1006739467)) (node (lf 26941189349415) (lf 117661435084876) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535388921925) (lf 792723704772952100) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941613) (lf 6494001593950499291158) (lf 1941613) (lf 1941613))) (node (node (lf 99516339658901) (lf 774708756306296856) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424767508519) (lf 7896071240443822080028) (lf 65424767508519) (lf 65424767508519)) (node (lf 1744981) (lf 882806692436803640) (lf 1744981) (lf 1744981)) (node (lf 140204310421687) (lf 1153029268558086192) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1269787) (lf 864786796906020910) (lf 1269787) (lf 1269787)) (node (lf 1400987) (lf 1130485978969063432) (lf 1400987) (lf 1400987)) (node (lf 2056413) (lf 1130537662458789992) (lf 2056413) (lf 2056413)) (node (lf 3227913) (lf 1153051260938453072) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630814725) (lf 3457357) (lf 4630814725) (lf 4630814725)) (node (lf 15637733513) (lf 123155906297886) (lf 15637733513) (lf 15637733513)) (node (lf 1630279) (lf 738675560972320788) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 8781587004781436207116) (lf 7315693605) (lf 7315693605))) (node (node (lf 95118293049477) (lf 10939990040) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403384938639) (lf 6641539518842936737816) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724033677) (lf 1098968479434702884) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943791) (lf 1153029266813255702) (lf 16040943791) (lf 16040943791))) (node (node (lf 30238650343447) (lf 878296495806578716) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653868811560468630) (lf 7527136360068471586846) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510330671253) (lf 140749837656120) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007273) (lf 7674728341350577111096) (lf 2007273) (lf 2007273))) (node (node (lf 8117414155484147122316) (lf 900827140072210486) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559213) (lf 1130517864806744072) (lf 12953559213) (lf 12953559213)) (node (lf 6510321693) (lf 1108016360619688046) (lf 6510321693) (lf 6510321693)) (lf 3490077))) (node (node (node (lf 4764803079) (lf 3473755) (lf 4764803079) (lf 4764803079)) (node (lf 1044936280432214152) (lf 112161863598126) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 57729796874309) (lf 1062934734143586324) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 9002686729286012026900) (lf 7449944167) (lf 7449944167))) (node (node (lf 9961448981879698046982) (lf 13087703092) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1466419) (lf 7084369463003828371480) (lf 1466419) (lf 1466419)) (node (lf 14027382927) (lf 1062940781927301158) (lf 14027382927) (lf 14027382927)) (node (lf 1657384043480219696) (lf 7674638258362913259556) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 100615985488019) (lf 774708756708950046) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953526455) (lf 7527172396562072010796) (lf 12953526455) (lf 12953526455)) (node (lf 16577650839) (lf 140750642962500) (lf 16577650839) (lf 16577650839)) (node (lf 2089087) (lf 1153052358839484472) (lf 2089087) (lf 2089087))) (node (node (lf 4362313753) (lf 918844288233209928) (lf 4362313753) (lf 4362313753)) (node (lf 12953575607) (lf 738675560435449868) (lf 12953575607) (lf 12953575607)) (node (lf 6510338079) (lf 1153002877594271752) (lf 6510338079) (lf 6510338079)) (lf 3260711))) (node (node (node (lf 13356032135) (lf 3285391) (lf 13356032135) (lf 13356032135)) (node (lf 90673421238059478307651620) (lf 116560447045686) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027399365) (lf 1130511268676403222) (lf 14027399365) (lf 14027399365)) (node (lf 16040911015) (lf 8707745989688981749780) (lf 16040911015) (lf 16040911015))) (node (node (lf 14161207443) (lf 14228676692) (lf 14161207443) (lf 14161207443)) (node (lf 64324987297813) (lf 7084261378811794538524) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395977) (lf 1130517867491098672) (lf 53331750395977) (lf 53331750395977)) (node (lf 1103514964915290292) (lf 1153051257985663012) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 3825410071) (lf 1144003926154002462) (lf 3825410071) (lf 3825410071)) (node (lf 516139) (lf 8265096207105371308084) (lf 516139) (lf 516139)) (node (lf 14295834777) (lf 1044949473161969744) (lf 14295834777) (lf 14295834777)) (node (lf 17248821441) (lf 1153051260133146692) (lf 17248821441) (lf 17248821441))) (node (node (lf 12148121765) (lf 94568200896536) (lf 12148121765) (lf 12148121765)) (node (lf 141300197728433) (lf 1071941932861472780) (lf 141300197728433) (lf 141300197728433)) (node (lf 15101321425) (lf 7674674271766769500168) (lf 15101321425) (lf 15101321425)) (lf 3178809))))))
set_option maxRecDepth 524288 in
private def p38281 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a2c31c8ee8a27b00c40168e368297103c222814b2277446441551398cda151c2225137a222017c43d808d226b218c3d1433d8d0201cc227433b86760e4419e51338082436a834c1e920d1447e0f5911ea26305bc008809aa25f07ac151821901ae44b63ee912b91261eba894c62d0c42449e2ae844ea24b00440068168a24700340b5512183d60864858808ca23f1994033821aa23b07ac079817b063a086c0a6911b8fbe446643f87b6862f1c4c38a816c86270c5c1c48312a03b179c304417187de40720b6c171003205b235ac49709e51ac600f80bd1fb1185e35a86170d61445e1409115914e1fa644387e8a22706e407b8fd8a223198c345510f84c20aca886c659041d14c629885b49143228445187eca21719fc884c6970d8d441e05080c6a20b038c01451038d6e13c2115c3e907da08aa7e3c6a31f8d44061f38334a1ff18bc01450fd81ee05aa87dc6150c2e1b1a7e6cfcd056543e63289004a1ef199403590f58d1643ce3c2887483f707a401b827b03f543c607b8134a1df0dbc18750ed814203ba875c5ed0b69436e05080caa1170e14845889e9fdf06a47f785b48237046c86d50e983de439e341822aa1cb16642ce84f0a1c70dd420441cd8bea0732870c2db080d22e645c880f870a206440750df8656437645987f991321fe286dc5d51f6d073e1f681cea15742ac43a41bd834e06f286cc37508011dbe3b790d787c21b1a86ac4c70d55434e0d681a70191434627485b4a19f07c41338028a13f42fc84f808ea19b017c85150cb863e086a864c3e10801431e02f8031214543163cd87858f0a209485f50c3803618c2860c671217f103c22150bd881e01ac222488b8fa621fc44550bb85c60e9285cc38d073e0a5285bc051026142d60f7867f0c6142ce10d90b19f9e1e6a2abc0ff0aae1472857c1b1030627ea856c4ef0b6942ae3c28825088542a604587cf8f9e429e44e879c8fe3224c3f850a59f9e21d2421d07f1085428e20784432143022c84fc82511361e6a84ec46508b22eea84dcd3905f231a284cc06d09e5425e2919095914a212644c8848a1271b1407784f2a1231054243908f808e10ea846c6310ea21b9c2da508b915e201a844c3cd07ed421e1d78756a10b16f43aa4427881a109a841c40f088142063e6907f9136209283ec5a10b66132a58dc1e903f52c0658d8b0103b22aea83dc06f0135394e0c1817d0312394a83cc9fd03aa281a83bc06d00e613ca83aca0f140a051c4fe507380ee41ba61dcc3b173a05dc5cc4c3b830605f461d5071876a1d5a837c07f09e51b963a886e4a0db103431c845f084d41ae24b84ca8dcb1b942da506985f218ec01d81fca0cf0d34832c7d911361ffa068c5f707e21dd2066c0cd001e03427eac3e91fa910b62e9842d099516361dc86a70eb512d60d481cc881717a420544b18962163425a50638b7217f2830c5c70d423f1a205c74f0efa04e61f28774826704cc00881388813102c1c38408a0bf014421b478980161e243c3505d9f8221927fec2d71ff9416e1f78776a0b3192c21a50358c7607ea819c417206914f62ad844e8a5f14bc29e85b48c1b1c24306868a801300240009032a0af0b8c19b505580a204d2829d0371001414644d8874a09f09c416e504d81ee05ba3bbc74f0eed412e43f8802a09310540f680530051411e3118615087a142421d50458ca2130c21a50438ba616d2446d03d0d151e3e3c7888ca083135426d85610b6940fe6198c310b6940f681b8876a07719640298438a073218c4105037913a1f3a81ac55d08e6113a3ebc0f7009e0c2c09a47918f221f5a055c1ad015540ce31c868b201210a2818c5cf092e142c265502f840200a2816c4df09ba0b12815c74f045619fc3418776a05307bc115502781ee05a23dfc5d10f7d409613282d50589408e1e381baa04304ac08d8028824b045c0928028a03f33f426f8cf8837717540dd41cf8bea06a407681cea023069c808501d8e9e17cc3628774a03707bc342822aa0330efc202481f903e1eae44987aaa01f069c80747b390fe1eca80bc80506a1405644e881c909f22bc42747e791461f9a42ac86b10a91e4e3c98852a027215443587faa023175c807c3c10379403641088630fa93ee62eb8fb8a01700240008639084e1a2c804c81d113a21da803c2cf14b9401634b86aca0070b647fd488191021b72800c7f311322292456c2650585220645688af1101221636e87958f2a22127f3c3b71fcd3ffe7e0889e9ffb0efc2004ffb86e610027fcc3691f753fde06081bc9feb07c40f983a48f7b228c3de4ff39fbe0fda7f8c0e7039d3fbe07f81cc9fdb106420d85b491db23c447680289fd7144c2a648838186082c14d46df91061b7a7f4c6a305013f9e2e586a30eb53f961718fe384ca0f0c1d24fe185a2292a7efcfc510293f761e2811f1f6d3f6e50481df14413f660de81b9078a04d27ebc5cb0eb13f560d4815703993f4e32a843a9fa31f347e7c89b0fb1205e45c83f70f331e6440b486d8f0a21b43094fcd8ece22d43f7c8870fdd1fae45787ea9f9703dc0144fc98352073a7e3c6dd0eb6220e4418fc5914622823e1c8af0f853f0e45b87c790d61f1a7e0c8af11593efe1c483369f7b0d9c7ddc3bd08013ee60d380c50f7f0f1c0de47978f2e1efa0ddc1a7024206ea7dbc1a703751a7634e839f0b69) (ReplayFast.packedGroup 6 0x118c774841522be14e4228805108761954779905f08ba3bac7728cb1195e060400285450ab2156c2a98ef50cc20c8437087091122225c44d88110ffe1eec24b834d029a16d417880f10bae04da002cdf11dca0604776860d08c63ba420a915f0a721144028843b0c2a1174775844f00f201fc7248ed90cca46643ec889b0f36070c04380052235457e30684511be23bb42318ee908ba3bac77284151cc6061c8af855d00fa113c89486150d021a1477a8ed920ce47041788ef3232f14dc37f515f9dca37c473181870c1a3bb422e8eeb1d3a03cc8af85450ab63bd43308321029a1eec40888970e121b848ea515f8c1a11447768df108ba3bac7728e63030e118c7748e9d23b21054344844f0d0a096a423c8a3108d44fe0f7825a8f47218c3d1808e90fb1b942da80ff0a3914fe876822b039914c629f85308c1b474476f8df11dda465c43e85450ab6157477a8e9d22be3b9489f860d10221e943dd91caa27f0c9489f51cb82fa451a8afc3210302183440891e28c1b1984306487da3a23b7c6f891cb10fa017489fc2351db121f68e591971be23bb48fc8e9d10fa44fc77a866122be47328bec1eb055a08628afc07d1dda063418c832f1db207ac8fd821aa27f21f48cb91f91d3a01f48e58df1066245f48f3487da32e47e474e807d2396064c20b8eed0f4a1e8c8fb881110c63b6443e87e103d6199410d831902de0044345913f0c6618dc31c8ef322be3ba28ffc52123fb103421451fb8fc6204443e868b0c6e1d0c77951f99be247e40be91e6a3f3472c77687a310c61f848fb8ed922821cdc77a51f7a396474411a8edea397472c77251f58e763bca8e5d1cb1be206248f3c08f1be1472e8cb841723a23b7c6f88eed0f4a479c408805700ba016c02c887d1db23a747248685056e113c8f591caa3cf465c20b91d11dbe3bb43d287a31022218c43e87e123ce01f48fa8ef50cc2432c89f8ed90d0a113a8faceed0d02470c89f865f0cca3bc48f88ed8a3d307ac10d51e78f46218c3f087a5102221f48cb84171dda3a748cc8ed900fe1a148ed844f2397472c77a519983d619948cc51979dd647a46f8805f23ce20b4431887b232e44f404551e79be2017c8f351979dda474c8888ef30c723ba429b804d232d47a68f48eeaa3e73bcc31b90aba15644428f8c2b923d545f60c6917ca2db07ac8c482ad22d947be33190c4a3db1f8c408882f088547ae03d81ef0666439a8cbc4151dda198c88891570c66465c77751e99be2017c3d28811105e479e77691e58cc642fa306c87d112e18328f1c7a50f76451a8f0c0510051477e0728028a2a307ac8a851dd80fa113a8edc72f1ded4766776807f22c23b648b18ef290a7165c429889910b9475e332916e814b02942da51d59de61cec77b51d38c6e44428e8ceed05921a2412f91cf8e923bda8e6ce63005e060c04651cb8cc244fa8e4c6970d55471e362905aa38b42c404348738fc6184c4088872a32701f48c9452d8a5a16d2275c4eb0b69470e20b807d0aca113a88ec06722394196832834ea35b01748d6480590c6201206ec7dd11261ebc06e51c1830e0bf483344f9892e16d227ac4f50b4a13e28dfc6410a421bda833c31f20ce432a8dec0db0f5b226c3d651718c9645c2447c7e30dee2044447467580d619d28ddc5e90c1103760e180dca2e314e48b84807915e201c1c25187a30e4244774516f83d645ba8dcc647012146de1f181c8a36b0c748ba51b3832e46ba8d8c691013545a6035916922e946be021809aa25b44b406d51ad8cde432c370870910de1f8a8d5c17f15c146a603590cb22d345a43f151a79cc63b94779831305fa2b728d2c4150875468e02191a1830a398a33ad17521960c6433a8ef4a33f036c8958828a33b17540dc519b94422a1c1e081b68f6b226c3da5199863a086a8cbc4c70879463620a804d2319461e29c853b230e3ba28b5d16b0119432e0f590ca839b0734876519581e605328c9c677082e11e489351918c461894014515b881e0c9489c917522b620b28c7c4170c8e0134237918d898e10e28c5c4c5097216d233ac55f02dd14f620b867508f214f28c4c669217d461e3208ef2a30b017c85f51838e1618c28c0c5f30eed45fe30590cc90df204444b4821913a21bc309478f8f1e20828bec1831cc545ee0f5805d219719bc86540918d2e1aba047c08f00020242826c40d006610a20c6c18d209945c620a9170a2f319c4866426d84da0e92853d0a7103945ce0f5866f064a086a776d1731dd945c60289170a2ef19b4866517583d619c410d51738e8a3bda8b8c485087542ce0f58181063a42cc047516f854608628b6c82d22b608628b5c7a522d3204441790c0a2cf0fc42fb84b4a2cb21ec3455163863a0bf4833911ea2c3003400e865522bf14dc21d428f8a7204c2142c28f050a0e928aed015104d45368a687e2a23707ac0bf831d0292446c10d515b90c61f828acc7851035455e31a868aa2ab1a2c8a9d07f10e945461528218a29f1b4476f514d902220bc85f508f882e11c484746e38dc61954318513b881a01a422a8547227244ec0a6514b82fe3b928a4c6550a6e42427e9c4151fa5451e02d814d000a02328a2c6610dc21c242a285471dd6105c03f8685089e1144236913f08f63ba443d8df110c6016c01987a3228705f40465141864a447a89fc45108da)) (q (ReplayFast.packedGroup 6 0x10d620a8434888317cc8e344298d02470a068c74f01a1071e03f901a829f105481d40df855a02760f5912d0431018625f843880130e641c98336800b1ebc22880df1dd6103c776866300121514220882d10c621ec2f6809d00d63b640f780651c9232bc00282371dbe1edc8ab86d10c6618dc31c8eef1de23bcc774867f09d21a5c20a86ab0c62130c37240099dda037c7758663104e1ebc228809d00d63b64030800504763b94345887910fe200c2438ee90012147c11b8edf012e053c03783f5038e398c07b813502de0bc418c834a838f037c775809d00d63b6400282371dbe08ec77283f51dda198c41387af08a20184345887910fe200c2438ee900121edc0a781ef00ca39240378521085206147798ef5069e1c1418c816d0bea03b40e3902b0f0e2baa3d7c7af0a8a053c06f8eeb000a01840378eed104e1edc22a88891dd11ede331840f22aa11023d7c06101be3bac04e806b1db2053c002806f22620cbc772800500c2037c775814f00de3bb48d9809b1cc6011c774818508aa282219ec1510051053e002819100c1037e002847b01be3b94030855d0679037e06f8175000a018403791a30135037e0a7806101be1a14002806f082e449a06fc0610aba053c06f8ee5067b0014030806f082e113c33e8ef11dda09348a740df800a01840c8814f00de105c227867d1de20cf477a8eed1db219940f58caf06820c7c06f8e4922621ebc10b829d2366026c731800f008203bc71b83e903620cdc1c482e3036e2adc17e91d48f5f0014030806f0fb2226c3ff834d1dee46cc73182fd23e9037e002806100de018c15690cb0fba224c3d7809b002201040b58e370382027c06f421b86c605b20a7c47b0009037633281eb0296086a030ce9d21563b940bf800501ba3a74776814f00d201847758e49046e439a0a7d0ab1dca001404e8df11dea3a7419080dd0d0a01c44488451082e113c2a282371dbe1edc72481c307ea053c1a788050f71446e2ce84f68f6f03740028eed046e3b7c3db809ca157001411d80dd9d3a3b6406e90aaa1cf1edc76f40dd80ce027477690e71dbe037472487b789da1eda06eceed00ce19940f582a301ba0862873c24d000942ae74e8ed900ce2244228914b1db23b94776800500ce02740398ef70e7646cc77991631cc5429604f80daa0a3007c06348919d3a2244002809d1be23bd44138eed214a3f96330814b228122467768005013a37c477a8661104e3a7477284431db200146f88ef506423bb433088270d1621d444d8891228a47526f8c47b082e156c19e4cb18b32167427948258cc620948289110813b473c04e48018ca2463233ac3e71fc9027604e8ee50cea11448d080051dca05d46f88cb08ceb2004772809d1dd619d48d04801813a3bb477580051db201c4400845108aa3ba400281751113011c04d48019002398c7768eeb0cc6103c44490aa996305fc74e48019db2200465850a590023b62658c09d030a3b92413c0051dda18dc31c8ef322923ba23f1c8110fc520960f5840f0fb2209410d8445063220762a2816e81e3070c04f80d8813b027477580f1239e3b92078ceed0cc6209c22884551dd214e400291491de642443288cb11db2065c6f88e9d00860c748cc87d911361ffc1a682f11dee04d439780f1103a3bd26f8c04320f532c677780051dda08dc36b8ede917b12642674675911200140cb8eed0cc61a2c43a889b0fb2466474e806f01ee19d2444c0051dda18cc31c918690df125c26747bb8dc2151c19287ba813b473c04e482b8cc64532413ceed0cc6103c8f980051dda198c20791491dd218e485548018476001229fc66321e502767728e631dda3bac3318005013a115477491491de614fc0c88e9d01e6200440ec6e10642151c3ddc14d0e1221bc3dd453f9cc63b940028eed1dd6115477491491de60bf402384510a7e3b648b1907b1d3914fe29f8801a3b63bd229fc0051dda3bac22a8ee9046e3b7c77291491de618dc37083f506a2200444e86d711123bbc37b86510a3e4242221d0cb02974294345409d800a027474e819102963ba47758eed045718e433190f4829700148a48487234d02767728e631dd600142218ed900e2398c079813b1dca3bb47758663195e14fc2218ed9013a39240e1814b0a8e3bd434189fd03de08ac0e4409d800a398c77284431db208dc76f81ef01e63bb440e8487013920767728edf07ea469c57187878e761022221ceed22b6458c3c38ef4885300f477686390cc6103c214868a813b3ba401e809d08863bd487382bf0f6f1b44778442990ee227440e84290a421e1e3948ef288870c8489d409d9dda198c2078319043a110c43f87b702920704077809d217e209c44e8787117a002a221ceed0cc6103c41584428a7f3b947768eeb0cc6103c002853f046e3b648f691988a7f001404c8e631dca3bb477586891dbe095c1fa8cb10a7e04ec6578e4903862a1c8db8a368a7f03cc09d8caf0a7e37c415f8ef10da23bb26f8c1ef1dda198c87390ed1dea07042a3814a8a7f07bc111821d0a7d32c67318caf1c6e06c48cd48978bea1ac624b84f08877175c35840059be23bb4306845108c611747748eeb082a001402b805d00b63b6474e8685224d00168e78df11dda18342318ee9082a1174775845122be14e4028843b0c2a001474e855d23b900166f88eed0c1a) (q (ReplayFast.packedGroup 6 0x48668d687cca42f482c7d4521585f241a4909d05306a1482e36d86d124163e72908c4bf1f39483e7ce8f7d0c960182906c4e31f3947e63228b1b201a47f28fbc6db1f3904f609e8782a3570b2c4ff51a191721d8a005c7ab0015123e24791f8966f430459b448f849a3d6c8d0848f1d2e09441218fa91dfa1994834863b111946868d08e4f00c6123c74b91ab1f3a09347ad91f71efa00f41218efd0c8a0be40fe87cd1f9e09447d486652332115410c8ed31f1e0ab43d7867d1f5d47de8fb82431df947de2478e9708a209347ad91491f660bf48d08e4f00c600ec32181fd0f9a3f3c8fb9205233201bc769520b89ba3eba8d5c45104a209347d48f5b08b2117c7c78f7d00e64812247c48f1f1e01cc23d91b2891f065c02182371e22123c8d9824d00de09441218f5b06763b4c7d48efd10c218ec3ed90372356116422a8f9d1efa448429c8fb3086e0bec25f81fd006e390a8d5c31d2355123e2438f7d091e3ea48d08e4f00ca1144115520984723ea28fad03703f947b62fa84b4a34309447d491ed1efa468422f84552411479e88e8ed2a34347b47be82431dfa09447d4824d1eb608dc78891a123ce010c7ce8e9720d21f348d69200a3db09447d491ed046e3c44905845108e23e3c8da91f4a41709347ad82511f5201b411b92051e2148269008f9ca40b011c04d8175229246cc0c89204a40f1ecc3e951a1a34247de1288fa8a3db19948fc51a1a3da390c11b8f110cca46847ce902b202a21dc8fa51a1846e09341218efd1e223d6c03691f708ee46847c751f78c76199404d91f71d2e223483451f783163b4c033919d863a46728f6d1ed23ee3e72902ced31d2e458c7d95203823e0f142eb8fb6a403137c7c751f9846e3c428f6c2371e2219941218efd049a3d6c8fc845123da120c7c78f7d235a21d48d151f99f6a0104036809b09be3e3c8fc84551efa181c8fdc4bf0a1d47e68d691450f9a3b4c834818b1d2d47de36d8f310d9e3ebc11b8f1109da3e3c22c87ff105a21ec33291f584863bf48f9c63b0d1547b623b8f9d0d9e13b47d751e7808a010c0208efd1d2e390c81588230db61e447989069049a3d6a269c32f0a6a071a266c4cd0b3a134a8f1c67100d60a947fe51dd8b3213c28edc2bf0cfe40a28ecc02902be03ba29ac21d01da05b2296c5350a590526079817b0291475e1ae8400a33f019444882a7233d4756171830ca3a316a42d984f2a39f187c35551cd87c6101a40fc63d013e00e413c80b9103e109a8e5c3e31dd1210e252906c8a0f1ffc4218506a38f0fac1d251c38ca21aaa8e0c067233146de14886169fcb18e47f251b590ea46b683f87fea34f17dc7e451a38c721a2a8d0c7ff0c7241fc43a91108dc71a5c371519d8c7203728cdc6370d1540ae01c902aa31b19048fe51898db600128c3cfcf23d145d629c91a4a2db1dac884515f808e456e3258438a2ab1694304514f854602728a6c3c11f6d452e1f181c8a28b0c748b4513b94f6051c54b513985ca040289bc2e9020144c62eb81b8a25f182c21351298f5a0362893c5eb039544862a08fd2a22701cc76c510d8bee074224cc4990155439e6558cad0b6943062fa81caa157129c213505f802241660378eeaa08b064404d503b80c6475a81ac665043140ce33e844ea057129c836501b80ca3bc27fec7e30ffd3fde32884389fe303dc7754fe98d1e1ccc39f8fd98dda18c27ebc77f08113bde4588fc51fcd3bd62f58fc89de717440dc40df813e037a778c7ff0ce20a8c3f1c82f0fc60862777c5e70d693bb62fa83f11f913bae0b5816f07d23ba62fa8fc89dcb1ce42044edf8d0a113a76cc677089d035606a878890fb3fb443e4e9d80c644ba731c0752261392602e91209c6f117489b48af834e444a451c1a71fb1110e3328442913b19a48b6489b80ba419a44cc1ef20551a763a9869c912b0ee47f44061882a0182443c05923ad21fe18f91ac90e301748e0486b80ba45ba371c4150dc521a6035915a90c7103c89c486180d646d242fc1e9206921762eb8ff683f307a40fc41fd83d207f20d9c1a10365109620684248857103421541c58346071210ac1eb042911162078444843307ac10c421783d6085a40cc3ed1fe1111e20784468ffb20643fe47c190321f02405c86b101521064358868902321ac42047a590221e923c6c8630f1920b6431882c8f97218c3e5483f910e20fa41bc887106d20d644c88348fe722643f94809914620223c5c8a30f1503d645180f49077228c41d480d915e20323fac8af0fe9216e43f88948f5322743d4478391361e0a309c8710c25165e42e859690b3217c2cb480d90b2165a405c8610b2d202642d8596870b202c1c247b1901a0e123c5c809070903d63d880f480171e2c00547838f06002a3c6c78d001532be31386ac9127069c8ce489180ca4622413c07d225120160359174900707b488641fb8c7e07ea2abc41b0aad1ffe03590c08fb3105482f47bf87c23ff209cc74f02711ee620a90448f6f105482c47af80fa40ca3c3c1a70f7d04060d581008ddb1d44376426f83e209ba3b8c74f0ee11dce3a787728eeb1d3c3ba41b7834e06da0dcc1a7037106fe0d381be841f07b41074437882a10da21ec4150879113e20b844e85df07cc177451d883614720e5c1a9039507460d481d0839306a40e444c387763f5a21cc4150871) (ReplayFast.packedGroup 6 0x154c2da44d3891e3ea40a58e2f09a61144232845d08c63e747c78f7d009a12fc91f814f086e18cc30a86551dfa147c29c87af1f6600c474b8ed305fe05e40798111822207f2269c14b1c5e134c02c925489a7134c2478fa924a63bf431d87b31f5e197c0a58e2f22ca0232923c49d084d134e2478fa924a63bf431d8faf0cbe134c92b9165a26a4592269c175248e3e3c0a58e2f00b6017402c8ed31e22393c0c48f5b0aba134a92bc7b30296022c7175253a4a6495672792471f1e123c7d48faf09be493a929d25524a63cc292acfaf091e1b447d45253829638bc02c87b30116052c7178059091e3ea47d7879b1f9e08b47889251855a40d23d9d2471f1e052c71780331efa00c477e8659247e1ecc7ce523f88d648fa927c6cf1f3949360bc808ca48f3ebc0a58e2f00be123c7d4865f248e42fa925c5390fb1491e3d98f9d029638bc02f882f0f4a022c0a58e2f006200cc77e8f7d2473196423f923e8f673ebc24786cf1f511e9e3258481247d123e3d98f311f5e052c71787a71f1e017c923848f08ae390c7be802d22e23a5c925879d0f3640dc7e791511e2208cc77e8275245207e432182f92471492e8b88e97029638bc721802d2493060c04352479f5e1e9c7c787b31e62491c8f18f10a48f3ebc3d38f8f0cd2052c7178233218e3bf2922c051224148fe0268060a40300cc86651f58966216641f88588f4f1e9c3d98f311f5e137c3698f9c89d7139c27551518cd645423d3c7b31e623ebc0a58e2f1c9e48fc7ad87a71f9e48f411e8f108f4f48fc7ad9245029638bc3d98f3100b23ebc3cd87a70116021c9238e43013e47d474b92011f1e19a411e914f1e2147d69238e4308a2052c71792491efa115c8fa8f8ea49349143258051049210e477e849d04ea02e2923c48f1f1e052c71791f5a32647d2922c14b1c5e00c41248efca47f052c717923f006600bc7be91711d2d48fe0a58e2f0f663cc47d7805923ce1e743cd90371f9e48f478882331f6a3bf439c922f1f6548f6335886aa45f0bec91e52078e723ed28f3c14b1c5e022c0438181030e3b4c74b919322e23e3c22b8f7c8f673ebc90387b31c86091412782391dfa3d6c788866b245e479c06f8e4ea3cf11440a58e2f247e3e3c03c8ed909be15147ce84611efa45c48c991e71d2d48fe0a58e2f005a481c22b8f7d22e23a5c17c8187247d490e24e92418c8a109a851c14b214638ba906c66b005a483291fc0870e7e1e747d99037247b190c0fe523b8c8a42aa91ccfb30e823d6a91bc669246b00b4866523385c60ce2905d20b1f1d48c60fe921da0a60d32903c14b1c5e017411c8f108223481c08847b3849e3d6c90e8faf04723c44335814b1c5e01741228efd00621ecc9188219055a393c26f8f8f091e45aa918c14b1c5e00c48e2448f829638bc2478457009a3df23d9cfaf029638bc7ce8245049e08e477e8f5b1e2200c4335922f08a2118422d8f7d1f1e01343259171234a464c74b851f1da6061c07982f9240a04443d987dea45f3ebc11c8f110cd6052c717805d048a3bf4018824f1eb64874046879b1f9e481476991ad245b464c7c7504fa09e07e290ec14b031238ba907c66b00ba4836156808b21620862905c4df1c9d48060a58e2f02f2464c76951bda37a1e6a8ffd1ff1f6547d60be8ed28fa711bc21c448f829638bc228845b08ae483a0a5c14b1f1e1f4c7ad82531f52123c87bd20b1e61052e3e98f5b0296198c90e414b8fa63d6c90e920100821f4c7ad848f1e6247d400b807100da3c44727903b0fb640dc36d8f9d091a091c77e814b08aa3df425f8437019614e41388e970076217a0a5c48f1e6243dc8fa80711e2201b4727814b207547d690080410fa63d6c0cd809b091e47d479852018fa63d6c11d8f11091e3cc49008ed300ce094c7d48665048e3bf4721803704ea217c3e68fcf22de393c10c82a51f5e1b6c9065201a402390a90bc1b1016948063e98f5b091e3cc4123825304763bf47d48f110c76199491487cd1f9e40ec72791f7091a485c900522b832241ea8aec49d217e4574213522780c64892822c06d20891f4e3e992271f5148a601b82751635489e3a28fb4a44700f417c81fca42f01ac0378191091e3cc404d802b008a010477e8e4304ea2c6c3e68fcf20fe201418c8e630a8a111a902c067063a47a23e9c48f1e621f4c91150f78c7218dc7be91491f651f4e3e98f110cca123c798806b242e3df424390f708b23e74902806d1c9e3ed4303850f097e390c912c09f229d43de90b8f7d22923ecc31b87d321ee3c4290bc7d31e2243d603586650c72115487a47d3891e3cc411f8fa90fa647d624691f68fa708fc7d4922504623bf43e982fb05f23ecc74b91490086065c29d8f7d026a03dc769921723ea3e3a90bc45500d208aa8fac48f1e6208fc90b47d3847e3ea41188efd0c761f4c8fa8e968fa708c477e823f1f52489c03890690fa6412c914809aa44f011c0228f7d244e3bf2912d22524561cfc7d4522ba44a45247be82f1244e08c477e5229891e3cc40ba83f506a1489e31c848f1e62487c911522585e20d047d982311dfa0c4c32191f4a447482c7c751f580e23bf411f8fa923ea46ca90fc03f08aa487c0fe51f588a211ec2438f8f1efa444401f91f510ed48861f08fbca43f40dc43b9110a1d71454875521d84a63ea290dc1b1142d)))) (q (q (ReplayFast.packedGroup 6 0x3c440a58e2f1c9e413c7d48665249e1e6c7e7886b24c23cc2827d17106a13ed6403889f0ead0d4674b814b1c5e47dc7ad818709b63c440178e4f00b23ed41f9904f245a3e74043879d0f3640547e7925922de3cc41a88fa904b6485c7be902b23fe390a1a8c14b1c5e00bc02c8187010e1e84825824506a23bf292cce4f029638bc02c84db1e223a5c01791f71eb6061c04380d51da619c40a4c6651f1e464c7d440d58f361ed47e7879d03d6481418e80f30c22085406a8148a42f052c7178e97005e47dc7ad8e4f00b2061c04387a120961e7481b904f1f6a0fcc83492171df948b692c8f311d2e413c7da83f3029638bc8fb8f5b030e136c788802f1c9e016404387a1226a412c43d922d1dfa485c7be82451f521994929c4632345485e0299217100548b63d0904b029638bc0c3835185f20d428ffc79d206e40540a58e2f005e48b4319864d23fe118c7d4522d80961e8482583f3029638bc0c3820f242f0bc41a8520b87f60e92827c2711f6a0fcc74b814b1c5e47dc7ad818709b63c440178e4f00b2021c3cf87f1209e3cc415182d2a09f0b6c7dace97029638bc8fb8f5b030e136c788802f1c9e01647da860b209e3e74043879d0f3640dc7e7916f04323cc414e82dd04e2482c8f38efca417052c7178e97005e136c78891f71eb6393c02c8187010e1e6c83f879d0f5209c41458e43013e02e424e84a71efa053c22887ff08da3e3a827cfb50c163a5c0a58e2f23ee3d6c0c384db1e2200bc727805924b23cc4827808d1c921e7414e87a9206e0b7413891e71dfa0a2c721809f242d479e17c81f8a09f49647988e971f6a052c71791f71eb600bc727922d1f52479c3ce879b048a40dc7e78efd24160be414e904ea45b114431986390c7618dc7be8efd24a63eca7dace97029638bc8fb8f5b030e00bc7278059010e136c788922d1f52199474b814b1c5e47dc7ad8187005e44d443d8fb51c6e3e3a7dacfb50d1548b69168f9d24b23cc474b814b1c5e47dc7ad802f1c9e479c3ce879b206e3f3c932829d2415479e0a58e2f00b2479a905c4db1e22052c7178e4f00b203c49058218a4b33a5c0a58e2f23ee3d6c0c384db1e2200bc727805901e2021c3cd8fcf22de482e338920aa45b052c7178e97005e136c78891f71eb6393c02c8187010e1e6c7e792591f52499c79882a3245a45ba933d2591f52052c7178e97005e136c78891f71eb6393c02c8187010e1e6c7e7879d206e499414e8219245b085418e8ed30ce248b2932c2dd048a09c458d8efca4b3052c7178e97005e136c78891f71eb6393c02c8187010e44d443d866508ca1a2a8fbd1f71d2d47ee23f91faa3ef1d2c7d492591e62136c7888665029638bc0178e4f00b247dc0459261a26a21ec345863b04823bf28a1c6592285496626d8f11029638bc0178e4f00b203c481d87e1226a021c045817908ca11747698f9d1f1e19f43d752078c860bfc04387cf03f9136e26d8fa924b2052c717818924c23bf472784db240e3ea2931c5f11f91498626d82331f51496611e8f5aa40f052c717803100b2021c3ce9037245e481c7d951ffa3fe488c77e51ff8c66196432b91ff1ef947de0a58e2f08ba3ed47c750f790a2152226dd1f71f1e136c87b5201809a10da8bac46d22e947de0a58e2f09b63cc422e866324023df49308031005a3bf47219259097e47da930c663029638bc92fc45d21994806331814b1c5e1174900525d8c6e00bc0c38e36a4b3052c71791650a723a5c01790cc9f6b03c40a58fb51c5d482631d9228a2cb1964029843c84df1a6c13744dba41203c4727814b1c5e136c8b2925788ca11747ce920b89ba3e3a8b2c14b1c5e01641168efd0062022a896c0330119136e26d822d1df93ed62328faf89ba3e7226dc14b1c5e00c43ce9037046a3d6c9178fb30e763ed2269c5b5091f03ec28e40f1891e03c4727448fa25a3ebc2478fa90d9e3e740a58e2f00b2017c90540f1891e3ea40788efd0c76136c2698e431f5e197c0a58e2f22ca493e0168059011503c626d8faf091e3ea432f80f1226a21ec92791a31ef9493e7d7848f1f521b3c7ce80f1226a21ec26d865f0cb2014c23f91a50a6e466c7d9512d81e21e6c83f848f1f523ebc367912d1f3903c60788ed31f5e123c7d4814b1c5e495c02e805f1e223e3c92c924ea4b715742368edea4b31a143d7525789b6052c71784d31c864956016808aa4a714dc8a1c053234944b626d8faf091e3ea432f84df217e3e3a078c14b1c5e016c26d8faf091e3ea432f86cf1f3a03c47c790c509b6052c71784d31c861ece02d802d228514ce43d9135011503c60a58e2f00b6136c2698e43005a022c3cd87ad09be03c472744db891e3ea43d98ed309b63bf431d853289b7052c7178451091e3ea42328f9d08ba3e3c2318f7d1b6e36d432c814f00a612dc25d91a50a56136c2da47b389a6390c2478fa9029638bc2328f9d08ba3e3c7d787af0d0a137c7888e4f00ba0ab404f912d24a114ce2698e43029638bc016805b0a6605f40434533829638bc2478fa908c63df422e8f8f08ca3e7422884d31c8600b46db8db50f3a1e6c81b8fcf03fa1ecc929853309aa1562299c4bb0a6610d43ec86551d2e0bfc7d947b3891e3ea47d7807f00f21eca929c14b1c5e123c7d4845d1f1e11947ce84511f5e3b7c26f87b39e22494472745598ab2) (ReplayFast.packedGroup 6 0xc02949c8490a4d4a461139100a51f0f443b251d787be475a946c3771fad4a2e1da86f50eb11f1e3e38a36a5133dec2a6527f86b610023e3c7c724fe2a1a943c6a10eb94a1635c8766a5070b8c18852818ca2469293fd27b0b0e2c0293ecff30eb149ee0ee8a98a4f3088419a527787ee3f7c3ad5275a1ba1d92938c6a1095947de1da91f70eb149ae2e88fb6910b3f043b347c78f8e221454d83e50ef649aa36fc6df0ea949ae1df926786ee1012442c7c724ce49ac3df927105922212939ca9903ae2882442ca990bca0f740eb8a5d14421ae47dc8767152622d428186a1110949c63df8a5d077e10041c885e507ba1ae43b388b11f8a2a640eb927124e649d43508a92a4eb2a641df8401072216f4842875b0dde0ed49378a6ca4e71ae43b388b11f8a2c842de86a10eb642141da86ef24da2c52938c1d71f722882937c11f062149b60ff830ea4d70ddc3e34fbb877e0b5c7dd526986ee1022933c7c70efe0ddc16d8408a4cb049c18852618d722202798c6191e611f1e3e38a08a4b322a442085fca1c71dfc87152578efe0dac204522d8dea47dc3ad4b3d87ca2b0e3bd84068f8f05d456181db03a607645108a99150e3ee42f38a930f8e0b2416b8a5d167a2a6c1f2877d0ee6448639b8404967b0f642e885e50d721dfc30484fd0d42220644087668f8f074c51081db153205d456181d9150e179c8908a9b0f8e1ae452e83e10efe101a3e3d121153617447dc8a930efe1824203840909fa0f841ef834114ba29ec09f85e507ba171c3508767116222cc45a88b71f8a1fe43ca87c70eb61b740e2837b05460c9a580ca3703b22822561c3bf078e2c0459e81df03aa2b0a59ecae303a62cf290ec5eb1fa9485e88a827ea4231fbc1584fcb8e0a0b847e551ff87be0d7c20251f7a0020c028ccc399052d463605681b2a2430f943be8406a22704b47db50ad9ffe1d62405c80b116d3f2e45c87689f770f842034fb387c20b127d4c5d122993e7638287649f1f0b84403485990b212b27bec3b10b8202cc08781b29ef7215445b4f5b80a23fda798c6270d553c461ef83531f753bf61ee81c50eca04ec38083389d4308741604e978ba2403a721c5d1037937d61ef835d080937867218df500d601a46f04df59c8637d40338de69c87016c02e805f1d4138be322922888fb11f48894db7a45e0bec90e44ef8c92192c7bd44c580b2021a0a5c1872446045e3e7808e81e301d47e540039f52045c00180f1029638bc6db8db509de13a4262802b006200cc0178efd1efa3a5c32685312349131672180f1000613b47c7814b1c5e138c7ce845b098a022a721c0f100063ea42768f8f029638bc2718f9d08b613a427784c5022e36dc6da879d0f36405481b907f0ffe42fc788860b03de01dc11c8233047a3cc477e8f5b245200c49178b1b03fa390c7d9827105f2028474b804922423df4213849d019e06d47f685b501f600a2851c67104313ea634881169da742a49144ac18c160862262c0f10006052c2628e2e822f000c078814b1c5e045c262c05f1581045e00180f1022e2b0207cc0f905dd045e7d48663029638bc22e90a3005600cc7be802f1d2e00b472190bf1da63bf432c814b1c5e3ea422e8663105e20b43d2887b022e0c1c8568539098a4592856c14b1c5e05d404741179da63bf432c8fa9000603c40a58db71b6a466c7d9830b0a82083c8b2828b098a097403b8116898b083c0628132822f028420a81ed005203ec08b9165098a12e485650a3829638bc7d4845d0cc6428a863c07723b5393e31d80310f3a1e6c81b8fcf10be07f481a83b104c2393a769c14b1c5e3ea47698f8f08ba413e33190c69f5f00c485492089da7000c27680f09c9f199402e903523d20b846d9c3d30f630acc3f787b0966f19c48634ac189da3e3a26dc52123190d460198e368293199434540039b66052c7178e4f00b2000c7be8033011644d443d83510292468c7d441498e9605221a8c14909b63c44332874b1f5105267ad814b1c5e393c26d8f11166e06240a483511da60c740e190c115810d466d9814b1c5e000c7be803309b63c441a891791f1d0d4659b814906a203dc03e855d02dd05260a58e2f1b66393c02c80031efa00cc045879b1f9e136c7888319067647a44028148966f3d6c6d9814b1c5e393c02c80031efa00cc045879b1f9e136c7888faf1da60cec430831d23323e3c7d481c308f22cda7d7c18f06a136ce078814b1c5e000c7be84571f1e11847d74829828a1e22001c35109b63c440a58e2f1c9e01646d9904f1c8645c429c8fa900063bf401882ab0116114423292110fb10aae31d80310cca01643ce879b206e3f3c42f81fd110e40d48f482e107620aa41558507900e1f94140400389b63c441a8805122e23ea43328539209e390c0a58e2f1c9e016432c916522ea469424e84bf1f1e11447ce87ff105220bc866850722561e9400180d903b6023a827d04f1f520d4402891f722423ecc31b814b1c5e393c04f802d00b203c429c91a5086e196424e8efd23fe1e7492b808aa3ff052c717802d0f5240dc05b922f03fa06bc7ad82f1033204ca8fbc4db1e22052c717904f1f5219947278451249e1e6c7e7805923d244d443d91ff23ee3d6a8ffc4db1e2219941a88051063a3b4c34580f70c6618ec31b8efd1f660c2c2a0820f22ca3ee409b51f789b6)) (q (ReplayFast.packedGroup 6 0x120aecca31b8619cc3c2838d073e0a64607809f02ba1afc814415d84f200ac18c815d0f3a1e843d4904b017212ac6538051187e269c1a682fd198a1ce465f4ca3846608f4651481f8956207a98ec4a914992d5629082ff16a9370e36b86cd1b321d146e1531b865e4492980cbed08ae4c02981c4df1b0d4c065f68bef08c2137c5f949a7835606a40ba818702f2328c638832f02d1057601585b30b5216842d7815d0116017c02d90e7232631c20aed2fd005616cc2d485a10b5e11444d384c5010e303c02f805b21ce31c426f8edf02ba133c00284a91595269e0c38181187e31c402891931317329c22b8caa930b16cc2d485a10b5e060c2628087207e017c26f8d6e92c3042c5654941872a0e6c228845d08ca35146a481c71dbe1a143d7855b06711e160d581ad0f0a26140f69049260200a44b0894104f24c6a4a0c5a10b6613441cf81a7072a2fec6d5898b0586337c15289a7016625024c5c2330da236524b0c38d073e0a644c281ad035607b4014861b041e069c1ca81a912c224fc7de81d5131526163c2838d073e0a640d58395035a4c0c4c282c303de00a497e88d4930b4bf44c293150b6606ac2d481ad263207bc014841709f54c6e3668bfea5fb4c6c97e8bfaa63709d413c8cb6a6334c6415382a319c54c662d985a90b4216bc60882a5207d4c560d681a901dd4c0e3c2838d073e0a642d981ab072a16840d681a91a0e2f946858c9f260609ec2688415005207bc1618cc9130a0ab40778c148f0b0e341cf82990b6606ac2d081ad0f0a341c5f29301193e09ec98184d1082a4c4e4688028a607327c13d81ab035a263c25484ab19fa33d420a802903de187421c848309020962980cbe51a0e16cc0d585a1035a07b4824802909a233d425588f88f0b0e341cf82990b6606ac1ca85a1035a4c04981878505824c4c0f690490052134420b931517c22f645f68bef00c63bc422a845717ee092c5c9531584f24c644c25313872a0e341cf829926021e1416093030b6606ac2d081ad262a09e49898985005210542689319931e12ac98bcccf0546307298acbe117b22f7c151827713094c4e1c6839f05324c0c13c88d08f0b4c0c1c6839f05324c042d985a109c6133c27684e3035606b49898279131e4c3c25484152092335c6b18029000a19c4035861d03f610e43e684510f094c4e27186d917e54c46858808a931f06ac0d6898f132200a2987d30f095212945f6530f97e612ac6a45303871a0e7c14c81ab035a4c0c0148bfb03da32dc986c27511a14c2e98584dd1ad54c2e338806b26154c0e1c6839f05324c0466f8bfb0b66168420a841709a235446b580390ce201ac9818cb704ea19144c88b1b094e1f346c18fcf261745bc2718c2ca607337c20b8d6b0ce210546a88039260636541258bc52613115c866530399be105c6b5806b0ce210546a88455260620b485f530380d619c40d681a90fc240ec10c8c2d053a03ba980c1ab035a07bc0148415082e4c045fd8d511ad600e49818cb7046208cc5e28d95260f118c982c66321994c0e13a88d4a60316842d9841509a24c042d085b3082a134413b86a113214c0620a930104f226442558ca704661b5c6a6530197be08cc36b8bf6a5ff2ffc3688be4930b06ac0d68985130600a297ec27717bd02a62ea80a9014216d41c781bca5f7078c0f289faa5f305840b28028a5ef088c12c52f586164b72979c41508321322978c3e90be2059c25a4b918bb617745c852ef87d2055c0e452ed8be2056425a52eb87d2058c0e452e9943e075c51a527b892e134270ecf6d1c3a115c7c04b0188a611846fe47c7a4f62c043e352e784420cea3e3c7c7150d4b962e186f50eba425429352e38ab213ca2aac5550b69149e28985269e5b0b3435c8f2ca4f71f1c51b858724f62a1a970c73b1e654b561d582cb25a94b7e32786ad0c4e1bfa96ec657041d4b6e38985ef0ee54b660908892a5730f1495c52d78e2611022c6c5bb24b2163296ac26105014b4e10e833aa5a304ec06981c4a59b0fbc3ba52c78ba23f72939c3e50efa4b1254bc0ad036d1f1e54b8a370f8e4b34939500387c2400a939d2730782068c1bb8a99149616f435183b90eb6227c45387e9258e29741ec82cd04c24a84403827f015a06dc808811f0a1e185c5498a6d0a060bcc7a952c786ee49cc1e083e1258d4b3e1ef92c8a59b161c54b52c986ee4b22965c37725494b263bf8404a58f0b642004fc38bca0f743828fc2a58b0ef41b48404a58710a476f8336a5833b3c0e18e4ca5274a4c45252bf8d724af61ee85e50ecd4aee24d80aaa573047c0db529f8d42140c4404f7d876e3df437a87c111564a7a95bc3df08014ad62e3875a8a0f098428352b381f64ac6373851ca04f0cbc03d9026a55f0b3493052a9877a101286ed0dd0ed13f0e0a387691f8607128ddc77d23752a5e51b8a970efe4aa23f2c8070fca09fa954ca0903b62a6254bd2a9078228dc3e391ff1412076c5258a9914f60dd474b857107aa102420280ad152e0b2416c83e50bc6297454d82610d721c143b488b10fce2252956c36b08094aa69548a36a5571c543b952a99412074c51045918ef605c2259c4b30b2217f2953c103036d4a961e08404a547140c2fe52a184c20b34140529f8d4e171c3ae529d8b8e163294dc49709914a6617092978dea47da94ac3f706fa) (q (ReplayFast.packedGroup 6 0x2ea402f86630072022c89a887b233502e60039125243633d43c286bf1a022f940f78cc925fa115467c87af09ba137c63b8d0b182a019c05c52fd83da07bc9248258a5ef340490d8cf50c722f9401c81ab034e105c67c84550e8633c49248ba91c6e05d40c38131189149260d4848d0f8d43fe0d581ad0c5a43fa90dc65108fe46f625e8438a32314e429b8c4905fe3442892c0070d7e34040d681ab16c600a430e862b071a0e7c0f68295224a33f43c2919108a211648d28cf90ada113a8c8c1ed03de09640d484870f8d44962d985a109961aba5b1c0070b66168420a861b0c52132c3554b5d8c8e1aaa565c6470d5926c618f89b08f0b06ac0d691908c7b187c35944a998ee409c664415d80b6022a08bc2010d5d037e34b8fe8817319ac06f4085897a185a003c785010a341c5f2815d19ea014c64f827b00a231240238ba9005607ec3e887d50f5644d435f8d01022e33f425484650172001c04541179a02327c0fd87d5226a2ea408b816919f2017c22e808a82d31ebc31e41179a022ea408b845d19f213743648d0a822f327c5d481ab0352045c0ba817925ee05a463b46bf8e8a346a31ecc0718ed045e08b81fa82bb02145f28d070f0a16cc2d0841d0c7a12ac268815d04f6327c0228ba900561afc213881b10463f3c3d2804f189201145d481ab0352023c0ba8179030e31dc678912502d608bc18c855d1992201467c46bf873e0e541cd846308ae11846808cf919fa137429e919309be0924119902d1a16345419f8c1519e23324156831f16d905762d085b3083a13440428be51a0e12ac3c2838d073e0a640ae8045009e2ea462486bf19e2061c5658b5d040a2d4a5aecc49034e2c2c98f810f16be2d8c23184570ade340476c8cf88d7f1afc624830916a6092498f8d0108c62d7a35fcc49083a16842d78d110a861afa0aec5a10b661074268808517ca341c255878500560e341cf829902ba2d743a48d1a96bb2ea464f84ab0c7a0e7c1ca839b03f61f5412f8255207219e4213845708c233e467e87af0a7a40b419c902882bb069c585804303623122042c785071a0e7c14c815d17f602145e2804525fa2d726e1c4a714992d760218c5f034e486a5aac1a90f8d02160ae878516aa35445fd802b010a32dc0278b5d1b2a370c9838d6b09da1b446d54dc382ba1e145aa8d5100562fec0428cb7009e2d746ca8463185a493c3ce879b202a3f3c815903b1b06337c3688dab1b8613748668d6a9b8719843318db51ad6156c2398ede96bb317c6a88b5d08ae11846b58d830cee137426f87af1b5630b4646809f054e01648de8c0696bb354462f8b5d0f3a405426d8b658e7e36ba5aecc070116323402f91931ad5021671787d5226a02146b5805f08ae022a042cb651c5e1f5481c91350f9a1eb4042924f24762d74616408588c202146c184dd09be36ac6168d8b813e0a9c06d4b659c5e1f5489a808f098a115c2308b6496ab00ac029804700a24bf465b8bc518be2d546038c8d1b16365442f87cd1f9e370c047808708ba01746b5925b19bd370e0d581a902ea061c892816b1a5e0c642ae832f1ad6201466f4d8b8056301c64691931ad6017c9244c0780b605e40434b65985a35ac5aec4df1b052d565fd879d206e2c6c90491e70c86365469787411b5d25861c681a707362c2c5b1810f12c22d4c1b6830c92c32584585481f813e02e20aec38d073e0a643c2815d103e09e42d985a116aa2d74267931d17792d760ae838d073e0a643c2881f04f216cc2d08c07083a12ac26881a9164e069c585838d072a075c0ea8b6516ba34de3038406980f0e341cf82990f0a05745aa881f04f2069c5d9805124362e625aac81f04f2069c023804316aa486c6274b558b4216cc02384d104f212ac526481f9726011c022804325fa1b5c5fb881f0e72301a40fcbdb17be2fb41c685a1073616bc60183150a862d520aec15d0dae2fdc3a28c068c7f1cfc601415d9b861e140ae863f1a6e207c36b84e31851207e02f840f04f200ac04f86d7103e353402980511966316c0f481fb0f9a1f443ea87830f5644d405a8105010d207e22b881e9a6f137436b8d66997f12ac231842698cf11942768d668c7f16cc2d084cf02ba09e41c6839f0532293425486d71afd057613c8dc30f0a00ac1c6839f053216cc0d385a1073605740fa81e90c7e48a43e687d5226a1cfc63384cf197e103c02f8ed3010e115c22d8d491b16014418a8c5705fe2c1c5a980b1020a1e0a65fc5b30b42133c31f92290faa44d43e887ab0f9a07a413c802b071a0e7c14c8cbf010e00ac0d38a4d142e234c254930f016201443c1810518ad32fe0038059017212a465f4c6782ba18fc91487d5226a370c3c2802b09ba319c769924f00be138c6104c67871a1cfc31f92290faa44d413c802b073e0a64662805f08ae021c9908d5900a2319c3a581871a6d4c863a585a1071a07d42d9839b061e4c840c382fb0d422d4c26880510e8a31b2990c7451a7d33163a28d7a997f30942768d6282bb09e43c2838d073e0a640d581ad02ba32fc824804f040a1cfc662531f834e2c2c087810916c615fc5654cc58b4216cc26881a70b5e150c3508b5316162d8c37a810f18cd32fe04182550e8e3312651c4270f43429c04546bf8a422d8a0aecdc30ce61e140098015073616bc11986bf02ba3fa235fc4e30db2) (ReplayFast.packedGroup 6 0x13ea5b3c0b910db21b416782cd149121b64368a42969f185c003486d85a2296a349c0b90122001c3238b930c2e1ab434981ad035618ac314802910da1ce45ea486d97662f241cf839516ce21b45ca82c5054e2d3a436c49d09be2ee43348233179a190401c840d174207a491487cd0faa21b481c86f108552d3e5e6838d073608cc11e8ba1175a0c3c13a82fb169d2d9e5d98bcd0c822f241cf838d072a16841cd85af174a0b0c1529315172a018c98e804f04922e642a1831116ce2eb298ecba5174248a47e8915096cf148417e8b66a3b70d641884f5b9fa20862048c0070d2e3d6c5658090a27b00c40168bde8123001c7ad9191016a02e45fb8bc11a9a00b40488cb31c5e19143ea9135198a3b4c927805f2639331622b91da81233314329913d01214c766b392f589da30a28bbc04f25e944f60d485090f8d3d6e00380b5073e0e3414a8f5b227a2fdc6629176a3b713746b35177835a06ac8248d4d0ca613746b3802d23b645dc6d051db89ba359c02f802d0d2e1ca46ce86410d561274651513d871a0e7c14a8733000e1a5c2d48395227a1d143b9513d8ce608cc1cf83950d8e138c1604f5b816a0e341cf8295198a2f046b9c69116a933160d681ab2092137409e8bc111771d145ea413d827a115c6628d66827b35343a28d5e816b001c1cf81ab071a06b405a88bb027a300c82482952321300e26e87d108c6117492d47d1977211545d9413d800e22ec34b80b501720e7c0d5838d035a26143289049052a04f45c98ba1177a09d401b920908b21f445dc87ab09da2e5440f849d0d6504f61c6839f035a06ac05a898520920a5445d8451017206a4232845d17e644f40028d6303d209d490484ed20661f343ea8c250aba44d44698a2d013e0164642813d098926164c2846308ca35224c2cbbd08be2eca45dc8bb016a02e497e8465264922ee05a84510172001c45d931f08c611744c28bdf17da2fbc0188651097a3d6c21a84df17b614dc5ec8c0300b2481c0ba81792645261601686d11976355490484bd1eb61f546319135130922ee05a80b911764bf24a0c0b3148522ee0d681ab209202e41cf839508c611745f68d551a8a197c26f82c5183a027c02c914f199e08bc4a040b5817235cc8ed9327263a00b405a88bb265f4c143d448bb816a35cc05c91db264e4c740d681ab03da105c014804f073e0e5426f902d11761e6c7e787b508e61b446188059110e338c3428edf0f5e15140a6cc3118c6324444380f302f2338c0a6831920514c8602c805b0f5e302a45dc02d011e493c045817500b61ecc60547a98da235ba05acd7323b64c9c98e802d035a06ac82480070ca607b40d386972642496c206863909c61374610809f00b2493c3ce90150f5247f4213851f093a1abc138820103fe02d4014813718a6041c08788bb0f114c866b991db264e4c8498ec1ad035641245f6931d17fe00cc9975327a3b602e46b986d1264e2f7c5ff8031265f13749828beea32319448c853278172476c6b9802d264e06a423987c6a65b14dc21a51db8172476c995c6db17e5476e2d985a1035a06ac8ed90490996001c32991c901721b6c99253298f6631f2992c6d11b0d476e05c8d732642476c992918901714c9e98291db8d1216cc2d485a10b5e439c7d786d100ba016402d8d6f19a6308464091db065e097a992d2091f5e1b443ea805900b644d404781750f6632442768c0aa6471ecc5ee5321805a4c1298fcbc9263b1b4405c530f8b6616a42784d73817235cc97ec6d11791467e04f919e9ae735cc5d980b925fa4c1e36d8bbca5fb13745dc92f789c608ac0328b949ae72e4c05c81ab035a41245d092090da240dc5e48877035a06ac8248ba10c7644446b9525b89ba35128c8c4bd0121449602f84449ae72ee436d84dd17792bb634b90b4956335dc6bd87251ae512a60f681ef04ad05a622487c6824b19448de40b98d7e340405c9159024a00ac5f28007073e0e34254845115622ea4231846508ba33d467e8cf900a6014425e8295193e312421a919103fa1f5489a863d02d12ac6023804319ea312422a845f19f206c480f8c15012a069c0d487b318ee05dc0e18ab08f6706ac0d4855d02d512a635f8d01017245640158be50b66069c2d084a9008e0114021924919ea327c6248cfd099640ac25388230f2207f48348cf103361ecc084809716411ece04b8aec89531afc68080b922b200ac5f28ba90952022c3d9912519e1456631c863b19ea014c64f5125a24a1cdc68a5125a26a21ec813c6610d151ece89a887b0f3a40dc80a87b319ea18e48158cfd0d16197c3318d0b09ba33e23d9c05300a2327c8348c48895306ac0d4805f00ba016c67c8cc918ee1a1492d87af0aba05cc1998cf519fa345425386612015049605c802b0026005435f8d0117ca001c0d681a90c661944329864f19ea327c68891251752015423187b30a3e04948fe88230f4a1e449178cf10116017402d84a88f6734045d484631752327c0d381a904be09640cc9027026631dc17881fd0faa44d43d951259a22327c67a838d0b420e6c2d780431892150c18a852105fe29c205cc1ad035602e4014841719f2449435f8d01000e486c67a845524922ea402f86630c722f9401c92f70a3e45648fe52f7a24a1afc6808007243633d40d681ab017200a45f292f71a22105c67c84552492))))) (q (q (q (ReplayFast.packedGroup 6 0x440a048c0b900aa02d4005808901222fbc02f81ab035a02bc5ef90490d262fb40fcc08b0f3a40548bf8426815f001c32380b9073e0e340fa82950da640145ff4091817202d402a800b0112001c2d9839f071a168401680af03ea02c414a8091099635148dc92371aa9024604880b9015e0e341cf81f5052a002c0fc898f16be014421889611562314a0fcc415071a0e7c0fa8295035606b4989838d073e07d414a80b9005a002c0d38051085e10cc5848b611562314c085810f011e1f3c0fc4ab1805a017c04240af8172015405a800b0112001c2d9839f071a16a42d085af015e0a548738647246e2df2057c02d0172015405a800b011206ac0d69049015e3514119824919a6348c02e881f81161e743cd90151f9e109c8658641156102be016805f2142017c02a81ad0356412401680b9016a002c044808b0f3a405411987ff217e44bc6674091815e1e6c7e780b904ea09c402a8007016a002c04486470122207c91b8b2116fb401465d4b2184e216cc0d585a90b4206b482484cb13b346e4278481f84ea09c42d981ab0b4206b46559049099646e46b79151022f08cc66940918172015405a800b01220222057c0b904ea015405a800b01124954048c05f00ba334c1198caa811316cc0d581a70b4206b45fb8bc11afe359c016845b081e017c048808904ea32cc0f69049099612446a68b2113b2277c0578029009e316c08b84258f3a022a08bd0150f12041c212408997ee2f046bf8d670122017c22d802d0b6606ac0d385a1035a045c65981ed2092132c2488d4d16422d7c4ef8029009e082c62d8b7d0212043c04490a70849045e02f845b005a0212048c05f08b600b40d581ad094e35348248cb3010b45fc769400b80aa02d405c80911afe002c3698d98801702e402a80b501222f046bf8bf7035a06ac20b808503de00a401580070b66168400584cb1a9a02c465986970ca6045a058c4610161002e0038697016a02445fb81ad0356105c04281ef005202e41cf838d0ca2412414a8cb303d209d4359805118b62f045fb802b034e127421984ed1852293c50b88d300b2027c40f8107001502460428007073e0e3432380910d2e08cc14a86ac81231d140488d7300aa2f546af84611b21461e14a8616969f1c6c19c463f830e0be456e409181720154042838d073e06b40d59049052a024420b81ef005201440158b4f17be2f6c8c98bdd00b605e4903863e969f06b40d5841703de00a40289049071a0e6c5a7800518ae09d411e830d1a4e324617c8a4498870e541cd853d23260ce25a7c46f1dbe06b40d590490da632ec98082750aee27fa048cc431779021602a80b901222ef46218055010a105c5a7930920f9310e3698bc88e83191c1cd85af0d2e18c43a087350dd9024605c8055010a001c32385b30b42310c5f0805d19220244265869301161e6c7e7915123922ffa048cc91012136fe04590b122a132466218be100aa2fcc05c8085035606b42308bed20924c248b89193227a2ffc5ed8bdd02f2362a621c085082e06ac0d6802d25ea41246488c9b22e2464c6218c7300b605e4903873f19cd324620b808525ea4c24016805d238a4c0429e9193010e36fc648879b0cde0c948c35309871a0e7c0d681ab20920a5405c839509da0b0412a837510d94c068b8919318c605e464851c5873e06b402a85b30b520e540d486b723894bd602a85b3073e16a41ca85a1035a06a42658b4f238b0b0c07784f6a2571b4c6a44d8b80ba47148a84b4f800e191c1cf81ab071a06b434b86af052a08040f68028816338bc806923a812302e4042839f03560e340d69049052a11bc12a83752645021602a80b5017206ac0d68bf7178235fc66d8b4f0da6366402e802d094e1184045879d0f3640547e784270c1621ac97a4055816a02e4048808517ee36645e080b100aa4c0466d805d22a21f748958d8aa603105c6cc81ab035a07bc0148051009e35346598e2f0f9a1eb46c5cd8b09be30a26c5c0591b15015605880b5010a02e45fb80911b320e7c0d5838d072a06b426f82c518520a9c02a9049052a32cc583c2751485015605c80b5010a2f04058809109be2fdc614809f1b320a9c02c8c5b082e00b40d581ad160e336c0f7802900aa08bc06d8d2b2256061c3cf84c4960f027c02c866b229d02c605a8085178202e45fb8091000e0e7c0d5838d072a06b46b38b07058607bc0588d991ace19a45e0802d261235325b3c1ab034e013c1838199025d2c1e05a8085178202446cc8bf701722d9c0f78b071a9a115c8cf931518512c1e05c8bf7000e0e7c0d5838d035a02c620a8651209212f4014829500a202c4082c47f265902c662d8cb304ea07a402f840f005a0e340d3839b1b3a0c5432182ff240e48a45a98b07020a1f34058878296cf024405a80851b3219a45e0805f01722fdc01681ab035a336c15282190fc244d40458457169f35348248258810b2d3c1cf8091071a021414a8b67263940be5f08ce319a6467c6084b6783da06ac0d68417205d2d3e1c6839f010a0a5404883950466262e16193148d2700b40198bec810b024400380850d262d3c28480b9073e0e545b382c3058a08f498f898a9a7f0fd469f498b89be08cc0d381a90a164c8c980898b04ea4c965298a1703ae28b2991cfe1150d4c7e1c6839508012d9e5b3838d072a436298ec5b30b52) (ReplayFast.packedGroup 6 0x2c01c8099034e06a446188c903a6233a01cc00700160e7c1c68395010a00e414a820304021aa40f682470f0a43fc3188401017100e6003800b035606b401c81ed0ca601141078029072a3ef405cc1a70352232446781d511d500e6042800b007202e41c681a7072a06a44e78195192209d44b08043012a30fc0d88a1513f6076c0ec8a291a6e287a4b0c1a90f8e02e413a896118e2002a4b0c00b007202e41cf8395262a138c26f82c316fa08fc4b04c71981e069c0d491b3245630fc63881b103862852648c1ab034e06b40d488d1145a285c46a802903a602544ff41958172001c00580390906069c0d481950a164c924e7c1a90f8e273c003800b0072120c1cf83951ae60b1416184df192135ce003800b0072120c1cf839509c613741608c91847e02d24e7c00b01720e341ca931517b2273c1518be104762fb6200886c939f06ac0d381ad0352236450c8a2f11ae074c01480951401258622a8cb2926b4ba454740b597da2fdc22a8bee810b001c1c6839f001602140229186810b06ac0d680850123186c30e8028810b001c005839f03560e340d68935005218a4042824b016902160d681ab126a00a431480070d5e02440d681ab126a00a420b8007001600e424180b90b660e7c1c685a9072a0a541188247139e25846a28ccf0cc601ac0428483199e138c9128c1c939f105c66d8d670ce201ac4e784e3244a30a24e7c4170b660e7c2d483950109258620b839f072a258416193152632269422a87a892c3105c1cf839509c60b044b0845519a63084332922692c30e341ca89a5059e10044e64091835a06ac49a80290c52105c003800b0072120c1cf838d03522fb45f786af052a092c0488bf6926b001c1cf838d03da18ac05a44838ca2011c24191bc810b0b0c98a84fa8073002c04281ef160e00e400389610d2e16cc2d084cb01720e7c0d5838d035a08ec1188295126a273c014861b0d5d273e0028d27071a0e6c0218c57061a324201cc5b30b42002c04281ef160e132c05c839f03560e340d3839b035a273c11f823b04620a5401c84170052010c04b8095061a2b2c6b9845f032a313c50b89ff021229126b9cd4d196609d46e140398db635346598d67094e00e413a86451636114c80684269563116422f8d44939f002c04280b9047e2ac24b0c0b912c2273c5fb86d117fd273e05c800b010a07bc5838961046236441c6839f052a16cc2d084cb0b5213c411881ef160e06ac0d381ad082e00a404b8acb1ae6370c22f89ce9b23361c3688d7e9ae744ac6aa4bdf882e13c24e7c27519652586005823f010924d65f982750009065649a8bec811304349724085873e0e540d681a90112021416180ee810b022405c808512c2273c0ca4b7d8b6616a42d085af17de09d487349d999b61b44671419589da1b6c6b34089871a0e7c0ca8295010a02e400389d901124c640578b6116c648243ea903921f240ac98b4b6398520a8c66d4b6199360a8c6074089873e0e340ca8295000e022430e862b0d59022604280b913b20e541cf82c1071a065414a800b000e16cc2d08b07099602245b08a4304ea329c22f8cb296c316cc2d48b60960f06ac0d68415008e00a2044c08513b20e7c4b0838d032a0a5400585b30356069c2d081ad09960224583802896c346e427b49d9873e25841c68195052a021400580b9000e16cc0d585a90b4206b45f7841709ee27640148047099646e4558c6db17ed27661ca839f058202e45f08bd90546235a4b0cb63087e0e341cf8195052a021400580b9000e16cc2d08961261e273c55884cb13b21164590c4531a9927660d389d9160f025c565ca93144202cc52549d9835606b44ec4ab1835606b402389d980524c3436d8cb2939f001c34b838d073e065414a8aca92c310fc2d985a90db62fdc05784f0926b09d46534195835a06ac82485b30b42132c0058195000d10be49a895903a625f20cac1ad035607b402280290c52194c3554089882e002c1c681a7072a06a45f78d45094e25444b981b103a60754629892f139e065420040858112358c042813d873e0e540d681a901de13b416140b5852a1aba048c4550f8d022666b800b035606b40d4808501de0a7404490491a9219c403582190fc2092c4168d7f08aa1ffa044c67100d62fcc00580b9073e06ac1c681ad052a001413a88d111aa086401487db008e40dc7178d48810b335c5f9800b01720e7c0d5838d072a06b41608c250546236446b8029008a0a54583800480ab10fc987400b80aa02445de800b1ac6017c21880b917e602d404485b30b5213c409e917919ae08cc0428004827b015400580911ac62ef405c80b50112001c1cf81ab071a06b422b80af1a92412414a4091800e02e405a8055001602242d9839f03560e342d481ad01221274217843109e246e414a9049027a08cc4b084a71a8a263e8bc8cce92c32fbc8bc8be0886306ac0d6913d20921a4a217c091093a02e405a80550016022400385b3073e06ac1c685a9035a2e4c2538bb320920a544ec4091800e02e405a80550016022432385b3035616840d68091085e2e8482484cb23924c3a217c00b00aa16cc2d484f1071a0e7c0fa82950172001c05a805500160224057c6472009024600380b9016a015400580890c8e0e7c0d5838d035a024422d84611a8a412414a80af200a35ba057c5b30b52)) (q (ReplayFast.packedGroup 6 0x13cc0428bfb0096069c0d680b11a0e0a2c06340b180da2f1434e81a90c2202c43e3461182fa023a058c21319be1a74058879b20fe184436d8d94816302145fd804b09fa16cc2d080b08f071cd46b5869d0426337c03a901b18591cd602b869d0426337c0428bfb009613f42d981a70b4206b4039807900fa2f146168c8d0f0635442648033019e0a2c68382a30db6022c6ca879b1f9e086410a866f063a36d439a8d2e8f0701f403c8073178a015c646869d0426337c3c18d950cca42cc69782410db6341a3c1cc8d185a337c1cf8395073611bc12282491a0e0b04697833505460c745b5469d8426337c34e80570f062f1422d846508c205a46b58d951aa2323403c9171185a317c0178249180e035469747838d3a01cc6b584590496365234ec08517f6012c0f681ab035a412401484171aa2114c6b5421389fa16cc2d49073042513be0c0808e842702145fd81ad009613f42d085b30356051682480b18992434a042c0ad028a30b40588213010a337c03b822d000d084e05884ef178a13f42d985a1015a133c2288461029e3542042c0b109de2f140a28c2d09fa02b41098d95010a0914003408580ba084403c807504920212109c4ef178a00b402e808b0f3a405405884fd0b66168405684cf205635440a7857d22c902c62778bc5005a05140cf8cb701623654232821319be0174367808b1f5e393a109ccb709de2f140588d9508ca051461680ad035606b40f78077000e08d46978189011e1e7480a9037205641a46a88c5f082a4782058c145185a02b40588cdf047201dc00540b1996e02c46a887830c9610542778bc509fa16cc2d080ad099e16a41cd85af08a2116c10984390f6e35ac34e800d002619dc29e85371fb11e0e2778bc500ba00b40d4808b0f3641fc3e3861188de1ffc6b540b189de2f140168461016248ec683882304721e9466f854180ba022a277c145185a02b40368961000e0aec6d586cf0f0505160a28bc501a613f42d985a1015a133c1cf81ab071a16a40d684f3082e01cc00384ef1aa2129c4ed85410c2200a4022829a93b713f42d98145178a16a4069847b09e5184627e85b30b4202b42678145178a16a406984f309de35440398007034e18443c1c2511b29184622f8aca8a83276c128845f1b2913be0398047160e11c430e8438828b034c27e85b3015a16a40a284ef20de002a277c0d309fa16cc2d484f709de34bc0a2802d015a06ac0d38213045a08e49278cb71b2a1e7431d9015206e07f491d922f20d20bc46a88daf18be01442a0813689df08d40a2ccdf00b2027c056809d1b56084c92790b10289084e27e85b30b42133c228845b08ca11846b58d951aa2192c3e987b7001a15b48194145813e016466f8145191a07ac016924f0f3a1e6c89a9015206e41fc06b887b0ffe0a8c6b58d07042647a488f86110cde36543c4800301e61cd462f8d2f09de091465b44ef89fa16cc2d080ad099e48ec9178d5109de01443e94213863a084c1928d2f00061cd46ca824123e632da0a2ccdf005a01640b4924f0f3a1e6c80a907f0ffe35ac3c18fcf23d20c640a247838c1619943378d951b6a10a423790ab1aa105a622d84651ad6464c6ca41458f3641fc0d581a90ffe35ac03e816902e50276156866b0139035e0f587ad1f9e086410a80d70c2205143c149cf8546297a4b0c1ad035201b4077493588b6319a0cac1a7035206540d381a912691fc651f81d314511f7667e8d8722a2335a354c5cb07761d6a169c17d1b150a3e680845d19f107ee2418073183a11546104195832a28540ee8a28832b078c0ea8a3e81bf06ac0d3828e812f16cc2d484f6810b337c6468d6b1a5e360c338845b216500e60058039172a01dc5d28075173a021406f8249175a0c745c98ba9012e2f1413c838d073e0a641cd8395066a291a06fc00b00722e5403b8085012e2f145c9807917722e9403a8b9d174209540fd87cd1f9e2014192873517a1025e042800b00722e5403c8077174a01d45d4839f072a037c5e482c3054a025c3968bd481bf0214005801b003a0e6c2d7867301bd02165d48bc1260e002c01c8b9500ee2e945d48b93010a0a942718bc8810b2e5403b8ba91782021412e4097973a2e945dc85a9072a0e6c2d78bd1067e159c2a3832516dd02165ca8077174a015c03c8bb90ce2086436b8bc50fb640dc9048ba10ca601d45ce800d034e0214138820f06da0c1c5cc81b102ee27ea042cb9500ee2e9402b8079177219c410c87dd0fe2069c0d482d30db62ef45ea8085142a078c3038a3e810b07540ec837913f500e60058039177201f45ce8ba900fe2e94151839501a60e7c16080848073034c2d985a9087e13cc01c8ba9012e0a9c5e4843f081e2e4c04f800b001a0e7c1c6839b032a08bc1198bc10d52196490d847f234a458414c85390622083a354c43f17661f4497b4195801601ec5ce8b931752015c00685b3073e0e342d0839b052a2e8413a8037032a2e643548bad04be45c45d9873f015e2f341878bc509a20bec2558b528d5306ac0d38199047a04c45e0851f0a721f448fc8bb2832b00dc13a81e901e61e0c3e6920923ce2f0411e8bac812f002c01c821f001600e403d8b9d010b06a40e18a2e80732e940058ba90ce22e4c04f8057229d002e00580390132025c0d581a7035a06a40428029119623140e988be810b) (q (ReplayFast.packedGroup 6 0x2746a88007001a02146c181e9006a2f14018802d196e2fec32c8060806b001c0f4809d1aa200340428d83028a2fec049803502d107a604e8d51000e015c0428d83028a2fec04f81c30862024c5e281e922521e6a218c0851b0602746a8814517f6069c0d48a150362317c003800d01bd07a604e8d51000e015c0068087180e05d40b4c0df18bd04be5aa809d1aa2001c02b80851b0601fc038807b1ad62f14646845d1b2a1e9c8b8916117f6317c6d7802d02f208cc9038cb6820f00b4927809f020b035c3cd409d83521f1c003800d003a02745e2846308ae00cc6ca8d6b12c201f466f8c8d020a32dc3a5873f1a5e36bc0c0831d1b6d0416003807d191a0074006896119be01e46168057048a341c05b874b1a5d02de1518181063a13148588214813b001c006806d00e601bc6168d6b08aa36541258c8d073e0e340d381ad013a2fec0638251052d02760d5838d034e0e6c04e8c5f032e04c4097853b0e960c3a04ec1c3034e06a40d88a14800f0e340d3839b013a36540b48bfb000e02dc6a8810516aa118c5e28043008a093462f8cb71a5e0c340d882f91435041605b8d5102d2001c04e8d95010a360c0d681a9020a137c0778d6b056e198c22a8cdf00d610c2082c0b71aa202746ca80851b0606ac0d68b5508aa35ac20b84dd005230b40f78cdf073e0e5408240b7820e2f140b48007016e0934697809b02ea06b40d58415005207bc66f809d1b2a45248d9922b1b5e317c8b18c8c820f02746ca81ad0356105405b802903de337c3328169000e02146c1805d020e30b426f8d6b08ba10c2083c1ad0356105405b802903de337c04e8d95010a360c1cf839501a623b422e8d6b09ba04166d582c7055a235a05bc16917f606b40d59049196e00dc0428d83008e01445e28c5f020a127421981071ad6137c616809f00b2060c0d88087016e1eac3cf4107813a36540b48bfb006e07a400381a7081e198c22e805f086230b404f924f14422a543ce81070f1110c60d681a901de0a7415b90bf0fc6337a082c05118be0e7c0b4838d035a06ac824829b196e2fec0d3839b020a19546d7831505fe084e50d8a45016629ba082c1ad0356412465b805118be05a45fd80851b060e340d3839b020a36bc18a82ff0362286a0cfc655020905a604e8d95010a360c0d481451aa205a40208bc508c61f1a0b4c09d1b2a02146c181691ad613746d5865f082e05146a886390356069c0d680c712c200a426f827119be07b46168cb700c60ab401f873482d302746ca81a902d21f1a0a2c04d028905a60428d8308ba11545e28d510082051625f90d281630e7c1c681a7035a0324066804b052d02760b480851b0602743d38d510066051462f819f196e19140588cdf047a34bc0c392230f9a1f5483f9135098a30b426f84e31ad636ac02f8669055502c61cf809d01620e340a28c5f033e0a5c65b8d07010a360c3d38d5100ba084c218881b1f9e45449858daa886302146c187a71aa200cc0d384311ad6115c9208611893a0332218d193180e3232155c457217d084e32280330f3a40dc0fe82ff16c9067e0428d830f4e354401981ab035a07b40258233049200a466f8d2f082e01740c3819e828b02c40428d830f4e3544019839f03560e340d381ad0092051414b81ed046607fc0148cdf025e105c02e8175033f35ac22b916a828b069c0d680c6816302146c187a71aa200cc11c8245049e337c65b8d2f00ba02c43e687d51f9e44d481c90cb1b6a067c16d814518be0124869850b032905160198187028a02320cfc0851b061e9c6a88033034e033424e9241028b115c29e8d6a816319140d381ad1636488c1388c5f0092031a04ec0851b062fec00381451ad6137c26e8c2d1b56027c0588bc500b208e404e8cde828b06a43e380070472337c03580b1178a10c422b8d5122e21d2c0a2416981622f120a2c1ad0356412406accb718be34bc0c380870f3a1e6c81b8fcf245e432c6d787291b6902c61cf838d034e06b4125825100160a5c02080c6810b16cc2d484fd0c2213cc0a2808517f601340588471035a06ac20a8073005218748d28785089e15bc04d40b1810a2fec0a2804d082a184461680b1196e067c5e2803100b21e0c4b08cdf042634bc06a808b0f3a1e6c15590371f9e365491790cb1b5e1c9c6da40d5842634bc0a28415010a2fec026878312c2337c5e28611185a01640588cb7006211940b48d95191a192c8ba818118be03540434213978a084c232874b1b29084e0a28415010a2fec026878312c2337c5e282130c2230b402c80b1196e00c40cf808b0556093c6ca47838c221e0a109c0b1010a2fec27e839f071a084a4b0c1ab035a07bc03f80288f0716a42d984fd09e5051627e85a10b6613246a88611185a02c465b808517f60514869827100822f1423080590d3b191401f90a91635184634e86108e6b3d6c58d46118c22341c27e873500ee337c6b584fd0c22341c39a806d178a116c0588b37196d1cd62d985a9035a06a407782bb09e11a760428bfb09fa18446838145035a06a403c82d501dd1846058808517f613f41cf838d0592084e14b81458b66069c2d081ad019a031c02684c8816302145fd84fd0b6606ac2d081ad0096051434e821319be1cd46b580b1191a01bc3c18bc51a0e1ffc41787a50482023c0c48d2e81631cd427e85b30b52) (ReplayFast.packedGroup 6 0xa3e36d828e8dc7269c08681fc851f1b8c8ac80810096327c0268cf5051e0124624814b19e2060c047879d202a136c3a18d108dc70a3c15584170102001c0d581ad12c21e7c24e84c70f56208c045879d0f3640547e787e320da329c66781ed110e00a403c86e2904706ac0d6805700ba00a40f68c9a8f570aac20b8961010607d412c479f8556105c4b080810106001c0d381ad0f23033c1498258851f020400386db051d10966538c4f0ca60a4c107830704b90aae0408083000e06a415587ab084a00ac0198031005e1e4427e879f098e206a3cfc1a7035a033c1498ca7187e194429c843c8f231e7c00344258106001c0d381ad084a1b6c064812f018e21ac138829310461e44306486b893a1c7c3c4481b89221f1a212c007001a21ac40d849d084a405438f86db0f1121ae025800d0b6616a42d085af04e2109481b885f260a439a212c425035a06a402f805d00b2334c61082bf01dd206e0d380cc8f571eac67c47e3893a13042638cfd20da33d2147c1a7035a0a3a3d5c05f000e069c0d6828f000e069c0d687ab019204bc063849d098e33f4138829319ea41b464f88230f231e4442f47ab8cc6069c0258c9f0f56013467a91590cc645723d6c5b30b5204bc27847ab819a09c438ec85f210242fa155c08105561c7499747a984e2033a3cfd0d30f1313042638d488e3b001c015803300621b4438e40db8b66069c2d485a10b5e06b487380db1a891c760d381ad1aaa036c65d46e3834e06b460e80db181d0aae0408007034e06b43c4828f805600cc0188cf5193e036e26380d98526033a06bc02b21990206005808100ee036406b89d91991035e005808100ee036400380d701b60a3c155802d25fd0aae332800b00ae022c3cd8fcf206a0aac15290cd19f10aae33290cd1add0a3e00580571a022fdc66d8d99005a36fa06dc00b001a0a3c06d879f1acd036e22e82aa81b30204271800b010201dc06b80d901b6359c5fb8cdb005a45e206dc0d70102036406d8663219a00b49958be481b7035c67c86db1ac5036649a8d7f08ba358a040c0d70016015c00e80070dc6194c0408d6719f230845f7809f0556493c3cd8fcf0f5a40ec669807b1902036406d829d054e35bc34b867f216a088434b80570b6616a42d784f30e3a1aac2b3850922750aae2328d6308a2118c2628d448103002c02b808108ba198c3d4807b246a198c22e8bd9218a0aaa3d4c45d0016015c3d4802d17ca2f647788be08f53198c92f471f8c72109a040c00b00ae00340038d0117ee30a4016879f01161e6c7e78081191201ec66d867110d502060038d0118522fdc005800d0f3e467c6cc869700ae00b4045879b0f5a41fc04f86e30ca6035c00e80830276218c0408da10cfe42d43d4829d0e3b1a5c2d985a90d8e1aac27985090e3e1c7489d80d88f53001c006879f00ae00b4045879b0f5a4292371c0d70016015c003913d051e022c3ce90370dc61ea210fc21f05811ea66b38cf916fa217c65546e3a27a001c06b828f260a002c0418259044a01ec02b913d000e035c147808b0f3641fc3ce9037003634046598bf7185232247178ed3233e218c6a686431b3236843718d9c851f42e4005800d051e1ea422e879f8f3e116c6bf47a99ace11942318d631a8a46443d4479f88ba115c90d8d4c8f1f303c4488cba8f130a3c67c8d011a16197c86640d78016020c03f80d704b11e0e23581248ed734042318cf4820f19ac8a88219055a305206bc00b00f201fc03e80570106001c12e80d709ba1cd40838d0b19ea332460a8d0117ca118c9064107820e1dac61886d118511dae155879b1f9e2764443923d1b311cd623584c4820f001c22884c50d26041c39a8463199e31f45b38887189e1f8489a8c068e6b041c3498bf71912336c5b1876a820f30a42318c1c81af020c005807f04ba01e403e8057001a1cd408380d71852119461240d788a2020c003878308ca26146428bf319ae4a04016809f054614e406b8c570f36301a3c1cbf71912336c5b1802d0ed7027c06b879b16ce301c62d410780f201f403f80570ed62fdc6448c2919b62d8c083476b80ae01fc03e80790db604166128c8517e6335c155802d013e0a8c08242ab811e493c1554735872a002c03c839f00fe0b0403e8007199230546808be518ee33f40168465241e493c685879b0d2e19f47e791411a2a1b1c3b58d1a898b12f40a7448b8d5614242794433a05e332206fc05101bd10c63c791be855705f45ee4111822235fa0f4c2b709f505a60b481d503ba25620b4c94b03ae275a0a2c96f127a078c4be412f8982434a088cb211acd035683c89fa812306ac0d68090813b06ac0d686290c5600a2042c06d23a101862d985a920ee002a01ac61f0d59001e00380851b0600d42458d94806b001c0428d83006a12345e24035800e02146c1803508e635aa01ac66300be00d46a88033000e1144030879b0115018602f80351aa241fc1554035810a360c23f8007810a360c003800d013a35445aa8035185a01e403680751ad62f14646845d1b2a1e9c325917122c22fec8d28c5f1b5e0184016851f01e605e465b864305fe044201ac12f19be2d5404e8d51000e015c00680851b0600d4646806f00fa2f146b5845d1b2a1e9c8b8916117f600b4030874b01a901868b887a7073e0e341cd824504920a641888802806b)))) (q (q (ReplayFast.packedGroup 6 0x1a4e01984270c16190410c8ce68903006c33b84170c8e1b8a237c46f0da635243ee8033262111be0d381ad19763554018869d011609c43ce80cf202a490a082cc9b199e00c43d09240812f025c06186bf00aa002c082846f00ae001c040864717de00b4045879b1f9e474403b8cd322a247246b740b7843e002a04bc0c30d7e0154005810508de015c00e80070102191c1cf83950cee258403e80790fa60b04349808b0f3a025c2408be117ba2f6405b8be889030e6c1ca8335035212046678c7318221034253809f11e628e44148a7c89031e3c2408c7d0ed6302a04bc00b003600740038741012d1e3e68f8c190ed7129c4e74481872a0e6c1a0831d016e0cd460e84a714f9041602b801d1ac6258403e8079020911be005801b003a1afc06180070102191c1cf839508de120433b896100f20b0452e93190dc71a5c36387ab0c61120600580550d7e0204003821f0dc511be83e800b00ae015435f8081000e11bc5f7802d01161e6c7e786e30ce6120403b807519a632046bd876b22e635da371c6d31add01560408055005a00bc371869322e22f6a371c0070102015401880330dc6329c24288008dc7001c0618433834e06b40fcc293018d03660188033034e06b40928693194e130406c40558186001c219812f00aa10cc21f80070102191c2d486970d561ab424e84c1098e09c414981f90d6a19a402f869d131d19a60d681a9057e01dc07741f980be07e4653448b803a430a219c007010210fc5aa84330902191c34b86ab09c6121483e44818c8e1a5c2d985a9091510ce02f808b0f3641fc7e786bf0102120421990cd0c1619a45ff8ed304661e3a240c00b00ee1202219c43f08664c648514481a2f21b8a10fc01b003a191c1cf83950d2e19cc31887ab0d8e1204271821e8f5716a41ca839b0b5e1c2c3b987390dd912062d985a909021b1a3d4c007034e06b406480c7093a09c41498c9f0c8a1e26213900d16351afe35f80808ed716cc2d4916d090303ac2794125890204923a3c4c1019e18363a5829304a914d624e87a88187020406186be81af0a7430840c381ae030c00380810c1a14d42d985a9035213c41c683950f8e14340ca84070e8e100229ac00d0016012402680830b660e342d48395035a06a4228832f09821d2c3a284030a1e13ec2b8858701de34fc29a8c3b140d030e00380c301011b8e67186692199030e00680c30015183630680808c2319c47fe460d801a002c02580830325109616284fa865f0cbc22b84611ac50cbe6a2845b1a910b161cf83951315030e32386970d56030c35642ab8c8a488a12cc2591406042c50d4259821e04344fd40d781ae02040d484790f8d0536006800b0096064a06bc081001a002c025808301ae05340c9c74b04a90536040800d0016012c024802b073e0e540a6902d038e08f4621414d88c2315c00291930e9619146428d27180e1f3c91140d7801a002c024804d189e064c006800b009601346538049189e0204015919318fa016c903873f1ab1020604180070102035c22888010ed60534231898518061eaa0c9c17502f24ca20a6c0d70102001c22888010ed6020c0d381ad1a9a115c2308d671afe105c260814d12c21e420a6c4611afe115c6b3803308a20e7c1ca800d0092331462d8d9909be30a41628059029a021c6c5879b19b61ed43428edf038e1ebc2a28319232a32220a6c17502f21ecc64440d7829a064c66d832f1ace096433880d684b305340c98cdb00ba020412c8d4d0066020c00382ab011632cc3ce86530526083c80a825d060e0c2462d84db1b390cbe0a6819319b601740408d0104b235340198007034e06b4197800d00f20aac614808b19661e743cd8293202a3f3c067916f093a44ba197c417029a02040d581ad065e32cc0f6804b00510cbe0408193029a336c02e82591a9a00cc045879d202a069c34e924104e218420c9c14d010209646a681a9084a105c4b080490096316c659864502960cbc695805b1912064c98d432f829a020412c8d4d084a105c4b0804b19661914024832f18b5109612c8083000e069c0d681a91ace109465982930096033c260881a884b017c12c8d4d0556012462d864500be0cbe019808b02961e74695901509b61d0c6ce42ab84b23534147c6450066069c0d6808b0d3a1e741389015248e033a12cc007009a131c869414d8102020c00381a7035a0aac20b828f029a00ac0198031005e25843c48425019e1b8c149860c829b0a3c1558081029a09641978417087e2584026925b1a91096604082ab029a105c12c8961009a33d43d5c6d11aa91b8e328923e829b053414782ab0dc60cbe26e8cd700ba0cbc26e84ed184a4c4444346e3829a096614782ab0102020c3718cfd0f3e012c12c479f825e001a371c79f26321b8c02c808b0f363f3c81a89d88f3f034c371c6d10f3d053604082ab082e2584024828f029a312462b86d109ba318a0a6c2ab082e2584040804b0c720a3c00381a70fc61e743cd9015206e3f3c3da886b23fa053426e800510be09c4066432f89ba33f20a6c07f082e258402586390dc60124041839f034e0e5441182c5038e097c1b0832f029a327c67e81fd08e6043c55d414d8d0a1eac03f86d11b0e053423985451dbd208e21f80d30f3e1b4480f47e38306023a3d5c059264230923cfc5b30b5216842d79303207d) (q (ReplayFast.packedGroup 6 0x4a2a01ec03d09b51d1e2ea91128e8301448ba471d80d2218a388c3e31de91b8e7f990708d7f069c42e469d83522062349c3c1037519a62fa8474824b194c09244898912457a308c07f1dbd183602988028c170f8c97645b39f6e06f405090208b5f04ac0df45a985c604b48ed45a187ba1d9229ec21d220114d62f08f9c890317a41f5877288f3125c28584f688eb0fb407681d088df0fa4171815706ae10f638a833886473f043b387630b260c8c403442587ce3a82197c5f707e21dca169c15707d20cd2162cfc90f8d0a3e1cc838903fe0a5a11ec3c3233249b210fc6c10e221dc20fdc4970a16133a0fcc07721d1064e0288531250105362eb81bc82971aec318413d8e22460a097c3f1221904960258293041d045e018863b1c6d041e2e9849721d5041603780f7031605ba06dc1d303b628a206bc45d08c63512064c2ff03f9030e1208310816b142435a4097863a0372030c4bd0d55015632280c28073018401c80b700e611ec3c2844f0aee026a01cc06100aa2ea401c847308f22ef436d8bc0810b0ce40e3403996aa015401c800710022ea403080851782261426e92fc810b00e420b808512c210cc0c9408580720034024804b0a7a2f445d08b9923262e741c6839b0e962eb4621830d01030c8417c8a6880c3015400381a900c2025c040803910021f443e34081812e018400381a90102021400588010f8e027e5588d6308aa3522042c085010302dc04b80610102001c241812f0016032404f8cf919ea1154924409f80de01c405a8cd317de3204332809e819301b40d481fb0f8d02d603780710cc606a43e38455016a333c04f8c7c812f020402a80071a022f046b380b7012e04bc0058bf700e201b40378cdb18523224338809f813e070c74e4097810201545e08061000e16cc2d490990352002c40081110f8d018604085b30b52114404b8487091a02dc0308d011ace032466d84f30b6616a433484f0819303240d681a900d6406c61480d701dd0326038806d19b6406c61440b7801a01040054061816e001c0d381ad03f2018205bc06108a202dc0d381ad01921274063827101b618e4061918881b71b6c6a440d980d61842061c03f0f1102de64f8cf5007e1ea2057c06b1139025e0408055000e069c0d6803917722f040578491012e01342638790815f198c02a803908a211fc5d98639000e13040d3812f019a012c1388ba1111a027204bcbc11772198c0f78451000e06ac0d381ad09221054328804d098e00a421e80cf00ae14e4138829317322e8401d871c81031a4402a8081047e22ea040c0070c8e0e341ca80810d2e087c00587450e961aac20184c10b4216a43048194810301541cf8395058602bc04b800d00ae02040369319016e030c1cf838d1486092c14a40c3871a0e54138825317d902de0038097001a1eb2040c055000e069c0d6803917922e944009151176602043ed84c1206e033c13882931742027601f86451635025e00580970082053204bc007001620043238055013a1d1435584c1012d02be2d985a9175210942d985a900da13ea04bc2c5012e33e467e8d0b199233d460a806b08a6227204bc2c5073e0e54161800b03560e340d680812632010420382531a7e267c4d0802881032ee45de8bc917662e9422991e280ab001c0618055016e020404b80d90c8e16cc2d480af00ee13ea057c4510016027405740d988a2191c34b821f001602be355880109820cba04bc007010202dc0418097043e02bc306800a812f02dc98780070186015405b80db0d7e020409280d9012e115c6698d8b03121d2c6914097a63a0b1403a809681b735bc22b845b1aaa486c6c340b781021afc20b80c312c202dc0058079000e0e541cf82c109024c641c683950e8a1d2c2018d3f14b502de20b80c312c2020404181ab035a02dc03c802903da064a05bc007082e030c4b080810cee0e7c2d48395058202dc34b84810d8e1d1429e8772816f16cc2d484f7000e105c06189610102020c0d381ad0e8d025e6678d5505a631f202ac0810352025c02a84750f8d015600380810186025c06c80550d7e1e7c005805701161e6c7e780b700ee334c8a884e31add02de2d480550b4216cc2d780070102030c04b81251a8a1e7c5f786bf01b2002c02b808b0f3a40dc71790e70f363f3c05b8d6f020e045a04bc5b30b520414278810500aa001c040809701b608cc65586bf0186191c34b813d03de06ac1c68395035a1914147805700b600a4640823d0802348c1fa8189029624a40c78c5281b7015408280970186001c04081a7035a334c02e846f03ea0a4c06d8249019e00cc691849d103d11be082805519a6017435f80970186001c0408647195600c4045879b1f9e45446b78697051e04f686a8d44820b030c20b896108de04f420b80c312c2041402e8059182104161ca8417018625841cf82c10d7e06b40d5846f0052027404b8081000e463c0828c1d199e0a8c34889a2820b07b40408007231e105c06189610d7e00cc045879d0f3640547e781050a6a1274920842716c22b0229ac08116ba001a082c1a7035a326c08285350d3911be04b8081000e463c20b80c312c21afc1cf81a7072a06b402b807d00f20b04240931908de0a4c12480cf093a1b8c019808b0f3a1e6c80a8fcf084e1a4c3058739043233b2371cc7d199e355468f866b2165) (ReplayFast.packedGroup 6 0x136c6cacfdf2111269e2fa89a68dfb1bf49324cb784c232da6c8c1471965362e1b392a8995732ac6788f5c9b0f01040ce485d878e21722d7c5d5078e02fc2d74d8387c6499a6bfc3e323d91da61eb876884e70ec413982fb05e63ed2180c3a9060135de1c481bc9ae703040dc487383d621cc10b4d6f875e1d6a6b5cc850ee905564c581550051359e340908c9ac7144c20f85229ab309841d8878a9aab0f048e64d51891a46ca3aec3b50eb935361a28300801f003c00f813485ef1f9c3c582f704fd268635183b91f8a26842c7875a99e3401434b8cf0934309841dc87e70f160bcc4d04d4986ea1012565c5f5034e3fd42eb86bf092e3fbc5654d45843a34fe1b082d29a6f138c4374d2f86c60cda62dc19109690b7e010801b01dd0abe1c182df18b60aba695c7150eed349e1df90e09a470d141954b3d877e0b6c59e45d38ba616d425c85429a3f0f4c7c742eb85d60cda68dc59922351bb623b809a8a37146c3764d1587ae1da4382814321bd34461eb90dd0659342e8d882549a0f1bd42e1810d23ed34061ef927e8ed317843b44cfd86c60efc16d92b699f30ed43d94cf58402025412f4cf18c2a1b1a676c3e31ff5339e16d83e3077e4362671c1431965337e174833899b7034415d8eec96370fac58d4cd788c61a2a669c6770c61333e1c48338988f311c3c54cc987d61c54662c77b0ee5084610880d3058132ee174853c857b0aec16e426f857a09ba65bc3d30d7217847e54cb387ae1c1486f8534856b0ad40044cab8d723d7a653c5cb021e4a5a64fc3e105ae100a64dc04b00920c323e9c3ab04fd030e06183148d7b1af43e94b95990a2e540654c918c7607f2140c3ab05013236006813099130c44027830e990b005c00680ca9903008c00a80c6893309ac05e849898fb193c3564c7784d64aea3abd1150ead31ce2f7877698e3194c35647698e0a1da2633c2e30df61be4114426d8ea609b2631c16302be00a240dc7511035317e024804b062509be053826e8fc71f8c04d49db878a04a44ed4acb8bea3fb45654c5b84220cd2414c747078a069c2eb92030d7e10ec41487a898af1ae46d64b5587d22d52629c5e10e0a14d428981432511313e1f592aa98930c3432b831098870fa419b4b078bea2c1a61fc3c502520c4c02581b6986301f40b74c2d87720a04614d1150eb930961718b6587d22d923e8c2e30fa130862e39286983b010c0984c198d1e096a191c3db0fd60c8a4ecc12313b13056130827c98231dec5b14c0f809a441a605c3d3100d301e3bd92c496a70b8c5a94c0387b62ffe35c82b297f70f8c7e441d18be2059c0e84bf78bea3f525f9c0d31dd12fbe0ce857702e524d605d8291126a00a25f6c26505aa0a5a5f4c68904b505560aa90c097cb0a2c1864be182b64a425efc3e308092f7633f86c68b4b16945edc0bb01552f664c590c097a31bbc187470d8a2e1c3437c82e6979b11547094bc985c60cd23f1c06f0fc52f162fa8bc1896a01d47e44bbd878604a405f81b69773227c5d9cfc10a692ea62cc859d09f50c6e18d8ba8975b17b4278429587320a523bac0410135087e00780ee829717cc10f814b0ee92ea61e9831f05524682560c5f5096a2b047e4420b8786082c094830c974b0b8c38a8336974301bc0b74b9d80820a525ccc3e508092e56008816e97270b6c7de4b7d88a21a2a5b3c25f04ae01c48744b6582c649e2361c3ef0d852d8e38a832e96c317843c84b5d817e0a525aac71b16a7059c19c49a7827612d2431c2e3134e19d43a8886291170b940b746f791161bda44cc5f707e22262172c2e501ee0c3259bc2e5061d2c861d7875896371c843bb4b0787220b94565c98b1f91218e171867507ce1d4c11441278dfa049c18946c38d861af44314ac182a2262a558c6fb040e0c4a4edc20506192766102831293af019c7ad49cf883e12c2443c1f310d51b16362888684d31d4c13483a4934f0f0c10686fb061d0c8e19182b0867b055419e49a18d46098413f485d818a21724cfc20d0df60c4a4c7c7150fb9262e0749104930b3f143ad497d81d6477a448c1ab05ca3f8a073c0e7112125861058123062525660ff825a926b095c038825e91e743b400690da91db17dc7ea48bb823204a4014466982ae19a244cc89900ee469a44ec1ff062522460708028911b12d47f7816e85cf0b9c3764431886200f2443c3ef01da4092435c2e50051218e1e18fe31fea0b9c318485d8bae06fa414c11900511446288854c90473edc0de80490195207e0de8fb70092436a40dc2e70749206620c8bde900701ec44c4801803e05ba3f1c06d025d1f762fb83f10eed1f4e36186308b6717542d944418e2a1102216c50908591f461f483a48f9f1fa496a4747878a1d1a3dac5ab09911ece35092b48f5b0b8c3d5c21d066d112e22584f4845318c438c8229066d0c16182829a8e331c3c38c86308f530f147db47a187b64aba054c1a701511e7e322921e84571154115443b801e10ea2d4c6fd0b511e461ed92848c87176c7f541118c6e409a064c6430191027e04f811081130ed404440d781ae1f423c7c3c524dd1e261e1926c8f0b017492841a580c645ba07ac1a501e91dc60bd91628b4317942d0453587ae14d223cc5e708f1087e2f9821e83f7173c0fd41958bf20652219c04b08651dae03590a28ec701f43d944db8b86))) (q (ReplayFast.packedGroup 6 0x90c123901b1a9e103420b8cdd1a5a1d4c3a88397073a07b4380866f063e0cdc8b286310c66194c32b8d971b3e1b844398d9b22f245fe15184ed185545e666e831f0cde01cc10b87df10b61c242a2847b206521ce152869510e5459666e831f07420e5c33e82c31b360a9423d8b6aa037105c66e8d2d0ea60e842d887510746169c1cb859f073a07b432c84711ace18c46d183370cfa0c7c1618d9b054a2daa3c1c0450ea61d440f6901b082e459432c86310cfa1b5c36886db1b5a1e0c6c45165882e1d4c3a881ed22ca18c432e867d234645d63688d56a2cb194c32b915d0cca457e36b8ce0a2bb1b5c8cd8db0a0370e841cb915d22be45bc80d829d058245948b9c6db09c633628b2d19b01b235d439d8d7ca03745bc8b28d25199a1b6c69484e32036306a8b7c6630cca33528b2c7530e9e45948b5c67b0d8d45968cd916522d6371c8b6c73b1b9945ae18f81490c7245a46a3516599aa44ec668515f808a1d4c3a881ed082a1964318865d22bd458e36d8cd8a2bf1b5c8cd8487229210e46d884bd0db636328aed15d0da235c28aec6d10dae36b489d8d570906456636d8d88a29f35a46a78457178544fe31c86371ab502767e8809ca27b180c2ac513b8c721154888512f878206da223c0690a8e111a895c2fd08611b0e3a786c2a25312d43e34c0787e2301a662c3e51989447e2f583e30969410e24b9042a2370e6c1ca833486371ae418d4b738a422dca889cfd110c1214e036809a8aa3214c2a850bd8ce242f2886c2ff1ce1441e1f884b49dbf0f0476f510597be1f1a549c5051525323600c8c8ca2070ef485184048dc70ea416886a30dc5338e1708ce2a2030b6c1df91d6a1ff0fb42fb8eed096a054407350f985a20fda876c1cf189d32ee1a183f69173098445c879098ef136c37a9292974b0f740e2443b86b22e921eac1a7087507461ea81d093b30d8465d436d86da27622d4c3c117bd146e1e285a8819300ec06440e581ca31da176c2ed0a350e7e1cf80390d3e0e3414c482580d6209277ec5e51df943a62f692e2a1c301d48ec4fe98d1a3fa23ddc06b0f75437e03e92c2910f0f1445d88870629437686e893d03c2247286ec1d703b6246286ac55d2165433630d86290d6543261c38338a18b16242bb844e824f0dc40934b4d8bba177c2ed8b4ca18714dc18850b98bba177c52048018b462002859c07d089d42c600b800d018d42ae3428630a153450c12d4fe3892e3f8a852c615089d428e1c88387061d428600f80110195426607d8130a0e307b4838508d918607944755081882e41f62d385b109e141e61de90c881b717e406d507783c223223e8c1a90fa113368a1828b099941ce45d8fb6a0e307c414b506f8dde1d52836c05f0455317e62f90daa09316ec2dc8a9ca07f4a745165035829e10d43ec8655062540be324864d061d409e2ee858c9ffb3ff421b501f8c964692196c3d724ea0cb280cca5514ce0b2c54840db81b627f40f08a1481b7036c0eb89faa00b29040ed8a129ffb0f14094804d036d3fee1e2888706220c3c0f688ba9fc7175c2644fd983da44fa7d7c1ed1f5d30b6353826118592cae59586a7169118f630a863c9f972a1c0f18a209f6b17cc3ee83f1085212d27d7c1ef04a93e76328843496bf12ac5af4f8f8162002a7adc74f05c6471a74ec123022a262a6aad2fb143e0784503428f851e0db43c44d27889e188428e4cab80ea01dc5e44c4fa5d2078c0ee8a1498330f140d3886b9fea21ac1d24b2d889e13c2566cacd03b6079451a4acd93fa077450348018b5613ea3fbc5db0b191ec600b8800870b2b1c94e8ae486570064006813683a3178c0a381c482e32cb40e98acc827b07442f983e502e229d45328c4f15060b841e9813d147e068c195834514224b2c5148d2714a6098416683b30b961a8c40387e5113e0bec3ae432b989e2a0c53a83e50ee604e435b8e9d147e1c045148d2714a60b3413083b303460f4c17083850f621fe40e1832a827b17cc6278a8314ea04f43fb80fd81fa355209ec90d121217cc09c86bb07ca1dcc1a28a11183204f23fbca75145217cc6278a8306ea05c4532890d121217cc1f287730e0204e435d92db027a2aac3fb8a11183330641048ac08fef06841e982e102860cac3fb8d592032294a0e8c37503a12ffe3c889a19ffe1eca0e8c1d108111fb67ff875a83a30dd40e88a3f05b60b6453a82c9155e29941ed86b914a61a8c65589a111624af20e8c37507c60b6c16c8a750592294c5328261155e0f6c35c83b10d4632ac4d088b10fda1e445b08bff0562164c55580d306360744541422782b6089c19d4ef187ca362a76fc5d503791ba61e08b9885df0d6c1b382ee85bf0b7c3748630843f01b410f809a884b0d8c10e800908493a86306820f0ca6132274ec3c107ca3522558c36f15612d761008b5c9c9f0b84142c2610f6109be05f811d036d06361f88b6325b605ba07ec32f07822f7c1f885f7096a0cc45e08eed01a2069c3a780fd074a09bc14281b725b6063260cc32f0e160de42fb8fd501a23bb486383f11582052c04a8c189b87007c00c80ee8dd3122c01180ee81fb03f43744dbf86da081404a82548dd31ba41774db599b649a26d7c2611b6536ae34780950412096a6d0c1cf05b936762c487c69ae7175c08e8d729977054c65d4817902e14d26ccc3af0686) (q (ReplayFast.packedGroup 6 0x335422b8cd0820b333463d8d2510d234ea079c5a70b5a105c2b3839d072e0cd43a789bf13c6279c3828d3b19d601a618e8c96800308c41218247000201a408280f31be2085c80d839d072e0cd43978717042a347210bc2a708aa085a10ac7510e9e1c8c397867b042903ce082806900021144123824304620e3c1cb874f10f203cc38f8ae31afa2dc630384010f012b8e22a8ae296d335e422a8d5c81e7169c2d68567008a0e3c1ce8659228610e48a4851f0a720c44107885d01e62c6669d8ceb192e1eee63587711b8d03ce1c7839d062245bc1cb83350de6333463d8d25189a34e4192854701e61eec5ba810916311bce8b786f318ea33546228ce90642151c17e8b748de70c7c3798c95187a320c31b82fd0dc2223c40246f3a3821f7c42d86f30a8e35d43b88c548de70c7c88e8b750e121bcc6344ae398fe33446908cf723820c740bf83f520c9273632c874090f301cc082800108a2091c12180450b4e0e5c04d84b5072e01cc1c784010b3e11448d98fb70b0e21ce6278a3f151e07545144105820a00023ffc4dd1a951e0e3688d888e3f1c7c22c845f1a8d1c7e6b284551a9511de36d8d64854f1cbc6be42178e5e358210ac6d11b8901a6000810500d106966d181598e5e369a082c451008a48aa034c24b046233740348d690486091c6968c8b10c20c743ef904b1a0634b41fa817f069d01a6121824b1a0608c466e8247020a01a466e8d2d19160c741ce8397066a0e840d284ed058605620d2ccdd1a5a322c18e839d072e0cd41d08214820b092c1188cdd048e34b4000845104860e841cb839d0852368c19b831f020a069410ac2c102b3340c696838f072e05620d2c105049608c466e82471a5a000422884291b460c7c1ce8397066e090c68183a1071e13b4161815988020fd45b441058486092c681823119ba01a615280688003092c0008159020a35a20acc001049621cc11891ad19b90416000824b10e63f3c1238d2d046233741218d03020a322c3a8874f02b230ac1518063034a0854865865d06321c7c6d14159849608c412182470002340c20b88731f9e34b466e87530b620e8c2d3859f03da13b46cd866b054a085c0ac831f1ace368a0accd9b1a06194c3668d96820b019c430831d22a235a410a8069a2fe366a000c87320fe3f3c12382430462305c0008069207619940828c7b181a056464b831f100a085c64182a509da324a0accdf10ffe320a082c665240a450469d8df10ffe3492034c231000221cc83f8c75020a45bc66a8069217d041600085a7072e11ec89440018462090c1238873182e1e0c43b901500021974332810522dd00061188243048e21cc60b8fcf0ea21d3c0008159207647a418c82a708ee210e340871f8aca1c8a23bd07f1f9e45448f483190ea21d3c2af87230cf61ffc6b842a790e63f3c8a88247054e306c69984ed235a3492153c8731f9e454483f90cb186e370427687ff1af10566000823110e641fc0ac90bf19a905661188247048621cc60b878310ee4054082867d1b1d04161ce83970462091c6f88337082e1d4c3a881ed203618c4668865719d200f4622855d020900060ac8df102b200041188243048e21cc60b878310ee40547e7887900d62b8c4e682a7054a35c433d901b1a8e138c38f8477093a210c8158d6d17e20a4c89942a780d630cc1c78397042e0c6420083f5054e061462a855f020927361d08751072e1d3c14e82c3042e19ec18c855f0e4521e61188247048621cc60b907f008a0e841cb81ed19aa0194609887922e60b0a43cc9cd19aa30cc1c7839708020fd443c8065182601bc5b88dc3210605aa5b8c3f500ca304c0af88eb1315273666a8c33071e0e5c20083f522c6281c43cc39701321f1c4e68ac0854f2dc404c8ad282b308c4121824710e6305c3c18879209641fc153815895c740ec0358c2282b330cc1ce8397066e0e3c3a7840107ea459466a8ceb1706458c0ac809915d61c142ba8ae882b31f1c5c78ae30e0a05645c65163830a311408290838a8a420a5c1cb83069e06148b18c44a2cb01ac6bc831f17060d3c0c28c5522c715d40824c339a4a01ac666447799b201ac6b242a78462091c1218873182e0a9c61984769b1f1b446724c3389be458c26f8c330db634a2619c31f185f1b6c6c74477854e08c4121824710e6305c7e78477207630dc18f8c1a88ef169c1cb86db19b211dc16242a7882e0e741cb8231048e0cdc1218873182e3f3c3a983a10ea207b48b282c114b20a9c81d82a5186619f480d8631183e194c26e900b185e129461342a7882e1d4c3a881ed18260a9c672867d203618c4668865309ba402c67084a519b145961ce83970462091c19b9178982f3f3c1cb839d199633cc8e08c7922ca0cdc68b831f219620140318cfb182e45e623d855d0322398a8b2d07f1be21ffc67d4873848608c4125887510e6340c8b28ccaa2d71b3c67f51658cca466c689868b0c72452467b50bd8d9e33ec33e8d0c90e721d412382430462092c1cb839d0f0634b466e88731ad201ac8b2870110d20c7c865833719161f840c8882d217a15140828c5d1a5a0e3c1cb840107ea061456f5165849608c4121824710ea1e0c4398d6922ca036466e51658496368c1188cdd0ea61d3c14e82a522d6366a80dc7530ea207b420a86590c6121ce12588731be2368a439c24b0462) (ReplayFast.packedGroup 6 0x63c29c914308fe11ac6c48d8d015e18dc6138075104911ae22e91ad10ea466c3678dbc86a303cc0f5845d2036197404b835122da371c222d1b523350d4622e91a883d703cc000868904ba025c5d381eb0e762f5a0f5c06b203600045e7863706a2450c28f853917360bf40f58bd321961b84447435180d6114423f8443177e2f4c367867b179507ae33d81ea81e7406c000868904ba03cc5dd867d03d71eec5e540f380021a2412e80f3012d04163c0874c81e7406c3d180f319aa35b402e86350d9235c433d8d79088611448a185390a6e31544388d7481e7406c32c84150ea616c41d185a70b3e07b46b3867d01e63704364800281e7406c33e80f31b5a339431a805d088611448a189cd0a6e31944388dbc81e7107436486cf0e3a36142359143139a14dc63088711b61025e00080971a42406c0798d250cee19f412e81051a5903ce04b8d21203603cc3468d2c81e7025c690901b00022ebc666805d0d12117412e865d0f4634c429f9156812f333404b8d2501e634b40008baf00ba08aa079c001175e025c6928457199a091467981eb0ce603ca0f5ccf3199a0364079d1e31a6503663a9874f0d8e0a7406c40978ea61d440f68417012e34b43268cd2812f33340f6802f00022ebc02e80971a76105c344825d01e619f4082cd330d921e8c69840f38c7219bc0008baf081a01740f587530ea21d3c0f686310ca6195c6988d3924a61b8443b887510423f3c34a82191a660a743634097882e1d4c2d887510746169c2cf874f085215943408d6708a21c8c319868f06320374696402f80021d441cb874f073a0cd40798245012e2ebc6668d2d18f619940178d3b020a0d4469091a3088a085469244458cca017443a887b1f9e41fc89a8805088a050c1184351a03619ec6998053048a34b43678d290d92486c698410588c611746908d250d02406a017c001012e2ebc666805d18f603cc1228d2d071e0e748a087e11f9e44d443a8105005e1144231845d1a4234944e6860d2186450a017c1111a7245dc626802f249904160798245012e34b414681050daa34c2082c0f3048a025c6968ccd18f645043ed901500022ebc146828b1a622fac153810508ba0d4469241058e0204141a8c6f30d9234ca153c02d0c6a32fa04bc0f3048a025c153835119ba322c02e917b03021f8489a87ff1a9e00cc04347ff848a33748bd87e1226a06043ff860d05e2226a3ffc24519ba017414587ff17f10d46079809706a21e8c4e286c919c127163d182a700ba45ec3f091350d92323c0c0889b05e227141188d52938b1e8c306828b17fa1ffe01680868e3b33646688cd50e6a33821a8c09701e60a9c1ce8397066a19843d1835119c231d467286350daa016c0c089c50d1621d443d907f226a1c7411887fe938b118c22e87ff8de633521a8c7a30cc201748658fcf10ea0d446498c8f22ae1b54231845d0de6320a3d1c7530f450d4602e90cb0fc244d40c0808f0302226c178805d21961f8489a823108a2119422e83510de6355c8a189cd0a6e31943b88dbc8de719f480d87fe86a31c042d385ad0ace351c8a1851f0a7214dc37942a7848a00045e18ba7173e19941a887bb179619f45dd88690a8e0a9a3ddc7530d922f1c3d1c28d18e10d468a08fcf10ea00043a9875103da406c5da8fe52276117c5dd8bbf082e18c43298bc70d92083e26e8bca812f03cc122839d072e0cd400087510e9e083c04b821517a5025e3a8874f012e33ac10ac6810429025e02e80970d02368c64b91c103021f8489a82311aba023c22891430a7214dc3dd423188c644b204bc05d082e1d4c3a8874f03da406c318863304620d4410a8097192d0d463a8874f06a108c63a8874f04620d4610a8da284631d443a784631aba08562ad8722841f03cc122839d072e0cd400087510e9e083c80d8351046208548a7872322de15143d1887f88ba118c6a347a380020a9c5dd43519bc221fc1a88bc3174e46745da435190fe1e8c1a8487f8ea21d3c6458c97190631fc8b787230a8a11148a9913a8f470c740c087a310c247046b447a38ea21d3c3ef87e1223244d48a3808d0a8a00cc3918d5c86a3337463a8cd519a2060431c8350841f000407982450cba083c66e8ba718ea3354675845d0f4644d443d919b0e5233a23d1c18108ba023a107c00101e60914107867b1b462f4c64b8d7908ba47040c087a30fc1083e32e80011bc203cc122839d072e0cd4343820f063a2e7c6458c8308ba14fc43f4879a0fe47921a6d1430a723172153c45100022f0c5cf8455223a2ed45cd85392285083e32e91e91f9e21d43ef904b0c2a09140008753054e21fc43c829d05aa1ab410789c517862f2c3648bc6841f1974000820f1786455c5e3420f8c2a19740c08e49041e0d3243cc65d23d23f3c43a8245000221e443f49c58002060422e834d229e0bc4306420f85e200ac107487f973e322c22e919b19321c9464a487990f211448a248798b4e0e5c43f88791796366c22e912890f31d3c35c8879170d21fe5b588798e5e369c22e8bd681e7000412e868d01e51c5e6b0845717ad03ce0f6839d072e0cd4000825d0c9a1ccc3a987510b4e16b480d8631082e159c39f87450d2203cc10a82311afa1c5c22b8c7f1a42356c2a3887e8e2f2ebc5cf831f0a8e2712118cbd31af2115c6ae4217863e0c9463d4215974e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21d41018bbb00d621e2102c05d000200bc1208bab015e036443a8fcf20762e5c1018bbb00d645445e582050cf62f4c8a08b9f00ea0de443b90150c72115441280f70e862e6c0f58bce840b000480d822b1769080e02e8001005e09045d580af01b221d47e7903b172e13b402e8001179600bc1208bab0da202ba0f5c455007904163a986db0dae2efc0308bc681b3017400080d9176a19640178241175602bc3328753020a455c5e386db0d5612f45df410580ba000406c8bb5005e09045d580af08a21b6c36b8bbf098a2f1a06cc001005e090402e8bab015e199431c913b0d162eec22f86d1041e2efa02ec0af01b2041422e805d1055052631c846320990416057802f0482041480d814906de014a0a4c1490db642f20a4ccff1aca19f43c14105805e03643f09135015e0904082814908ca05662318d4a8293080c67b86db1a950416017874301b23f3c43a80af0cca090489f8cd719ee351c26e917481b30174057802f04820414232846308ba0dbc06c8cf700a633fa06cd03b22a203640298d4709ba355a029c0530c1903666c48d6509da309a029c05307420e3c06c4105815e00bc08281490e7a35840198158829302bc082814910f644d40f58203806615020f5c05d005e0904057810503d621d48a8903b1aae307c27691ad1a8d052689f814883d7199402e8cf7006618e40ac8d130d1618e443b887b202a44d4826803d0462147c6258175009e0c1c09a80f702fa31e20acc6390ea20c2432b86ff0a3e47f48048148820b02bc01782410ea616c41d185a70b3e07b420a8659020a05640f58d671a2e0444689873d1a3907ae0ac8cfb23a6344c32c87510612465a0acd01b00ba21d483f81591a1a19f48f28cfa82b345ac43d913500ba022c016923917cd041602e80af22a204148ac8105015e406c02e802f0cf605648f79255185e07ac36b81110406081409286db17e9081636d8d84840719643a9830903fe36c460284c70d6507ae057805d020a14fc0acd01b0cfa11da082c05d22a202bc81d901b020a21d443d913524aa056433e81eb09c6308a0f5c0af00ba14fc08241598cb2300491f91ad1ae1041602e91512036014c057802f04921b5c082867b243636b2082c6d700ba454481d901b0cb21d4c0ac867d020a01840014159a0361a1c39a8dac820b044480d80530d0e411c27185371869036691c921b053102be01782490e92369a04bc6d31b0100be0008397073a00bc04b80af03d6036412e8cdd02b20cdc6d1830b1ad2080c029810506a20d3462e41058e9e0b6c23691430a6e15e40824203882e05646d1831f0ea616c43a8859f0e9e07b46a7820504060a3414582d50c62365c2688bf90cfa12ac5b68d9b0d722e2a102c07d1b461d441a88c5d10e20d346cf8011040a082437f85810ada05ba1a8c0f70aba063c618434d830e21c444d8d9f05e24b72185c097015e036466e81eb000205646d1917b0fc244d402e843f069a353c8a7803306150d3606c80af03d6025c000825d19ba05646d1917b0fc210fc89a805d069a0a2c5fc802d054d0d366d1860d05e2062444d430b83120232161c17521e10a9e000808b010e11448a781870699036634681ed0c9a037412281eb012e1d4c3a8901b0c6203643a28d7c81b30e5c1ce82a708ae1ccc19b80d90d2226fc18f874519dd03666758d1707420e5c34880d90586370415289a4854f1d146b041eb815e00045e1874517ad03763a98751082e334a057c097005e0004344825d015e03745d38bb521ea2eec0f58063172e1eec2768bca8097012c14590da83d7000487a8bbb0cca1d443a781eb10ea3f3c86591e917a60c6442141eb800243d45dd807d0c7219942ae81eb17a6110c22887bb20662f2a0f5cb7d0851037605780010d12097406e805f0456117433182a701e7117402f853e81bb02bc000868904ba025c01781ed03d633446a3805d01ba45ec7e78875061611946a584dd1aae1b24079430b8cca0a9e8ab80f38f46354a06ecd470ea21d3c6ae80f30aca1a0421486330e46114418c80dc83d70004344825d0c72118c0f5901510ee1a2c0a4865f22de1e8c6728ce109ba1b5466c41eb805e025c153830b08c618e4826851f03d644d443d868b0292183c6748351225631120f5c02f012e0a9c1858463088a07ac2358ce9007a3112235c4630c721d443a7805d01ba08c418c818710863152222c63908c6413428f802f012e0a9c185835100ba0624118435181ee013c3a985b10746169c2cf81ed19aa33ac20b84291ace162410381348617118c31c8397073a1c0433083370d1621dc43a90151f9e45ec66a8ce900fa00f4622855d01ee063c0b742a788c618e401987530ea2195c1a886610d1621dc43a887b202a3f3c89a904d084e45ec28f849d0dfe08140ff830b0d6631146708187054e02345f1805921b6304a1a8c65708c618e43a985b10ea20e8c2d3859f03da0d4420b86311ace1974345887710f6405489a904d03d6147c18586fe86a31ca46bc41eb99d631ac02e8187046103ce3a985b10746169c2cf8d5d1a8e105c6b340af81e607ac22e805f015e0d44674873b19dd0d4680d865d018743cc8cd40af83d603cc80d80010d12097404b802f06a219ec394901b0cba0e3c1ce80af0186183414684451b7a4974632444588ba11143648db0815f117480d865d01ee) (ReplayFast.packedGroup 6 0x110e1da8ff309b5106e171835306210e6e171835307be0cd2153c44312de077c48e424987c64ab20ccc36f113904de28189de826309247f68137034e06a41538579082a357c0d381a9004e00540988c6d0a4225dc4a981d3126104de20a82491fda357c20b8d7b071a069c1ca81a9026e0e6c0cb819917aa101422b81450b0a1f1a1cdc4151abe0e340d3839b0352106c1888c6d0a860da4290895313a207544bb413784923fb420a8d5f034e06a420d813718da150c290895312ee075c2c389f0826f10546af84171af6069c1ca8027002a065c0c7813717aa15fc22b91288493105c20a839d072e0e3c0008d7d098e13bc1248197031e1c5c2c491288493000466384151ac2106c6378543049113be18a8199061d131e20a8d6100020e3c1ce8027002a131c28f852118de43bc09a44c78002331c3a784c70afa15b427785331256279c4f189b305f635046718363137d14ce20b8d7d082a007400a809b0e2d13be000838f073a43ba263c001071e0e7426390ef1369131e0008cc7004e005417882ff026a31ba262c419083637246e585b489832324374891488ef18a430d8419082a132426582910d5911ce7e284da88770fac21d446b8bba4a3a222d05d0bf9110e221892903a6252a221c1d903aa2462217c6c718ad10ae46792bd1229109e4ae893d12ae3f0c4a3440793be18a430d841908361aac35080071b7616d2005c01d002a434c0054351834e1744045434d8d421a8c4c8434b803a005404d433387c6498a185c8cf03ae2322184d10120510c1e46481d5119d0b0e2cc8fb6854f4374217409d84ee027214cd22f20a60d2a145c5f31989092629082ff1369090635089ea84631a8c46a422f89820a44065422b8b9e4bca10ac5e71031083e2f385b48413118c5e642058c0a18047f64203877a101a045c74f0bd23fb202cc521085500ce23286390066109c853805908ca022a0d2c3b90d4616f43ad4169878216ca0aec03b1b6d05160b481448293017c8f241058066062471b40f38d4223e2057c0af08b6115c6a540af977e114c5da409790fe2eec22a8bb4811f036c3f88a10810b2b345088a8f03b228fa02ecd5514222a3c0ef8a2880a742745df845d1ac900be38f802e807b35a4017cd4f08a63602016c7510e9e0852000c3a1072e0e74000802f046608b4117803d08a200b43428611203601740428bc308c2014c6c0408588a2184434283a1072e0e74231845f00a62efa02ec4510c221a141d08397073a2ed46a784651a96014e81690d50ab60212016c03d005a00bc1198001177635a423284631aca014c6a3403d807a00b402e8d65005e08b467d82331ad21d4c3a886d70da235b46b886530d562bb428488f080bb07b401780d90ca600f4116823300ba340c6848cff0d921374686405d805e08cc01e81ed01b2194c342808f00ba169c1cb84732251023e3d7805d9b02016e36b8d84807b00b4017822d046607b401e865701b203cc6b4403d80ba00bc117822d046607b401e808f0d0a036480d86330412025c36a8d4f191600cc252805b1945025e03f809700c202bc36a8d2c815f1b6467b8d171a26312c370912a812f105c07b80290b4e0e5c2ae818f21fa038c7e4408f807a1a7c04b805d005a00bc117822d046634946b48cfb011e457201ec09700ba00b4017822f03da02bc01e865901b234946ba919b011f21ec89a8189011d00f6057809700ba00bc117822d020a194c10482071a62354c6848db122ba21dc43d9015226a052401e84ef011e147c63082c3191d0416057802d005e08b40f680d901e71b6c67d40d98ea61d4420b90aa815f00b401782330ea61d440f68d691b2e105c34286530c61025e0178233045a025c016802f045a1d4c2d883a30b4e167c0f680af0db6198467d8d171a12105c3298d66815f00b4017822d04661d446818d691b2e1b4c20b865315da366a04bc6d90daa340a02ec02d005e08b411980010ea61d440f68bc317562eec20b86850c62194c36b8bc6805b0004016802f04662f0c1168bab00ba025c43a907f0cc61d4c36b8bc70ca61aac082849d176a402c8f24097a22244ec3198105176901862af80ae80a700bc117822d071e0e7423f805280bb00bc1198001005a2f0c21f822f045a0e3c1ce845108aa42745da8bbf00a7014c8a1402d887e00bc117822d046600041c7839d00ba00b4228845b229e450c6c080538a6e14e41888052805b00bc116823300ba340c02f843f0ea61d4406c84150cb242d46cd80f3105e1e94030802d17f248e404b40f381b2406c32e918481b300bc119805d00be10fc6a7803300c21e6c83f805f217e19b40d24061805e08cc11782a71a590176017822d0ea61d44331845d00ba105432c90b501e61d4c8ab80c301b21b446c480611b5903663a98d0900c233fa061c6db0d9e343202ec45d00be00bc117805d1a4244ec019853280bb017c115805d1ab6030c0ba81870302314463f853b0fad030e22e866300be427a057c7510e9e1a0c199872280bb1174331805f018500be000802f015e01745d380d919a2118c019874319d21cdc675811110ee21ec80a9135029200f428f8c45009e0c1c0cc813501ee057463a40d980ba00bc057824119961b6c66c847f098a457a02ec0af005e0904000805d06de080c1028bb501b242740298bbe81b3017400080af01b2)) (q (ReplayFast.packedGroup 6 0x1d6c35483b9127d04de1e091d6819f035c486822b019e141409b40cf86ea10541a690cd1ede0d3c002803f0c8a105c7c18241045600540118279047e08e470f8f2508ae017c7698e3d019e0f0420083e30f8d09e61a690cd082a3dbc1a780050c8a002c7cc84171f060904785806b04f2094479291510fb640dc914834b1c7909e620a834d219a3dbc20b8f83045609e21a7c34d219a105c7c184151ede0904115824b04f3387c22b88f0848318a430d86b3069a08ac20b84151f063dbc7c8845511e108ae314861b082e005420a802304561abc1a784910482001412180cb085609e436486cd1e4509e60058e3f1e4e09e4213442b80163e647c886d11e49109e00584151ee2005401189910956032c71f434ba26613d2120c415082e0d3c314861b0d5e08ac1a6834b1f063dbc7c887490e763d4c1208f9a869718a430d86af0695101e47c891511aa23642ee83518d4a1e821a7c7450c52186c357822b06970d347cf42bf81ae2434807830a8457035c36a890c8173169c2cf822b0e8a1cfc05c422b857e167c20c841504560c1c2688c81071e167c20b801d082a3edc8d9809711e108ae1a5822b000218a430d8417082a12343568bc71ada32e46a98d971b7619143a481051a610d2e11582bf0a12106420a82bf0b3e1a7c2688c81071e00741a591b31f6d0d2e20a8417012e1a8c4c642ef802a008c06542bf8c52186c3598001082e10541a68d6d1972354c6dd87450e921cec6cb8d311b62090617d879e8457002c84040d78016105c20c80d70c02181c27840d78016105c20c80d70c06477210ac45908ca381a057c0af1aca2eec2308d4681af161c10a85790b06186c31685ff069602e439f87430dfe035c1de910481af105c20a80971fda035c6d2421580160852102c3d1110904c62e18513021a31da05cc1310989027e1f181a9004e18b438e826505de0e9204ec3bf19d9022e3f692bc801702e4005874f004e007404f85e9011606a41f884b5040a0d3a045c4fd011608ac1a88587048202744a8424189fa08ac120809d12e5090627e822b03a624bc04ec5010139022e314861b0d3e1aac2e784770072022a05cc00b057e02e431a8351048102e600583f10bee02e4013801d096a0d3c31a40b9880e02e4005876d084e181431a44278e9e3fb4003834d0832105426486070c69101e05c83078c52186c35642bf860e0afc05c800b0c52186c3568c810e9e106420a8145121a17a420384271fda13441a68006884f180c3374407804e007488f834f8b0e0632183c77b00150afe00582a786a218d2120c587060d02e6005809f01721df42f983e50ee60efc89040b98e9e18a430d80b9040a022c2e786030d5603cc7cf421983c623aa04fc90d028a002a017c6ad0991002e35b86290c461b1c203800b0de6245446785e5005e243421588b7108219342c485810cba418c47f402f8de6233c20b8027003a005420c84150bce173c11585870b0615c4279869f118623c404d890702d60aec0a080391fda02bc641400b8c4618a436384070de61adc20b8419005e179c27982bf0576002c00e80150b0e160c04d88f111f2140431c400b8016034c013801d002a1d1404e84510b0e15c43a5873302d6026c12a92d300023fb42e8842708120a9a04ec5830f8d00be20386230c521b1c017890d0de63674329402f921a18a430d86ab080e141404e84e10f02101c31486230d8e1054397873b0e9200bc7b684150c52186c3558f6f05b21b5c78e402f87e6101c314861b0d56188c3638417005e3e047c182d90dae3c82017c415082e101c04f802f08aa3e547a88f930dc218a430d86ab080e3e4431186c70de60a7420b8027003a106410c8f09057e087465890e9048205cc2a38ec6843319b4013801d00d6086418f87df0fc2412c42d882d069e1c2422381750a8a05ac76344e1882e10547ba8f8708aa3e5a04ec4070c4618a4363829d082e105439987451eea3e1c7d18f9f08ae19b4711823f04a2092c7868f29000a01ac04e8218880f188c31486c709c21cd4286850b039e180c30386290c36105c20a80230d56101c3c18fed072e0e3c000879b012e1d2c2c3840517da208c183c307054e252a3cdc01d002a161c04d47838c52186c355800701723eec1a64735921a188c31486c7039e1cd418586e90ca5025e04b914e8e6b188c31486c7039e183c486471d80020e841c782d7052d1bce20b84190bea03b427946e98782400a36cc5dd088a4af2307c60f11d51a560e7830a8d0f0f042004635921a0516013801d028a1a1c2fb83f10d2a1dec31a46958d2a23aa36ac50311f11b4e1d787b28d2b05140f288c28d1b0d8c9694687828a194a340c3750ef61ba2329c8cf0c9b076c46144c187ca19320a2c5890e9e17e42f986530cde143c2c2875f0bf20c1c0a2877b0982233a337c5f3082e007420c8023212613c2329c5891dda198c27186530cba17cc1f88c5b0c7223c2331c0d10e5e1f7232ec50511e119662818a928c73105c20a86391c3a115432bc45d1c11194e3a28733065d19363bd92ca8983075c4758377098118e620b84151ec608247c04635831a12d2319c18d220d183e0ee88ce8c1b0fc496d4585834e175c7f6457f84ea06ca2b2c73f0e86380220dc3bd083515061f892ec8a7f1ecc35088a7107e12c221ec2e307d610f2263c3af24f9) (q (ReplayFast.packedGroup 6 0x350410c8bd71b9a198416082211afa117408b911102ea06040c38875193231bc83f80f7103a4492160c1930002086412d422183261d346d38087043200040f780d9038e193c12f82b90611064e0c9800b1a820004663821917ae00c43a9839d0b5a1cfc6e5922f0f9a3f3c8bd8cef03de3fa2043c087044235f43088685072e0e7486a8b4e8443002c04381ef043235040008cc70ea60e843a8838f073a08846d386790c6219243258647205e08e46e587171b76347414b82fb04ee2d42112c34f03f908860008cc704322f5c6a08189022d021e18c8d410002331c10c8bd700620e5c1ce8cef066e0cd4214822480af35040008cc704322f5c0188397073a015c18c8087044233bc19a807d044b35f440287db206e48bc6e58727069e32446d342218442015a043c397073a0cdc03d833880af350410c8bd70ea61d442d385ad00ae01fc03d8d7d193206040438dcd0ace0c842a38b85044a1c5c22e848b0c96369a043c07f1afa2f5c0008cc70ea61d44341848b0d1e045c6d3405780ae373404382ad805a35f2043ccef0ce2015c6e68d410002331c10c8bd700621d443a787291b9648bc3e68fcf0ed6481464c80750abe30e439182ad0cf6371202bccef00ae35040008cc704322f5c018831f21961f6c81b922f1b96021c03e8d7d058245a2043cd410002331c10c8bd7006233bc02b90cb0fc244d464c8181010d0b068b08716843335041d085a7072e0e742d682191a3a0d34036807100e601bc61c82c119de35f464c833505460c741858dcd0ace151c5b7434d9a820e5c1ce834d08060dcc399823f066d100e0008cc705f61cfc6e54373869a00046a0838f073a1cfc187800b0e6637343a9839d0b5a08fc7f489b119dd0d3e0008cc705f61ca46e5434d9b4e0d3c6f88d7d1a82086468e834d06e50d3e6d38001198e350410c838f072e100c1ce8dcd0e9a45246b0834f080e0ce420a879f1afa105e34290d4882b06440008cc705e20be463780430a7643c2203d1491ac200046638d1d07421d441c7841518de010c0cb853b080e0bc437f81350c9e03dc6dd8297193209dc1908b5906922b12203c001198e34741d08397080d10560008cc71a3a0e841cb82f9080f1e7c6be81c7205a0dce36d8d92869f000410c8256869b0d3481b887722761b5c6b084831b750d360008cc720d246cc637434b8b4e0e5c894430b80021ccc5b343099b8a0a9e3648dba84330a9c1288da7046e33bc10c8d410002331c1cb839d236631bc83487cd1f9e470464c8191245600440238d6108aa35f46f8855d066e05ba153c2511b4e08dc67782191a820004663838f073a0064006809300e601bc6be8c9908aa21846b087db22c240dc187906918de090629c81348433086412082511b4d09066a08001198e18ec332868b10ee21d481b8fcf20d247046378c990457010c037818b0135086611b8cee83271ccc6e641459ac236ec0008cc7074216c41c7859f18120a6c268827b16bd03be00585d10bce038c0778397071e12d435f80f11f6d03be005850b092e17440d385e70b6a03bc060898b01e703ec7f783871f6d03be2e881a7099e132c0c98ef2818b0e641c5830c813f185c32884ca8047394c6e981771bc500760089122802b005457c81e1157900560eb81db1565002e00e890d0016027c46f400b8046183c00a80ef054e15dc48380c5048223fc2dc89151fba002c2cc85fd1faa21945d988e4813f027c07780c511fe008c3078015054e15dc4838513048216e448a84db18ee227c0818fc1251e14d438088e507d20d947ea81570b320ce41c48fb6801713f407780150016105c8728fdc81df008c00e890d0432232206bc849107903162c08014813f008c475401d8b0e0056062890d01ae17440d38023003a005447588c303b2233c2f58fed0b06026c478809f0c0e14ca06bc02311d6230c0ef88c8818b008c84640b98e02190a057c505057d027e20b8415015d008e06b890d0046051448a4023818a02e4314861b0d56027c46c80f301ae243418483e300460efc2ee86b907b6220416490d8813f008c1df809e81730314184802301ae24340058fb90b7a02e40a2822b0c162454077824111b20afe2228790818b035c486830b0696008c2eb80c5057d0d2e467802301ae243400586290c46186c20b84190c5a1b5447c85bb0c9a08ac07782df11b213ec2f989150d721b62184c0d7121a002c20b84fd112e1b52183c3bf05b633b204fc09f0f7d00be1ef802e85df0d4c82b42798bba1e42115c023077e400c0118623003a0c22077c3e105ae22b2067c3bf2005008e01180cf01ae243405cd077118500be1a99232804f0b643434023804600bc06b80cf04f202e42c285090bda162a011c02305b2035c017890d028a13f42034023878208ac13c83c1019e009c00e801500460bbc897813506d641e420083e301dd09e606785d5034e02e47f680d7121a17d432940cf81ae24340a280ce8457002c20b80231752208a067c02f01ae033c2c4850e819f08ac067802f09fa02e406b890d0b0a17642de85fd10ca3f0446c8791122908c61ed88b8845700bc1838c8109fa035c4868415028a1624287927b0b6e15dc12085fd10ce08c411542418bba176c4fb422b9f8a08aa067c37307c20b6434380d70d2a2432017c0cf0c52186c20c8415005e002c20b90e48457) (ReplayFast.packedGroup 6 0xe7411b80970e760c3a04bc05b012e00cc02a803101b2016c0c7873b00ae045c00085b10b4e167c2d681c7194a32a487381051745071e0e38219011a07a48368bae83d3045c17d8105179d071e56e81c71a4a1e7c69041c783122eec3cf8bb4831f0e5c1ce80510a72469430a809720aa006407b90290e5e0ce204bc5a7072e063c894405b81b200cc02a803100ae1a24000838f0b4e0e5c2cf874f073a16b402d823700a6025c39d8607061e1e0439783f303d201440e38539031e469421b83390c2a12fc81481bd065507a600081e908ba34946568c55031248520f4c00117462ebc5cd809f830a485202fc0010b62169c2cf85ad19521154873405b80be036401980550062015c34487530e9e07a43038579013e00f45ee90910ca2016a0f4c38f00aa0e5c20080330e9e1e0202fc05500be00c206cc03300aa00c402b85b10b4e036415c81e8849f144c120c5c318ed071e29c90550b1603dc2b340d98066015406c81c700660154018805720f9071e1c783970e9e2dc206cc03100aa08740198057218e015401985b1071e169c1cb874f16e213ca03fc047086d015e344873b073a18442ad83970d0a435419c81c700fe07bc06c824f0ca21a2400083a1072e1d3c86285710482097c816809b0082015a127c0010e9e196c86285710482222412f424185b21e020e6c00b07460e5c05080f10399017e344805e846b40f483442259b1a34a4643877118b108666ba82fb1a49066e1908c7481870c7c470408d9a420bec6ad403180621d140194081800233cc65082fb1a2501ae000806b194a330417e8c4080d7426c17d82ff189900c602a803100d60204000839d071e0c346818d2d072e10041fa8a6a8103017c0008257032e010c038809a80d7000465a8d2d00be095c03882f918ba065c0008cb505f246bc62e405f8002097a018c00100aa00cc035825b0b4e0e5c01891291a5a2f0c0188c8b0302000465a838f073a030c03f86850e760c3c6cf90c505f6280a018c417000232d45e180311a5a35a402f80c3010205d4046879d206e48bc39d8d9e810334b40618bc303360202061c001196a2f0c018874f0186181c39d87811b3e06241f982fb242648ba0cdc001071e0e7410c819b248a0c3c110c0510481066e0008cb51a5a0e3c1ce830d033508660008cb51a5a0e3c17280f7033718fc62e40819786025c0c48a0880d70154040819b046e000465a8d2d19ba41ec0088043008e31746a782ab0f9a3f3c10c8ba10abe368c865806b00c635a48bc8c2a843333741cb839d06320cdc40284291ad106fe39783368337000465a80551a5a00cc1c7839d1916066c178830f061a49146a782370c8a00fc66e806703fa1f347e790cb0e4a368a0cdc081000232d402a8d2d03360bec17c8d9f18ba010c04d8043003214ec09a419b8102015411b8c8b1a5a0e5c1ce833519ba064e18e817f15b102060c880550066064c2d38397096a44a40408d4f191636040008cb51a5a0e3c2cf839d032e45241868c5d1f6e367c01d82f9033635a40008cb5046e3374889922e8337322c0418d2d072e1d3c1ce843f1be211a46d18339106220cc1908fc11f8a2cbc5bc8b11257a1b2c35440819916000465a8d2d071e0e5c1ce841d007a37c40cb8da306720c340408c5c8327064c0008cb51a5a0e3c2d38397073a1cec0c88df109de367c64584b51b460ce426f82fb064230ac0e18b2e8327000465a8d2d071e0e5c1ce8d690e7606442778d9f0e5e15dc64582fb1b460ce42a3832116e905c604d8043037d005600a8171161905662d38397058905160a2846508be2ed20a2c159177d045e000863b0c6e330201ec71f0079030e0298d811786116c6b4409f9a0633fc22c8cfa810f337466a845919b1016e16480c300b5015e00083a10b620e3c2cf84cb230d01563a4803380aa015c39b80331afa021c5eb845d0002413c66340879b9a015c04381170476027a08bc24d00ad027e0198d7d19de01bc02b819b0002331c68e8117013e35843ba8c09243238ba04fc06f03360004663863b2292372c088882510ee03dc81b809f18dd045e0198d7d08aa11646b08d9309061b5c6dd40879b9a00cc6be80570002331c1d0838f0b4e0e5c1ce85ad1932159c2a3808719de0cfc434832508aa11646b08d93049a120c68e82971b7609dc5ad40878476015a019c05700661d2c6d3403380ae021c0198d9308ca08945eb4033806613746e281170ea61b248e18dba822f12f415340878b4e0e5c0439128813f000466380c90e86372a043c033010e373402b8001198e435430a87430e82372c6378111207a0322019c5a7072e088401984df058900ce01980558326369a019cd9300661b6c68e40339b26088404f8c09022e2f5c6b08057049e369c02a849d006630e436784ed1b8901560438dcd00ae08d4677824f1b4e08846b08055094a36ec148863d21aa3f9464c40558002331c02a82710d46185c6dd409f9b2635840008cc70ea616c42cf80ad094e0514265805504e2027c359411780ae045c6d382191b26089636d824d1a39086610c80568443358402b81931b4e118c22f8bd71b26086626e8dc5049a1b4468e41938e96015a08bc25300ad021e39b80579a8208645eb80870326369c02b82ad0002331c31d803108ba444443b90370449015e0008cc70326369c31d808700ae)))) (q (q (ReplayFast.packedGroup 6 0xf841f283e30c56189430e876f0d5a10ac4af897f08a2258a215c8d10c561874356862501861dbc21383e107ca10ac4dd899b08a31a8c796442b8772177c0d180c307c20f7c1f283c90dea111c21589a913820b841184447877227244d782e1034a0984845442b8c561874356862501861dbc1f083df08561a8c796899c8857177c0d180c307c210640d2889f1f8214d42b689aa884f009406183e107be0f941f1899713f225ec4e389ad1372068c2f2841985c20ed411840c386ea030c1c7840084eb0d9c25440c391a21a8c01c8ff5077a0f041d383750026008420480c7118a1aa445487970b96234446d862b0c3a07bc0f981ed09521ab439c827508320bec3968edb1a5e030c00142759dce3c5413a8e3888333cbc77d82f90afd101e73a8e9505f63992201c34305c232ca14bc5cf052d00962c388bf0026161c00d85830136161c2bc8013004a04d42b884070e961ccc20184179ca6008c0bf8415830a3742203c37f06ea3f62201c1ef003600940f9816b188605ba1bfc3a30806174400980250b0e15e409a8fb7078e15c41bf8987132604c44ca437f8d46236c47d808912050a0645388ab0fd21e64140837f07ed100e20183a287431de41d0440391ce077c46243a38b0e22fa1d0c01b004a17ac3194373827632ca1abc62b0c3a3ee41e386ab20e10d3e0f78013003607b468584a8869b1de4306434b8e0a095219fc1ef03e60fa40b3871b067d0cf619e834b1d06118473c434b88ae116c73d433d9bae37542298dd886571a8c4c3425585c2348a04ac09504020952185c06b1dd90c2635186a114990bf617e8de91d62061c72c42fd85fa37640c08e7085fb05ec0bc8dfe816b17b422480b485cb0b8c94842c585c60d5c18842c18b86202215cc3ed1de90ab61f6822085570b2c84442a787c20b647de402787c2009a14cc4fd20390a5e2f3850b0c1108d61e085d11c8608d47db42858bea09de7e48bc100bd009e1ba802684af007c00c818e84a72e84008922a846b447c0e6871084530bdc3ae42258bd21df41f28772844317ac77a800b0969086636086bb0061085e190831d1e0907a6754831f1d3d073605080490015071e7e48387037906fe03691b280b7187c1ac82e30c42185402d419b8e2a1202077c50b034e125c2f385cf0b0615c42c3802d01de16d477a86b5218203fc1f48c3081e3144c2ed854a8017002c0784169801605a20cbc00b21fd064e0059072831f002c7fd415d8016221a0acc00b1d390556005886a8297002c60c4149801622ea0a2c00b18c5045e00581548223002c19e410580162f62073c00b18cd036600586bc813f002c41440978016052a049c00b126902360058ac0810f002c5834081801625f2038c00b131501ae00580e680d3002c36140618016218a02fc00b0b65016e005822880b3002c38c405580164be2029c00b204100f600590e0806f002c8674033801642d2018c00b0c6100a60058028805b00cc02a8031006e016c39d8053022e00b4303868900020e5c3a7839d04b61cbc2878781066e12741f98061007a01a46528d39189a348401d80c9201a016201ec6890002096c01686070e5e1d3c3c083f300c20e741cb8337071e0c3c11591b3007a01cc534805f04321154046406980020e741c7830f0b3e16b42a1806b00d231046228c6918a200fc18f829880d300040c29215193a32a4660831f16e501860008d3b19862da403991b3013e31aa029c03300aa00c401b805b005a181c1c785a7072e167c029804724561cbc25a91fb037a023c0cb809300c200f458c405380020154018803717d100f610b819b199900b634480010b62169c1cb839d007a00b421490d5066e19f427b917904b500b639d803d072e0e7419a802d00a633346758cd918ea11941908ba700e60182029c03d072e0e7419a802d0d12014c0a2807300c2085c0348d3a80c300041ce838f061e0e5c19a8a69236601aa029c001073a0e3c1878397066a00b40298061042e29a403580510a7204d400c91b304b50186000839d071e0c3c69d8c9700c2064a029c00100a6096a030c0011a76330c17d8dc680a701cc2c090c50c2a423a01ec68900020e5c1ce808700a600f402391490e5e0cdc915806102ea065c11284591a4a35e462a8d75195a085c0ae40618e5e014c344803d008e026c000839d071e014c344803d22920c3c00c8221044a01ac22c8d251af20c7c534405b806e00c43448055006600041c785a7072e167c1ce82c52252096c12b8105032208ac16481bd00ae0b6416d81bf00020e741c7830d0b4e0e5c16280d30e9e016c5788ad515ba2aec5708ac907760f6c17081a10d720a1202dc001073a0e3c186875300b62c5458b8b0900d60d143518c7d1a61016e2d38397058a034c3a781a114ba2a6c5258a6d14f60eec35c83db1c9d015e7ed8a86806f00c434480550002018412f806100b6036401980550062169c1cb91290ea61d3c5ee807100ae07bc0008159020a025c5f38ca119f600dc31d911110ee40dc0fe873b0101025e0ac86d1012d04160209044812f00046b88cbd1a6618ec8888877206e48248348c0118ca01040e64061846e015404b805b006600c402b873b0696018400081051a4a32b46ba8d7918aa08d40884105822e0004888887710ea40dc83f814917462ebc8348b9a812f00cc02a8001071e) (ReplayFast.packedGroup 6 0x1ecc453883f084e12b2217c413082217844058534884f140447744078ba20f1c3c381cd1f6d0ffe1718b5487fb0e3c428854a87f72144423852487f317ac2e886088583178c0d1841308220b044288413081e05042a542c7877a42ea15ac21d06c60f9c21282b5058d016617183591892016491943a3850e032a1d0c2e306aa276c5b28028871f1044209880886ff142c777435780f23b621a7c5eb067f051425a4331875643e2195c5f5092e175c03880f3072e0e3c25a800b1f6d03ce0d380f30b690c2e0388bfa85bf1f741f58c7300390b4e1e381bc8577073c3e342858bce142c35841fd85fe1bdc0fe401380260a120e6c013039908660098218855b004c15642218026088213bc0130615016e009805a846b004c13b40ef802603ba10bc0130469002e009800a82d3004c0b441978026065a06ec01301b9064e009819282bb004c0ae4159802605620a4c013029105160098144822f004c08b411180260442082c0130209039e00980e681b3004c06c409f8026027a04bc013012d024e0098092811b004c046408180260202038c01300e101ae009806a80c3004c030405f8026017a02cc01300b10156009805480a7004c029403d802600f2018c013006100a6009802883ab2a2451181d51471030e2cc84b4807f1c4c3ee40138186004c01f40c3807e030c473403b87b63f32009c01306ae00ea061c01306ae030a01fc03f11ce0dd401f88e70026030c1df840908020f8c3bf89091196075c46241f384c2300a0f8cfc1257d07be3539117253907b61dc929d0d4e485a0a5c5bd24b2136a012c2e10f1500862ab85b48037229445587f30f324a52009c0130036239c1fc83fd05bd006e00983410592006c1e583cd07a20f3c47088d71222232c77691670bee0aec198905a80370ebc1f983f7102a3f1421383af0f6623d47dc88d10d4606946b789090b8623ec3a3802480270b240f7801311ce07cc0f6842700360c34187812d0206047c37788fb06fe22fc2e182d3074207645908911114a0f4442484c70a4e0d1c19f401b8036238447382d3004a085c223401b91b6109c47383cb0686110c47d81bb004a0dfa009c1ef11ce0b24315861d002607c400d81ed00420e1c1c7832b0d5a234416e86a3084e052c46d834f11c20f2c1a18ee70dc6110c37782ff11f600942038121088d0d3e47381f305a600946a28446865707bc1e3842683df07bc1ff83fb05bf18ac312861d05b20b6c46b86ad11a21a8c003834f1fea10bc48841ef8c56189430e81ef0c5e0e8c1de840506560f7c1f283e307c2238448888cb05be235c35c81a31e2639447af831b07720b6c46843a38c5618740f688db076a0b6416d88d70d5a234413086a3004a24240d28f5d1b723bfc44f82f31f82201c13c83d907a624444658c1111c10b4e47388cb05a607641d1433f91c2240c19f88ca85870b0c25a42538322094a21cc615087112ae21c91a5097612dc254c52b0b6905be008800d02dd039e1ac80e684930ef4124420988be0822253c34519c512361df8c9e84af004412b42ef87be0bba21ec35908790bde2f28ba483371de40cd427b87620bda139c27b04e5024e05f809286fb2f0444642af86fa0aba245c3b1196d120e3d88b9481cf0f9c0734193878a064a146c28d099901861ac806089031d1c7fe447786e21bf2043c1f3010d11461f2877b25b5109e01f88e686ff111c473403f918a078c01f8908869f07c40f9874f07ca0e92195c62b0c4a0f9486b430186860b84180431f8a56155a169c8cb12120774473421783de07cc69f41e9862a1d0c186418b8e6e1ca4189406786aa1eb201fc587118a077c45f403b81861874009801b03da0d3c0ba837909523ebc348821700760bc409391a5007e46cc189403f83de07b439c87271e0e3b8c78d8f3b1e3e0c7c322803f246100ee061834f06f212a410b81ef03e60dfc399803b0e723c1c78d89091e76077418f82d3119500ee061834f06f2085c7d781ef0076062c19d81e911c100ee061837f069e0de425482171f5e00ec3c084270656236c1a18066865718ac30e86ad03da3c5c7338edd1e2a0bfc195403b8186085c0ba819100750b4e16988e0869f11441b7834e88a3030c1bf8447917e0794484442b85c2341a213c1ef03e60fac69744198b7a2c82192c13b0a950c7613086b9064509d639b832e80cf2624315861d03da1ab43518f2f1dc20bec78a403b9e3607bc0f68eab1e0e3b8c7358067063a0be401d90671b6e3cec3938f38842f239c16888d0818707cc0f680c3070e10641b5830f1dca09d20f4c427042e07a47524217864a085c78044279e32085c7544419885610640d1842701860f841ef83e50792009422385e508a20b344c38997076a1e442de90ac88a3030c1f088d6885710640d1842701860f841ef83e5079218ac312802506ea1b1c25486890d22111c2288983135a268c2de842a888f27e44dd84471331114625486b91e6e1ce479a442b8a0a1a8c36f4427884e030c1f2842b0832114493481db126d114620c842b084e030c228926907c2076c4904451884e10642ef8791083210ac213845124d2076c491445181860f7c47088b10346030c1e482e11ab249a40ed891e8833109c06183e107be0f941f1896512fe25a42ee896312fe257c31586250c3a1ab436384190d721a8c6d4442b8186)) (q (ReplayFast.packedGroup 6 0x176c1c7877b22ce0cbc09d8380871f00bc0d0819d0b7e078c47481d7119a0784460860b120a244c2178bf711c50e06380838086bb125c21642e78a2e0b9a097c7dd0a2a17dc1ae812e870300bc2e581a10826103c20885508657112424b8509175907361f185f1039a0cca192c0bd018200a214cd0950a51029637a852880f317c428a85d5034e072c7e481c700aa0e5c052407781c60caa017c077118e00bc0ce890500f215dc4604079920a0a640ed85dd119a17c41f1833301ae12d447e816100f22374192812900e10c962f883e31782035c47e807911ba027c47b85bd06490d762768566839b073425a4339977a01c20e4c3f10e422d4a054c0a900a500be4638077005e244c0e4833913e611444ea43398672274c260877b1266076c07e89788673114447441c9805e242c0ee8905119a15040f288c083634a741658d9482d314640b08119227101de463807702d206c40e4819d0bb623dc192c503081a10442fe858d10ce234c41d83c7152e12ba0e4c121023e06c447e84cb11b906c601785bd06b905a603b858111fa480c03c88dc82570f8c046408387da01ac0e440798b86132a03bc8c1064a050403b893b028625141f489a680ef067419280830282050c03b81e5027625b44de83e923d901de1e08141027601dc7db85d5036225d203bc13b028201dc1e0812b009225d40de83e3018501de09d8141028601dc8a588cc80ef04ec03b81691afe25d203bc13b003201e403b806d067204d41cd89c2867305f4206840f0a72381a192c083033a0ce41fe81e5119a23a419288fc86730ff419c893b0b7a109c4ad85f7081e104c2ed854b10ae1ff43bd8c11198a2514380838f070209541248942884f13d429943fd8bb6068c2de83fc80a7014c449435d8b8e27b2192c3c107c6004a06bc3c107c608d2041c02f1216020c28f8545005e103420780d7064a350c2c5847b06ba2ec2192c51f0a8a00bc2c5808301ae103c192835d8b721034209840f02fa060c1fd80f0864b11b42438bb6858301cc852908e81af16e42f0840d082616141fe884501ad06c61f180c32299020e16088cd0106244c0d88324867307944a44325805e242c14cc1e511d106c646380fd849203f2041c083033b00bc48540838106244a06bc1770a49020e0f2877b11d100be223857109f600bc04180d713ea255411283e50361035e041802f09f60a64223853b033a256c2e88e97229a02b4081855f081a104c20880d6833b13ec223822507ca06740d8c737254906762238299044a1c0404184fb0a76160c2068413081e10444a685c3052e253c35084ad097a20e441e86f5109e20d442489430a9e119c292927302f2245a041c0830ae2111c01789f50a76171427d8299081a104c208829713d21a84256883d1de221244db810f0a49020e01780830bc606740d88325028224e2192c447005e020c0ce85e30362051c4e583df027614ec2e281a109f60d746fa83890b5a0ce20d8c53b0b8a06841fe419d8bc614ec2e281a1088e16b411240838a76171401784fb0532111c2068413081e1044041819d13020894380829712e21a8425684bd10721bd442789670a9e49cc0a1891a833b00bc48984470e2214ec207911f027617ac2e28583081a104c205822509de1c042a78851108e149427184fb053214ec28f8583081a103c3048f630b9e06c49008e3a8107020c471802f088e30444894083805e111c4c0896b0bd23322017c4470a76103420984270bc20c940d085c50b0a21140178533071e1494291813b0e0a040c08786ef223e25ac20d8966805f160c0e087c7064a109c2f0853b0b8a06840e98585108a20c40d78299088e1034209840f08ce14cc1c78525010604ec0a38701020600bc1bb819c864b13ec14b857f084e178427d84470a760c944a785d1042e15244b882c112590c962bf84270bc2111c29d840d082613dc0d185a7107220f44278849064a17448a681030a490c962238413081e24ec192911e8b4f0a64206841124e113de21385e1053213da2bfc4fb0a76170414b88f6884f15c44824299888e1dfc21385b70531109e223877f09fa15c42c185a713c2109c4f2857f0ae2160c4f085e10ba225342c385b0884f160c2d384fd088e46ec2e7842713b9169e27e85a720391526223853b081a104c207914d0782040c6fa85488aff18242f585d9088e14ec2068413081e161c2d8857f229a0f0408191ff0a931494422884f0b0a15240d1870512d515fe49d8917034615fa2d8c4470a7606842d8838f07fa0f7c1af91ff0e0204ec66745b1881a104c20881a10b2e0e3c42487050a4a042c493402f888e14ec48b8927021e00bc49245ad8e020e3a2d3c5cf0a0223da2c2c41308221784406457f82820ff22afc29713dd0e3e209840f071d156e2ff85d1229a069c3a7840b09ae14b22a1c5d1203914ee2bc88fc8a6717841fe40d78b8212bc06b852489ef103420984110b8e13da27dc77f088f111c47444f78d42216227ac1a1118d0ff6209840f07f913ce69385b489df3bb42768fb4888f161c22388f71182076446680ef03be231a270cd7309a30fc404644cd878e1e1c05d8fb7017e0ab2265c40d0826136c37a9096871f0e3c87b44c9886e10d400690a4898b0d6494144bd881a104c20885c1095a035c29144bb8226045a223c583081a104435085c7075e) (q (ReplayFast.packedGroup 6 0x3ee402f81e5141616ec08092f1140a0f1c2f88fc9039601e41c9816102ca28341508029017e2ef40db8a030dea040c170834323ed040619c8a030ada28347dc8a0b0b764bc4502834301d34bc450282e1078e17c437a91f702063edc0db859b017602fc038805502020e4425a405f940e017c9788a790be23f240e5807907262a2c1508055177a10ac535405fa5e229e450383c701d20ce402f8a6b151610ae1a2842a80f316bc03c403782d22ef4082807102ca015401b82a0867305a419c451984f2140c222451799ce15dc6aa44fb8032003409a44f782f239da161c6b71001099e607929a841700642274119817e00a2088c6e701fe1472062c35503fe0b8c3e880c516ca082c13381190051020e1f68265078e09bc161808300d604442d28fc88587054408982c283ef08640fb44f58c3232ba277c6b904c20c8c44f44e18106168c089913684df0f1c13744cda22a2252265c6b90075131e192901088cf0b6c34342699ffe136a08bc0bb0b36045c0888100805f119c01740bd8bea35cc2eb8077218202f40e34059878606a4171815707d24bbc134815900b112f61bb83e311da1dec44c80971b560232144c28305120e92257c599103d031e063842e88f71744266402f805e184a233c02f0f1911261e3834e82d741440b544478a56410a217c1fb250240c2208c5c30dea1d72207d0011841103616d823086b748043ec8ef286630f141a7427b9f8a35bc13d908686070f1c009427b8b1e09ea150c49b17b507de39287dc83df2f1404f41bf87ca1dec956409d837e07dc1818a8d03de2aac04e8aad0b0e459c7768a0f080e077c513409d83de2aac04e8587141d02761818a8d07a207bc55583af03ee06fc04e82c903be289c1e38fb9069e2a7c54087b3068e3fca0f7c303151a07dc0df81ef155a0a84207430383ee0b6c04e42638bba4a7a0fbc1bf013a368452881bf03ee2aac10b877f0af2289c1248aa514e63df420641f794a20ee40df809d04c6289c0d081e1141e069444f8fc103ee2ab4476877b180e2a0466d8a7305c2298c1308c0a84c729440df81a5113e3f040fb8aad01fb1dec07e41f7882206fe0df8a3d04c607dc55681bf147a13041ad8a2683ef06fc51e81f704c72a340ee833083ef10bc0df8a3d013a1a4c552844915564b1c53984db113e3f040fb8a5105ae111a0fbc02f147a06fc2178693154a112455592c714e6136c44f8fc1257a168433388a50fe622ac37a83b51f52040c0d7817507e6079c3e483c107ba068c48092cf15020b84381880f0606098c0fb8820889310bc51e83dd0bca0274164844905ae3ee45318a9f0d724a7a224ca51037e10bc1e081a5113e3f0413c900314c5111e95f8a62885f28f451381bf06b7075c198c587155506fe51e8a0f03b2074c0ed8a8d144e2aac15681bf15590ab67d485d1034e1d3c2f4840b044a46ec26b855b256616d20dfca3d141e076454681d3144e0f040ed8aab03461dfc8ff8a8102da04fc0df834106d60d6c53941bf8efe0f048ff8a811f5202749528eb307c206245318def0b060b6c11b81bf14a23a8c72383b9063509f67f38fdf0661027613e8587013909f613e8a8d013a283c0ec81df147a289c0d485eb0ba20ab43a783f122ce3bb45e0840714a210bc540837d02de1ec41e583470b5608840c982d11de629cc371844321b61bbc2e98aa4885f02740cd82ac869f17447218fb700920bfa156c27d151a2ab404e8a0f03be289c2e881d9147a0ab45398349069e29441e387871f6e012417f8a8106b70b84683857915490d3e13e8a8d06920f440ef8a2703b228f404e8331102a3f1494e80ef153d0ab613e8a8d013a283c0ef8a270ba2076451e83af078a1ea4721812905fe2a041a3834f1f7202ec54f82ad14c60b3c6ca87b2869f03bc1e28e430ba21ea409482ff103e120c89342ff87d20d3c0508ef484fb438c04ecaab013a09f454681ef83ba28f40f28a0f0bee3f5454081cf14c6078c51383af05fe294413082cb03de29cc6cc8343154a422496c84e1102a02b454f87e70d4e4b5217fc5f71faa2a040e78a6322ce3bb48118aa505fe29cc1678d9885ff2ef495c80a1022109f604e83e504fa289c1e08ac284fb027455581e1141e1dec934409d9556027453182ff151a077413e42ff813a298c55583e105fe1a1c1bb8a0f03b609f217fca2703ae09f60e78a3c813b2aac55683db013a2a340ee81e303ca28f45138a0f0b7a0ebc1508a5104c20b2c0f78a7317ee2a046cc82e106862a9484484c725b2048440a80ad0fce311c17f827c83df4ae490180ad03de2a7a150c3af03ca283c0f18a2703ba28f41ed85dd20462a940618a7309b61bd444f88ab1f821d9c5fb8a811b320b841a182a1101e0de469e873b1a69030e5de8fdd2572047c2cd80bb0222030c1c88101022d02765568aab0bba02745138279116222dc7e288410b7a06945288fb925462a7a118c3df06b61a1a04ec5dd034207840eb8a0f147a0f8c7fc8a73076608c404e8a5084631ae413082cd046200ec17080d325de2a0204bc5f3012d10b6008851c812f1dcc3858096884f0dc44cf44138efe0a5a208c279081d02f605e8110881f073c531440d852e2a7a1fec2d724410e3e3bf91fe87030ebc167906085cf0b9c018419d8caa10d2017c02f033a07840f181d711d22304466860b120a) (ReplayFast.packedGroup 6 0x3ffc0d240f581ae16942d680f5039e0f8c2ee8a5f0f2222c47e281a5149a17d41818bfb096a2a74071803d02622ef453745a581ae0a822c6c3c11a9112ee1de91fe87fb050c0a08b3485db050c3828fea841b404c7f540c58e9e031206bc1e501ad071e1e384ba81af08340e380d70b6602742ed83fc81af035c07e80f50bb607842e941c78b66076c10682ed1686176c28181c685db035c0df85b3013a176c0ed82ed0aff140c3fb42ed8b7615fc591429b82860504519420d81ae16ec2d981db053616346aa8747177a027451a8a8b0bb60fc42fb8eed22ce2f0409d85030d4217f44328867109e3f1432187550e021bbc03880e30fba0bb4106815c8b1b0a6c0ed80d70b6635541e3809d14d628d41f885f7046a04c4545429b81ae16cc0df829b03c216ec04e8a1b0bb615fa14dc09d0bb603f42dd829b0aff140c92c8cf889770fc42fb8234861709ac25d40d783ca035c548830b0b66035c5c883fc8acf073c52d43fd825e2922185c5b301ae02740ed8b910616069c2dd8a350a0617f443288671f823f1429a827914f2296c030831506070fa4181430b9aaa035e06b830b0b6602742ed8a550b461632185c5b3050602742ed85bb200a168c2fe88671f8a1a8467c875514ee1bbc1b58bbd04ae17d4185435f87c60b6c2d2428383c228aa06bc5b70b6602741af82830a0617742dd85fd10ca3f0413c81cf01ad0a0e2d9809d06be17742dd85d50a0617f41fe87470782069c43288671f82211c29a85671e220d4c17185a90afe0a0c081830f0dde149c13c8a608bab16cc04e835f0bba16ec28185fd039e219c7e288651f8209e467c8a568acf09e452c435f83b617742b385bb03b6177495188651f8214d4519835f0f7e09e416945d3825e285a2dbc50301b617742dd85fd10ca3f0413c81cf0b6103d62d9809c805f03d401745b382ce282c0f281671512005600a8167141500562d98027002916ce0b385ad83c2288a2c5c3ab075229120b3c015039e005496b858b00be140c0b345a586ea1a1a2c5c58b25ae00522c5c05f03b642e42b3c12f1459087610e825a89770f9c85d43a79f8a14820e3c58d164904be281858c802b04bc2288015074e071c52f43a7802a2a8a0e3c015025e0a8419980d30bba108413081c706cf0b3401d4015802a299c00a850300be177406bc58d14850056097801501ae0ccc0698a1300be09e445a87ef03e627fa06bd0050bba0e9c00ac12f002a0d9c25d85f101ae0ccc97883e300be159c2d1830915522a1445484b3085602b453b839f0b1512ee1ed85dd0be2035c97883e300be0c2428186b90f4222042d682c91f790d9e1b39004896716ec420881109650d9e0ed805f06ce28b200ac12f002a284c2ee83a780be27fc1dc8bfe802b078400a92f1143a017c50b8a2b07a6098e35c82cd04c50d9e28186b90b4900560ed81e10bf22c1428186a10bba0f6c13c86b917fe098c2d288b1074e12ec16480151f8a3ef40ff8367210a0e445e845b183c228622d6ca47148a10ac5274567a53a295225dc3bb076a2bea238c941143103161e380c48847047425d434b8766159a182c3c3060907ce16681f2858f0f7c16342c187ae0d2a149c471058106fe1de81be80cf0f9c033405b87ce016a140c3ab0501024e14980928697050c1a5442180be2932017c423084200ba2d5c10b16f5169e1d78bfe85570eac15541b1875e06c22d2c3b9059a41822bac3bb17fd0e7e1e28129036d071e55186b914bd059e50989ff204e282a055cfc9072602ac0e340318e1a1bec018412f8aea04bc02f85f90a1e196430b886d06123c92097c05f05b902c60b38721025d00e601c80b1073d168e2818aa289ef13dc75942a59e523e847668e411f2e3c3400292090cbe0a944eb45a18d2e19cc363459b85f64432058c69f0161163e2f78b1a840308045ce458b8bda12d40b080708b0b18548e7457f97ca06da141c001077e0a0c905456785c204246a6455f8cea29e22adc3c3110508662cd87b4806700cc004420d841a08622a8ca7b09fe29f22a7c0471fed152612c8a25141a042453845218d4235ba1ffc3c71f6d07f67ca8f931d163db429086410dc207f21ccc35907fd0c5654584db14d50c161cc8304861b0c54395830c8a771c9439883108a67387410486571ec5145e30a86fe8157167405542d584ca0b541e38b5c823302ec08c446780e61bb21d2c09b245601b40e5406b8be20fb47e484b502c201aa19cc5b90b762d1a07cc6f5168d017e02f85f901f215dc04740f980be15dc07c80271599059627f906281f303e402f857705a6059402f8fb9054216ec228836b217240141ed85030d4209e435c888111620b247e281ff1f7a1d5437790a282cb017c2bb82d305363ee415080f908a2059480242d3945e076c50042a19416076c51c429b940604060ed8a3081f3017c03cc5771599017e0d485f125e2145c1e38fb900be0fb41328fc9096a038402a80bf177a06dc169804f0b3e0a6c1d28f3101f1017e28b805f0c1617c406b807902020ccc978845115522a14215833914ed040607e8a1280f301e42f883331f72035c2de92f1067204045308a9d14e205961da89a104f104062ee816501d2040452b416594fa10ac53741018bba1462074c503029501e619985f101ae16f41f1860b141a0ce450180e90682119a02fc5770a2e))))) (q (q (q (ReplayFast.packedGroup 6 0x48a143c5bd034a141492c415d9fba167c08f81a706d20ef41ef82e3026e0a248ea4159945e075c50c412b9936028c1d140c585a600ee062803b02b2295c0958a5a818b00ec52b815d00760a1c06280f51401031650080c514863ee42d840c594ce069444f8fc10b620ef400a80c5013a14d452c4287837e057601d815914b5031623b809e809709841b3403b8096031401d8159060e29aa09cc3bf0ef6360a01dc0c5009605645358a4504c2057401d85f711da3bb453480d307a6069444f87eb05661adc3bd81388077012c0ae80c502b229ac305809d0bb60f8c522826114ee1ae45f9803a818b03140258159010e03f453540c58096056453580c5022a021a0aec2cd1489055627b81870302398208ac5f507821afc03b8bfa818b03d450140879406078450d40599bde38140bd8dde8097021c025809700b1021e0258059180e016402582dd08de22641f88dbf0119016602581bf009617dc1f8874f03523554776916717820f1456580e30b6605240db8059018a2ef40438155050e16b40ae830d0e7a0cba02cc48321420e82025c04b0256012c0ac8a9106da017c04e8059062229e413c870511661e4c4588fc500be02741e183710b02130c54586ef0c86258409d808702290db61888a491dee09e2188c31102570f8c962812b0e760db21aac3e3258a0da47ee80c30b3216545fd431186aa287a08ac311022a04121aad203018617e430741ef90da141a025c15906aa012c503804b03de35542d2827911623f147dc81a5149107be548804b877a0dac0f789fb002a13441f18687077a17d45fd84b51782038c0a4912f0096475444541ef87c616940f7856b07c62e4c213456b8b4a0f8c0f78a2a89a30f8c0f74015839a005223bc3e306a632ac9754427942e16a413c439f834a285a0e6c5d7229a07340de4355835e17d40f08d5514260f8c13c8fc9116a034c3f781f3172627fa083c1070ad600b20e4c35503910cb61d582cb182907de7bd864282b3078c196815914ae286490185770186297c04e857f148505660f1832d073e017c04e8159143609bc0fb84d114ed07de1d78fb914de176c5ff415983c6030c23b8a2b012f3bb41f88371012e02340ac8961084e1be40fb447783c6016450e837100be027429a88b11f8a106437789610ba50e7e1e681e3065a0fcc1d7839f148a286c165826108ee29dc4768eed01a602f453781b1253a07b41a0889f03ea1fac88786b70fba0bb416e8b6688ef177405e8bff14dd0e7e19683f306e211dc30992031fba16f42cc861b1f920e7c16e886d0c2e0c24970461ba57202b4901839107e21e3c52a901915461bbc616461383c628ac237889907e20fcc04682dd1b7d11de19683f30bf21d7c23b860f85ba21b43c085078c2e0c247994477a40615dc04e837103c617d47ea8a1d0a6a1c1445888b31f8a1e4c20c86ef06da021c046838708ee0c4451281150a0d174e043878882471bbc0cc409787e2025c213812309a116e612583128b2b1cec1cfd20318be4ae2196c1e5065a28040f283f31aaa1d1c50685b9073e27fc02f8fb9013a282c2ed85218a064964290439f878a0694351889f114e3f043f4827925aa284c05691671dda0e7c0db80f700e1141e2ca8642865b079450142f587620f6413942f38bca051c382832c84ff30a413f415382a6337a114c3b51f8a08a2139c2610d460bd417982730a0d0cfe1f4833e85eb1f9417a875704fd15d613d881485db034439687dc85830b047bd876885831784176420d8bc20b0438281430419141e166850686370d1c2a642b18fde0c6c15843838bca0f6c0a387050ed2344445a8383242115361e8881689db0fac69543f59e660fd47ae43fb844a1f1a18bc0ad2571089628089ce814b28440528571141615e43bf809d044a178418b821707c609242e386a10c1a184c5ff83bf1f762ad48ff8405141a2b3c5688341021e4a6218bc09d044a17843bf83170d42184c7dd89fb0aea280218bc225013a1dfc1e091ff0bc2283450290750e0a144c2e08fa90206160c3e3841f07f61532112c317142617ac88f8cc902de0894205877f04921c441f18217012e13b4271868f0b061cdc2e987e3086e101429983bf0c1d0c5e3bf861b14260f942f48225199206fc3508317141a025c09990751406152472e86f50c9e397a30dc2ad1425184e30b80cd01663912307cac915762bbc7be8adc8c1b0ed41dd8ab68b2b04ec08244e98d4e13a494e453f97724a72274c7cf114d02965058a07142202940e78a01014a073c27485950d7214fc1c0459594261de406886b7075e418429fc5830ba512b63bc80d0869b066c1a640a59416281c35080d50b061f1c2e980a50af22832052c5c70a42229c41f88a510920ebc2e8841f095a14fc2ca80ad037a3bcc1e28103014a280a2f6c6b9011517662f28bfe8bab0b444ff45d38a0228222aacab915ce043c56d44e994020b3c50340b393f602cc4ff42ad844a17a4205874f034e174415691bb09ae1552012c3b500490d363bc80d1069a174427443a78b8e0e9c3e244e98bee0fc43a78eed09d20df22d6c5f707e2459c5e0888a8b4b035c2d281e5151116962d680f501fa16922d6c0d70b5916de0a18141167103d606b8aa301ae079454480d70bba16cc07a85ad013a29f429a84a702861c144598a6f0f261d1c7f58a9c8b53) (ReplayFast.packedGroup 6 0x3e694e841901f22cc2140c32506b906f61f787150f55006e001801b149203960ee8a2c8037006c00180998bbe026200dc01b000628d204cc2871b39006e18a8003009607741d58a3105a2006c16e8a2f079a09842de81a50d460e844539277015a1fa413992d90fa6341417d92df1a1d006e00181dd0626006c2c08a3a8037125c0d286a305a2000c02581dd14620eac18a8d730bae1bd414387c70a123a8400d80ad05020d041a18a3301321a4410e401b914a1fcc6b985d7226206f4072810302260e2400d830100520d045f08a3286270c4c96b90b8862b000c62742a787d61c548c041918e2a0642113c5bb0a4106461b2822707ce054c014415185c20d0c1b940f1839e297a001c581000503ae1d480f0800703ac15380fd22ce23b42fb83f1039e200c05e81511dda01c443682dd0c2e0c2408e8f031e6639a40c882750e5e1cec6fc8f15000621c479742a7865a073c01d82a71552293c54e8a610bba0ec45ff42a7870a0cb40e7819317ee00ec15384db113e3f0429a85890aa106e67ea815706ca0c542cc811d1b0e06e21c2c385073e182c548439f865a02740e7803b0bb6168c0a54385839e0fcc01d8bf714ce40646cc8a84865b02f407543159faa055c27043118ef636d2087c513021d0a9e2ee814a84f30b2c078c3430a9903ae2de804b01d606840f180f111da09e45278a71151629fc1db82e111da29fc77680d30ef649a406882c919b61adc6d78a6084f303ac07881e30a82012c13c809d0a26043c5354241a5e20272078c0eb03c6068402580f1149e29c45548a8b0c1602740e78bf714c2122c53f40f181d6078c02580f10c16027428981cf0076043e087824081e305cc18a85dd113e3f043c8856681d7289407580f104f3073c25e40f18a82027428985db22ce04ec0258a1b073e227c45286f50296213c424852301e2114c0e0c5891f9503ae51280eb0c1602745fb81cf007628ac26d889f1f8209e429a8b0e81d703ac0c9c577013903ae0b98bf7032614d44588fc5039e136c01d404b8b7a0bc4075804b038109ae17881c1862e073c56640c5968614845a440658bb60a1a025c0eb00ca0bc40ca81c124060a9c51c80c501b2012c2ed826b10ce17f42818a3884d73f1481f40d9a4064ae464290a11fba166408f83c506e20fbc05c8bef0082032c1358ab110360364966872f0eed0a9e1788066818b019407581c1240628e417883110096031452085dd257202b408f8747078a0dc415382c523aa162437781f50f8e0a0c2fe88670fce211c6b18b29065a2d02153c545148217741534311838202e40328a410bba480c2bb82a78b121f1c14185fd07aa28b2141c4ff1471070607582f100ce313a0c9ca7903c628720b9ca2b03c62a420b2c283142503ae178806701d504be1dc8fc681d701940df90b9145a0bc40d2889f1f820a9c06287911481019e0e7803a80cb07042ef81db03ba019c0328ac7062204bc572406580ce077407587471516070403381dd0bbe019418881651511019603381dd149100be0a385130bbe068c28186a10bfa12cc8fa886510ce22a424a84930f86213c41d87b3210a0744321854b044a12c41bd86f108621c1c032802e81d705cc033c1bf00cd035e116800880cf07740ed81c105e203ac0c983110e8e0fec18b8ae515d62b9c2d9838501ae227c0fb884f15be0d6403343fb832603ac3a381c1062207742ef8a8b151229240b2d29d115221040b28d9c832703ac0b9c1c1189d03ae0ed85df03820bc41fd874702e60c5c80289ff07721a8c0d28287011622a43e386b71082106c0c9850901d6112a20dc3690bf905ce1fd92030c2e047c89781c105e217e418490a1190a108402588f30a8a162432c850f1f3e392c39d81c3083605cc7644421804e0fee0eb82f107460a9c06243d590ca219c7e08fc5253a2ce45a48535169502e608f83c5034e0b8c1f380e70589019e1718067017214f2185c1ad06150d4695c9203214232140b9426d8df209b20c8c19122cd02e609d80b88627176c04e41938bae0f540c942758e9209d2136c6fb06a2036406840e784da039a0aac73f062501660aa805886a31bec37c872506a10f667668f5702f63a421b4c50314150d4606c87dc862f012c169803b159a06fc18b90050b7a036c2ed8b61116222dc7e28841034a17f44ff85031f720a8218bcacd037e03d40ed80db1f7211ba131c6190c2a1c8a0b3c74f0be613e2025c09d06d20b4c01d804b062e075c1ec849d02ce017c22882630d264ae4056805f093a0c240b383a114aa293c13c88b1065720ec2c483fa84c7285c1318a2a862f017c2288503217228b41a88a4080970da4169804b0656075c22883172406075c02f83a2862f288c210831707410e8e2138a2a8657012c1b482d30076017c2d985f903b6023c1d189fe80970da4169803b1472114402f804b0f8e28b405ad0b9050d012e02f80b50656034c35b8a2d2172012c520446f945a0e8e80880ad0743098416684cd0349035e06b8ae886db02b41ae4369813a00ec18883678aee16ca188cacd2406313a186c6a3077217b2169ca57018b031401d82d283ef14d4382814703ed0b4e15981bf02b2299c901811f225e297c056830d00be0574281809d05a62962186c159145e480c52f85df025e290a169c6a10a6a12cc45b42b3945e077452d4123823e)) (q (ReplayFast.packedGroup 6 0xec01785bd143200540e0402f826a00ba01dc02f0006004c0f1803f022628aa017c0130006017c04e85db03ba0fcc01f85f910e60acc52090231f72412428c8a38802700bc00981af01b6073c00981af005e036c1dd81e103420c4c500803b013a017c97889ff140a098468f889f09b615b4506403b802600bc0f081af0626043c5068a01007e05942df80150afa2822017c02f039e00bc00183070026000c02f809d005e00ec08785bf035e00fc0b98a5b151600542be8fca805f000c00981af0bf221cc01780cf02b100be009803f03ae2904001805f013a16fc6ce80158bb602ba009c02f002600540e780da802b27ec01f80f502ca021c50c85dd007e16f41d1805f013a04c40578a250afa2882009c013004e004c0e7806680270264017803f00ca02a4032811500ca005404e803b076a0f8c1e0828300f202c405a801315ad02d600a809d0bb60f8c1e0801317fe2bca058c03f00262bd2032c03f00ca03940ed8fb9202202d4516406581ea00fc500811d00be3ee41c282a100ca2ffc1da8a028133296c05883db0bba019c01d83b50b7a00fc2fc878101323ee443682dd1a3229243c886a304c208a445840b1807e2a4204cc5dd005e02645728bff15a5019e566802f81d200bc0338003019e056405885050b122882058c03f1456000c02f809d0bb616f415f402f826a03a405880e9005e000c7dc902300be02742ed803f0b46140c51c80c5153a07dc4588a7d1f8a057426d8a6e805f000c7dc805f013a176c2de803f005e1114062402f8006408c074805f013a176c01f811905a600bc5548a3b14e21a845ff86b907b60574930837b14fe0bcc1518fc2805f000c811811905a6017c04e85db0b7a17f44328fc10f22000c02f809d01d216f401f890f148229dc0ae92b9005e038208cc00300be02742ed803f076a01e45548bff14c103a650f80031f72408c0ca805f013a176c2de803f15222a2c5448503029617f453588651fba3f042cf87910a6a157c52d40e1807e2a12059c0e1093102c60678002802b182c00a40a9822a0392033c3070005019604c803f1425012e1368960807f00fc032804b016617e402f8873013a3ee403380778bb607741138a3880cf17e4439804b159a4ae4056805f013a176c7dc83c3015216f45458a890d42140c2fe832b10cd0196032803f807e019a032c03f016629ac0ee8a30807f00fc0598d5500ee02cc03288ed007e078c50e90ed14320b3c6cc8581144901de05980650a82027403b810f0b022a2a03cc5db029501de059803f143d019601f80b3189d00fe01f80790bee0fc409a81e522ce3bb45e085bd00ee283411a83c713fe17540d288ab0f320a24502898f0162057c04e86b700ca04bc5048281050501de26d88ab0f3201dc04e805f25e217541448a0480ef136c45488410b7a176c127841b020601dc898407980f2000c0598acc80f301e405983c7015306ec5664079816601e4059809d0152046456640a98bb600fc0ee8a3901d228ea01fc0b302a617bc02f83670006175c56683f122ce3bb45e0803f02c20c94898815b0a2a02a20adc00305e24154271906a82a702cc04e85f302a60fc409a8eed1782038c0ad805302ce01de060807682cf0264503415b816602740a98eed22ce04d41f885f30bb6069c3a7815b0bae3ee424b816700ee03cc1be851d2562030416f84f51a6d056e04c828302962b9a0a9c5db01662b340018fb920462a240748a8a826b044c00141199f72000a08bc0fb026904061b081530232056c97340b38b22040401d85f7035202cc0ba80990e9e1dec22880fd16c6331404e83390e02176c0f08131143a28941e9814304aa0da43fd4101816605d407a8101167a02cc04c8451013a04c42ed81db145a28bc1438a3b07420db451b40b3967a02ca017c0ad005d02ce08b80fd0006280408b803b0006012c30689ff074202cc1d080ad034a227c13089fb1416068468f8a0525e202740878065141a0d74504411d800627f400185bd0bbe27fc0d283a1115202b442090110835045e3bd83e50b1a000c06d4113822e044c211811d002e046208bc26f011a0e441e381b7022e3eda08ec5f5023a044c211807101550e162ed85dd15ed0dce858877486d321542889042867316c4500432d8712432218bc5550b560c56084810d16390c4e07a830103ae2ada07cc0f91a010c0607a803b157d0bee350834324ed0a9e2e19298837b0d8c0de428987520bea141c369014900561e08014839b000414441218782073207ac2f1062d03960ba80f4813305d42d2401b88fe12aa001c5810132293c04c800301ca006c260812114aa177c26d889f1f821e440138a428243012c52240e58006026407240f987163eca072c1d7142d000e001809914590316551879114bd02d605683a1145d02662c4801b0006026422880b50f8d026600187c700ca027200dc01b1492000c00d80991469006e00d800301c9006e2bb858103ba006c0018339050603e42fd80c481f3012c001801b0506048407c88ab0f32229c3ca80031656012c59983ab05a21b7417d86b7054e2cea141c57f05050bee1e58cba8507006c0018a388243027414183150242006c00181dd148206ec4498a39207e0e241c380ad113e13a47e08a2f0a6a11ac519870106ca1eaa141c01b00062d3402581dd146228ec0a582831b39) (q (ReplayFast.packedGroup 6 0xe5c0da88130b6a0c8c2b082c2825f1d1c02e412b879a09842ba82aa823b047429982090429048e3b18c3a824337546ec845f1bb5047e2db813f16910476299811d08c2114c70a411d9c16116c7b2411b8b3a455208cc3c1071d045635183b907960b441a3927682274b1c1a641018efe0922040c2d9010202f2066c50b0b9e099c0fd408185b20b6c521877f0d460b6c16c808100160a5c06640818af21dfc35182db05b2040474b85d1203a0a5c28680810c2e3dfc3e38a61083e297a080c77f05b60b6414b8100821f42c4819837e82031a8c066c617019a39142388a5e806b185401a40fd8b9e4a6a07acec71ea205ec74540238046394c20a40f38d462c2a074c6a10d462c9a072c0e500d202c2072c0bf007e10ac05c8013015e129c06dc56d0139004e3bd8012804f0d14170922c80170d7c10b80b50016048405d833301a603f401380af017a07cc450929c8017027401780db1afe1ec41af80e5078204542fa8483001606da072c0db013a00bc1f183c102de1afc8a584af0969038e05880bf007e129c05740db87c647b404e802f02be058c775840d01b5038635080ba81b7085c04e815f02c6131c07e80af016a02ec2f083b917fe03b405e400b87c62fec00584b481b31b4c05d40d787d205148f640cf9f720172062cfb9011d030e10382e681830e2414a40a58bd617441fc84d701e5000e00180a4817f000c54140bd8006299205dc003154102e60018aa6816b000c52940b3800628a2058c003142102be0018aae8153000c54c40a187760ed450d40998b0e0d32043c003151e2a0c1a18a74810701cc2274081897e480203bc003151e294c1658a6480d300bc0c94067800629d454182a7154d014e001806714e900be017805300d20f148014069805e073c001806900a600bc05c92c714a62a0c03b8aaf0a7e480c550407780a600bc03481a701b101a60018053023e217401780b9258e2a3c5508a83075e171c0348aaf024601da034c00300a64b1c0178083147e2a3c1e780b91506051c2f1811f10ba2a841d381c501a60dc44cf81a707de01a481240538b0e014a032c6f500ed014e0018a75005e1ba4029801500062a0c1e5834305c20ed40328aa11f72294c16884430101019600183cb005e171c35086d324ee227c16482d10f863f043fa8a530a6a09940418aaf147e0fbc0a381d104220c9a029c01500a6000c01781b9147e178c7dc8a5300ca1bd4040c581154d019600186a3037228fc843889f1f8227646b98065155e4af494786b70e02020415a40659ae6175c0c881bd093202846bb4053802a000c01781b9154228fc36985e3079e227c3e18fc100a62abc95e928f0d6e1c0415a92d10d19014e220802f8b0e000c0178a6480773f742cf8371023e0f140d382e323aa08c4163853b01ad00be001803b005e014c34984c100ca0d545bb8b7f1702044c2e1853516ae22c41dc86a31309019626083f3035e05d401f9203000628fc5418aaf1542178c5ff837b03ce36443e5901680a7014c03292032572030c03cc0ad00d501de5dc875880d7000c5478aa109d2294a032c03b007d014e001803b005e00fc2a28a3f151e2a0c0a3805314a60b2c0018a5305ba1a8c90183510c2e3a9a029c003151e0f147dc8aa103764ae455380ad00061b4c35088a7107e08942c48a98805f00ec1b2802f078247fc1ef8137007e047c17191d50a7608b4697402f97ee00ec01f851b078a047c16286ef00a6000c51f8a8f155e2a9c2f183af005d014e1e2811f06ca0b8c8ea81a71eb64ae4901812a807f000c53a403b8b0e000c53280030076014c032803f155d019e26d8aa680cb02f4476805f80060f341da8aa115060b3c2e382fa80a7014c0018a8f155e2d8434988b108e62a9a029c00309822a3a01fc003059e03ac5fb8a82807700ec2c3803d800628fa01dc5810b0e000c01d85e3154e299401e8aae8077000c01d8587154e299428985e3059e000c2c386f500a62a842f983cf034636642218a8307d61c5427686b705ea0e04529803f078e0404953405380060f3c0d18fb914a60b3c17a86e2807f170c37a803f0b2e2034424889f0a521294208403f8b861bd4250849f0532104201ec2690f2100ee2c38003076a2a3c5328a3f0d26178c2608aa7155e1bd4017c5c3215a1e4200ac003151d004e09e80038006004c0f281dd07e635544fe8015013a0d9c97885f104d628145018343005e280403580b30d3a0304898805302060a9c506402f8026079400183f3002a02741358a0303ba27f49788a050686017c2c589ff007e284c8d582ab063a204a00ac013000607940ee89fd039e004c00181e5007e284c0ee830114020ea400a89ff04f228140178a0d002607940ee800313fa0fa450083f31aaa17d47e48bc1096a038c029803d015a03042748a0a805f000c00981e514020fcc00a89ff04c246ac2de81dd06020ea401f8a1307a2355428984db0dea093c03c8443114a13f417c884903da09fc2918a0b0d3e10747f1401580260fcc0018d55078e07940ee8301007e284c4fe85f5002a28342d7811b060604140a88a04802b004c1f980031aaa0f1c0f281dd060200fc50989fd09b6093c44f81031f8206dc29a80bf01760cfc50240038026000c00a83f321d9000e0098003002a020c02f809d1f7201da00ac0130006017c04e81e307e6) (ReplayFast.packedGroup 6 0x214612809e80a700fc018835900260f14171830f000200ec185818f05ca058c042403d807e004c0188fb90176069c03080bd00a600ec2d38014807700fc01882e300260f140d3800b07be0d4c01e87471e22101403380b900d202bc01d85c3020a0c3445880b51f8a03140e680e120de0c3a018c03f006201d40df801480eb023c04e807910a23f1407680b1006200fc00981d9007a01d404f80d8811f023c2bb80b0811f0154018845102ea021203cc03f002600bc03c8701017e023c09780b8817f0a2c018408f802600bc05885c3017e00fc0ae80310e9e00541d7834703b200f41f88115016a023c0709277059e02f444882d504ed023e009802f019d01e605f8013005e02c40a1803f02ba00c403c80b90b863fac2f1803d001600541d78347022a02d436280bd059e49dc06780e080f3004c3a3803e80d306fc01f4031815e00fc0098031001600f41b587470172170c033830d020a02d44588fb91f8a03843aa86ef03fe428c5c9406782b600fa018c0af002a02fc02580b103b200f403388131f8214d40184067802a0ebc05f804b0162076401e834707ae023c1fb40538bca03e201fc0db007e014c009801500d202c403c80b9021a0d2403381310481036e029801300d2021203cc053002601a4042810f002601a403c80e301b501e603c83030025043e00981c700f3014c0098069010a073c05a805300ee014c00a803f002601a4058834900f202f2082c791257e03e60ac803c80f31a8c09540538026002c01e8079078200fc68091ff01021dec05783b500a64afc2ec8edf116202ec05687e71f7202d435192a080a7004c005803d00f20f04680808100a607c444f40ed80260336017809c815314ac10c405780ae2a1c05480f90efe03943e385790202033404e8a95026229b2066c57100aa1f1a059c03509ea1c8a052c50b019a21bc087847880af02a42b880f901660fcc02b80a9014a2a6c04e87c714120ebc18d8a7b069e0cc41e38a6d14960d24351812b01d903e62c380a881db0aec52e40e5852e000a059c3f300ae1f1c054900708f63f82052c0a90f8e0fcc3a7916700ea1de4256858700ae02940c640978e9a091488140958242025473d84651cf9025623184611d1502365a181d3163d00ce34d8032811707640ef8a14810f15a421b407981ca004a025c0690027022c03c8013060e004c04680bf00f2022c0598015009602bc043803f00aa0274075808f859e0412043c371002a02bc04788b10f7a3f140ff81270172171402ec3ad16421aa4377869f03321e24081918d0609012e05f801507960eb4776805d017a065c2e58095012e0d040258086812b0b241bc8cf5012a431c176409784ca49dc1fb869f01c220542ad858101d9017600a80bf00ba025c043405d859e0f2c1d683f7102a3f142c0809700a5004e02e807901160f8c0098b93007d004e17880130116023405f80b1015e129c018408d81162fdc04640ed9f8a014a046c05d19fa01e603c80b5011602cc04680bd01da304405781591dee1e42076c2cd04c21a8c05985cb07d20edc0d0801501da35bc1e680d3113e49dc40387eb00ba0d040ab82ae81db4bbc02e408d853a01e404580ed011a1adc0af808101f1057e059801503be19a4058408d811602d403c80ed0d4602cc2e5808d002a3bb46b780af113e0564102408d853a304404080af02b23f9c44f8fc10ec21c042124079816602d404581a100f2057c046416184c20b346d9415f807e02fc02a8013013a02bc2458104811b01e405f80b50166005404383cb04f901e605f80b5011602cc03c801500ba057c05783f1039e023416e88991b7d057e0ae83b70342056408282d104c21ae418e87910996204c45a82b1211101e61db83e3037e3ef403c80ae82bb0f241e583d307ae005404080af0ef6080a03cc5cb059201e4040408f8a6a064a045c08b011e06fc439408f802621ca045c03d015e17941ee808f016621cc1bb85cb0776057414e83e10f7e020405a9079080200fc1c4838b1fce1a8c44f808b0f863f0435b87651f66034c17b8efd017e0b8429a8321013a329c2b780b882bb02cc01e808f10e60eec2e580af017a057495f86b9011622c434f8fc509861bbc0af82db051d057e2c0805282bb02f42e5830d0169056e05e808120f101d68b380751dd905662f080308187018c7e781448063015404e4009878a069c1718f5b0e42163c004867f0d3600c4061830e82a715e421b411f823e16dc5c4415182fa37720a5c52d0265051e2e78497041d0516335917c827b060c0be8e60826f377c0bb8dee826b0c5c18a8b12825338c43648e32820f2a2c0ef8a2480e31734875405f9e7e3d2422b8dfe80ab01c400a85770162015401f81a9039e4bc405e80bf00be041c21580b880e3002c05985770162015401f810925e202fc1a2856d00cd015602a845100e104160e780bc80e3041402a81c90aee06a400a92d7016202fc05a80bd068e04540d885c300e202ea082c03700aa15dc228805c80ab01540e792f1017a02fc00580b3015e0f8c1dd85cb1f7a0b2416d80b500f31a8c277875a80e3041c05c4055839e15dc02e8055017a0f143d48037036e175c03c40558aee02c41cc80bf002a0d1c05780bd002a15dc2f881a900ba4bc40b48129006e02fc082807100aa01dc05a8fc9093602ac1d582610556)))) (q (q (ReplayFast.packedGroup 6 0x1ae03281bf0012102c35b83e5034201745388a3b0e22034c035800325920c441df8a6101a2293a035c00b037e0194004805d147606a43bf874f0bd202ec53881af02ea04241a281330c0609d42c1803d1ce101762bc8008804b074c001400b804a29bc02e8a8900be288c0058a3900cb00240e980cc80bb0fcc0128a6f001628e400481d503b24b1c0014025804a00de0708002804b002c51c8009004a2a8c0e98a2300d60ab45444025801628e401281d9151100960048025005f15c404e4025801628e400484a703a629f408c8a22801700240058003004a29bc0178a7d25e202742bc8131153900be0128a6f0016000c004857908562a72012c009004a0404544400b80120094544800b020229ba005c009243a29f40128a8902722a8c305809d0016288c2e583bb0af2019454e4025806e29bc04c8aa300120094001811303be29f45118449149a0214078402581322a8c02e809d006e29bc1e880090bd648740178a7d14460d0c17087050a6a100c07581a1116222cc09d80250ff212d419483ed053e297a02ec03714de4bc453e8113022900de004803700064b1c51185cb01322a8c90e8a7d06e2058404e853511621ef47e286a900ba0c220b0c037022b15dc001403781322a8c00481df14460cc43a38a7d153a170c629809d022a00dc526411381322a8c004842b094e2a742b4809c8133002404c80cd8b0e000a04cc1df00d70024511806b1472459c0898eed080e29bc04c8a4c80d7288c03a80cd00d504e60b081391499058600483f125da033451181a10776487453e8ef501a60664544840b24e61adc53782e10622058452f419984e200241f892ed019a288c90e8a7d1dea0fcc1e586a30c2e09f41a084ad0ef20af41fa40998332002404c8a2303be09f40018343243a29f20ccc0090796066c53e4099813200220cbcf4f000606240c2817f1c363a241158ec4832b32348d941938096000a0c8cf591e8e028c7a741219e9e04847a341719476004c51c41678eea05c2096c77d173104ae0958008824f1844093405f82ce002496380031f5204b400583bd032215c43bf91ff14fe017c51d4191877a0024963800302ce064c0718190832700240058a390ae21dfc8ff805f14f9064600492c700061204009877f06d6018475f817f1e8d059e00492c700063ea40968e97055a002c5208aa3155215c492b80610b060274240801302821a848db8eba82c7058c0b3418f8b9e22f20c6cdd31cde029c7364173800606240c28e131d06010c429416ba08242ca063c0c71ee905a67a680a71e85059e7b78f83014e387a0b2cec902fa387a0b1c163013e02b470641639ece02cc70b408d811a07640ef8b0282bf376c0558dd682bb057c0ae80b3016238020afcf3f1bfe02d47a8415d9bf602547a0415b830605f47458e5b015a157474241599d8e02cc75c415782fa3b3a0aac74b02a9033e2e780cf03f610bc01a800d089e0a120a8c151013e02b470841519c3602cc7b5414d9f2202cc7124149816202d470f41459ea6380c0598f4281e7285c35280f2827f04fc0c181771bd904fe0a88e5c810f11b4043844e827b060c706413782ea152209acf8321aa3b22097c38720ad04ae3bf84ba824f0e6c21482ee8243029c702411d9ea23cfc0518f4882231b943a6410f814637f2063ce23014e3e1a00fc01f0022031a02ac0550011043650980090ef20392082c2f91d1d03e63a58de281db383c04f8e1881833dcc7c280a71c41010602080450181036e6f880da81cf07ec00440e38b060022070c5870011036e308833a81b315dc26440d185c20ec40b040cf99e221ba062c5790b064a0205fc01d216205aa042c6a305a20f44130812b04f6021445885930f2102f633e90b28177459c068832f1dda022c86840b9802628ea02bc46900ad02d623180568167118402b40b188be015a057c45d00ad02b622d80568157116402b40a788ae015a051c45500ad027e2298056812b119402b408f827a04da019c0330aa9019e242806680c7018c0a2408b8ac60442042c3b904e501e60bb81851d6101de2e88ef30086228a03ac571001101ae0ec800280d315e430185ff09a5019e001857b0f6d01860058571023205b202fce97015a3ea404e805f00c204b492b82c90d723f0c3b482c1070622c415487e7112a0b6c527406180c2017c04e86b9058215e4538406180be027417083450d72345202fc09d0e0a1dfc0058175063205b409f82ad00be01847dd84a7148a1a8c76b80b31da9018602f809d14ae08342bc8a6080bf020492b40558826000a029c1a70352012e0458a3503a6287a01fc18502fe396a018c03100ad00f628080568077015c04a8ed9067900ce0ba81348063017c5808dfb08b63cf200ac491023a015a009c41f00ad00260188013007e0f140d38359009600547ad843d0876002403d803321fa05242fb80a7014602aa019c03f002600c402583590076005438a81a7078a3d6c171928318921be401987dd01090056057803f002600c428d80b90076005417183c5034e012c01e80b50b86014c3778b21114a22ac424879900aa02f41f380e680ab02c401d8015055602140c280550a4e0272029c0af007600f405a804b007e00c41ac82e300260f1461f830f03ea014c05e807704c201840f680ad029a02ea030c03b009600c401f801300d6) (q (ReplayFast.packedGroup 6 0xbe040812d1c6200bc0968080805f018c040841d00e2002c00980b30cee030c003802d02d603840178ed48187137c003802d02d6017407090c11516000c0ec8a3a8167045c040c063083a01c403c81610102018c8c98ded0166373c03a83568167034c0e190c102e10206031841d00e202cc8c98165006d01e63a280cc80e3033c0a8929a80c7001c09a807100c6054407e84970332033c22385590409018e09a806300e3365c6a9864b01b9018e09a800700e2135403c81c5000e06740a784df09ba18442648081027e018a03cc07100f200da038c071018604d47bb91931d76038400181810e960512038c199018604d400380c9035e01c43ec87b702b603620d7c0070992058425440c9829e04d427384e5035e184426480810a6e492c031cef91c9a3e947878fa71d26018c7e880c8835f030c09a844d21aa06bc92580d90f6e3a4c0bc8ece826b04d4061c0c31c1906760ce819909aa14ba09fc19909aa14c2061c0c30aba080c925813f01b1080e0618553178e001c0a340c3978e001c10386111bee2f1c003814f249613246f98ddd02c214dc295819909d638b42da8dcf019213943e680c31c5504d600380950406082c10686110412053c92584c902c214dc295820f1d1a05e409a420f833213540f54135812a10fc0038d851e1600147cd813509d6032433e8e4b0f9a3e647e787848413001c104420d841602542ae820d02a20592106d24b027d082e04a800701b205446c2820b0aa6051a105c00701b208260a88d85040f08142958146840b039c0a3804d234a186430a820b0a39036600181a501b1080e04a8f6f025a01e407080e4827b045c0d8882709aa05440f58003034a155a03cc1171aa6001c0ba8203027a01e473f41fb83f63ddc70680af1ecd07ee0fd80b50146385a101cebb02fa3832043c48700fd00fe071800302fe06246e8803f1cae0814043403f800605fc01f80879cb204b4730403f800605fc0c48dd1010e080c058803f00ea11f2043c073008e021a102c0ab013e00fc2448e54840705fc72a41f783ee02ac0588e7883ef3a1404f8e7c82bf057c6ec40a5814a386404a8f8481db0e541c6840500a5030606080ed016602b47b441f5815e02ac6ec41f383ee07cc0fa41fd82c206c429581ea83f73e240538e2483ef07cc7d541f59f621b4479941f383e61b2436b8f3683e73eb43668f2a83e3155c0f541ed86c605ba0e9c1d31f1a3dac05a8e1a83a7074c05180af1c2107ae08985b483a738a40538f7882473afc04f8ecc810f10e404340f38246000a074c0e903a603ca0f3c1851bb1079674581851ea105ce0f28e8a81ff02ac75c40f59bd237940588dea8143119c3ba801100ed024e07f84df20823baa03cc07d09be0282015c12d01ea00f42c286170a9e09c4070805d00ea1d243a2872f0e76000c04180932366026c03c80110056011482c800503fa217c3ea903901aa39c47aa8f3f03d63d2206ac003030a03540b94093803201bc03c8c1d012601da07ac03d0b0a04b4070805d0e921d140018f9d002a057486a818902fe37a203cc0f500f2079674180d5814639ea025c04b01a9078e350800a820b47fc1ef8fbe81734b0405c8f7681df166c082400981de00220c7c18f001103f607e8008810f021c00440c5818a002200fc01f00110396072800880cf019c004406180c2002203bc077001101a6034800880e301c40044147828e0022080c1010011046608c80088237046c00441e186b600220eec2ff0011076e217800883af0fe400441d5850a00220e8c37f0011066e0cd8008839f088400441cd852e00220e4c2b90011071e7d48008838b44f400441c188f200220dfce43001106f674b800883773f5c00441b99de600220dbd031001106d63008008836317fc00441af8ad200220d2c57b0011068e2b980088333179c00441618b9a00220a9c5eb00110546285800882771de400441398efe0022098c609001104b630380088257181400441178c06002208ac5d10011033e2e78008814b02ac0578e20806b002424b850b0b9e179c06780a5216233c401a8b2c822700242c1802c821316d4296811681e300543a2802681d749ac00440d185360272066d01d0011031e2a1800881773adc76080a31d8d02868208ff0807b00f400540898f0e0022042c70f05d5020676c800d22b501ae6f7817f1c0901960bf8dfe805f05f402a402782a2031a012c0090af2009c012806514d229fc004800b00d6000c3508089005d01ae013802500ca29a453f80090efe002c946837700121a847be8411148e227c1df82d71f8204b45ef8a59150a4afc519406581c200940d781330a9200243bf91ff077e0c2430b8e98804b04ac0048101004e1dfc0058a33077600940049273258a2a141f085d914b1009e0048579004e01ac0328a3a80d7009c0358009035e002c2bc8101155202843d9889f1f8214d40174027806e0024040810100d61dfc0d7851f02ea04cc085800b0b920284350802714ee3a642c281cf2212295c35c8e9a81030384001808500d6002492b808101761ae4160802e8177074c520409983123792042c0e10006021437a83b30016103c1a5408583a628c2035c319035e002c0df806500d602145188f7d167a28b2042c51f00120f9420585e90e22447c5e0858704b204cc03a816f09c6160c73181530075) (ReplayFast.packedGroup 6 0x12615b81c8806b038c02e914300ea01240a98067011600d48b3813b065e198c129825b23e2097a01ac05d01c201d4071805500920144045815300ce00d48a18091009a011c0b78059018a12d41f681d501ce442c12d409180ba038403a80e30092022c0168035234a10dc0ed80cf02a612e41be83ed21f60752028c153005a450c02892450fb2469494086190122123c8c54091819e22f40e78387214606fc099408b8092054c033803501c6038402e819b01160144048406781c601743a280670f6d02460458047009a054c1f484b5178204dc8a180c504b60874111849709e24424073408ba50210dc06b81dd031d012602e80e3009201648d2861925020784016805500ea038404e808b0e5e06d404b80190136001c0ed803501c6017402c901f014a3f4c070807500aa00b40f091a50c32025c12b80191f72045425c8091021203ac056832d021a1c143518ac4812f016408a88a30a3a462a045c0c700910166026805103710126070804880ab03840d381a90093003c025403580ea017407186110526450c01a8ed904b500d6071805d228601d41498611001a407c12d400f81c601d402e803500b2184402a90a900aa00d4024800f01c6025c05a405580b204e401a8049001e038403a805501c6017439983571db20a2c04580c71919022e0e382fd011600f204bc0491afe038403a8055013a0a6c071807500b2184401a8049001e038402a805d07be0464093833b066a446c099839d05d20bf495881470079016609c8035001e038c0138139006a01240708055012e45c402c409781c601748a18139006a012400780e100ea01540568051248a46943a6809702321a041314097826642dc1de8b368117003480f81db038201c4858848d0b41017e0918ec4806b06ec07180e1001e04e403a805d05b6094401a808b06e6025c02f8df101061d343108516812f038c02e8087008e076a045c115027d00d60078139018e01d402480e301c20b64007824305b604e402a805d032a062c145803500c700f41ec40618162027c761405f8266152407a4049801e04e4070807500aa038c02e80610092017c099808b02a6472c1f1840902621014067803d0712094c03f90df04a202a406a806281170074915404981c20184007813901c601d402e811b00be04cc01b80cf0262054c0b691ff077e02fc0db80b3099d003e09c840905b20384007806100ba017c099807501c604e402480930812015404591eb04721d3404b80dd82a2067a04bc0e301c204f40c28183021e1592045c151001e044c08b81b100ea038402e809723960f8c07e84d90aae022c175837c812f0174070807501c604e4007804902da0f7c06e405f827201d40708101097605b2024c409046e0412007c1390812038407181cd001e090c16d8d6b037a03a40248103077a07a41c88d8a809304e402e80e101c60734007840905b635ac0de854901d1003e09c805d01c2038c02a81cd0812105c04b81bd0092017c005800f045e1a84003409781c604e402e80e100ea01540e684170fb2044c09983bd080a0e5404b873f0df201a426a81d2812f051409c80e100aa105c02e8133012e10220a2c13901c2015420b805d02660ef420283950722038c0e687d9022e1ccc3948c892132083c0e9413f838e0f0427d816681d304e420480e301c20b6c02e819501c235fc02a81510c2e00fc0748e74820b045c0d8922b04a60074082808b01f904f620b8093031a06246ed8dd50146375a049c1130ec6024a07fc0ff017502b6056812881873f4c3a640ad81860bf40bc8187015a3aba055cdeb015637a2061c12901860bf40bd8deb0156379a09bc115005a078404881b88253057c0948e85015a3a2a062c003206a04dc0af8129031239ca048c04d097246940488619004100de001802f807a00bc01b40b3818a1ee405941358b6a21f4045874c8253057c0fa80951d0502960528f951c4e02b47c540f583ee05ca05ac0f502b202d404a8eb6823b0b8c30890df1791043e0878dfa815f02b40578ec681fb06a48e584d903d5037620283bf01b3185c064c309000d030e6ff8dfd01563802059c01d02a604c2054c11d0152027c0588f4a81533d040558f3c80cf033c098406383ca010c7a881e502fe43c4763403783ce37fa017c183031239c2003c03700c600bc0b180070f6e407c02680e6800f019c0b08037016602b4017816300c6069406691711d1a361400381b5015206e48578e3c80cf02cc031802f006e058c0038d6d22e214ac7438183028e019a054c04d22b6407c054918a8167018c3a28e3080c700dc01780631c2e387c0558e2480c7018c04a80ad1f11018e7c880af1f0500de01780b3018607ec0648151006d006e08981170362492c0288539097e12dc00d81eb0c32018c07d81a30a39032608b81b1000e05d40c180c9249614e425f84b700c607aa064ce93015e3a1a061c0e1018600bc05980c901a7054400140c983121d2c0b44025804a2852061c7a7025a45c402e80e10372450c0aa85491d3102e63258151086902ce0968e308103045c0d885b503fa0c7c30c843480c7014407d88a3213100be031802f010202cc712812d09ba04a2049c117012502ce08b8007016a365c059809380fa04f41078175012502ce05a8157083a01c426f800b000643040d280b8810300bc03181490299))) (q (ReplayFast.packedGroup 6 0x5e070801b003a034c000805d01c61d2403a80e1011e0d8c00b401d80021d243a580e303a5006e00087490e96038c07081d301be006a004c00101c6038402e836f0011005e08b81b102de05b48d284370352186425b81f0800b0004071807506c6094a000c00502a2001400087450399002627d91b28003001401080e300ea038402e801d002a184400080b5002e0022000c763104e155c12d8001028d002607180750042007400a8611000a033c02e825b04ba00041468009033206dc24b8071003e42c421984f28013069c07180750042007400a861104b6000405a80e1000a06dc038814700120494011833b20e9008e03a805d0e52095c958401d803a01cc002806d03a1007607080e30eea0014067802120d5003e0398775036d001601080e301c2000c0028023003a003c08b812b0062005c03991b302fe000c0bb8f571ce602c4736401782fe0572007c1130046007400280e10006003c071807500ba00ac0168053002e009a016c003013a050c0a0807301b6028426f90c107fa077c57e40278056008c00280e1004e000a015c02b0e5e0332015c0790056038c011802101c2000c00e815d030200f4032402b81c601d4002861100460cec089801d01c2000c02e80d1010618840cc81a9039613ac21688528047038c015802d004500ae017800501c6435430a882700ba10a48c9812b0e9a1bfc03a861103fe00ac12d402f81c6001486a863d019200ae0718075000a02f40708093232604ac86a8615104e0174214874d0dfe346c8bc805b023a0fa410f402381c600140cc805d104e155c070876309d616d424d802301c6038403a905f2455008e07180e1000a024c8c9807500fa1844001825b005e03dc0278028803b0014070800301c601d402e801d08fa3b6401881130056069c64680228063038c03a80051db211f4070805d022a045c6468036805700743a281990262005e00280e300ea3b6400b847d0e7e0384001805d082e13541078c8d09f601a437583c524da208a00ec00501c2000c01080e3003a02d4013c12d082e03b40898117036204b403a805d09aa083c03480fb2562044200ec005001e038c070805d00e6066400e80a109be072c0c9401d81c6001403a80732066007407180271d9a02c4768402781c600ac01e8ec71d961b24764401d81c601d400280e100060084756801d1d72026403990331d7a009c3678eb6804f354401f401d80ea0384001847d0131001601080e3000a0074020874500be01040718021003a1d14013804101c2000c0188745003a0014071805d032a018a018c0410e8a1ccc00e800501c2000c01080e300ea01740eb809d028228ec0188013023e0cec11f8026806301043a2801d03ae0174070800300ea02740a08a3b00661ccc002802101c6011408f85c300610116010873300ea027402281030e8a075c02e81411476144c2e08525109222943694045808a151c79e817b1cf101167a2817b1d0100c6289868906760cb40228525109620dc11f8031018206042a38056808b040c075403380821d1400e80e10006003c03a803303ae02740a08a348067038407180210006001400e80410e7e1d1402280490e7e008400780e301c20174081817b006616e401840498006054c0d4817f005a046c25a803100a2052c12590a2808b007407080030042003c071805d008a05041fe8a3b15fe2cfc0cd8513021606842e48013168a14942f08845109a0eec40687c102fe06cc2518f3e808b0384001800f00ea0232021c0bb00c203fc75a404180420074070800501c602a4001817f007a02ea00ec00501c20084071812d0082007201fc003030a00fa020c04101c2000c002802101c6010c0228eaf1d5a029c07c4045825a062403540438e7e003c070800300a604b4071805d049609447598185007e35440ca80430092005c00c84fb00ee08f4065404180ea027409680e10006038c0bf80410e6601142a38196808b04b47b0404181c204b4002802101c600760018191032e05fc75f80a31da10016007800501c2000c0298041003a01d408b805d009a011426c849b1fe2003403d8c8d09f622bc4ac80ca809b003c00280e10006014c020801d01c60124003c1e3000d012608980750c8e3cc4355869900d10106002801d025a03840018041030a06246ef4041800a00740718021025a048200ec0e300ea03849158011003a41640d4804109b201160898117036204b403a805d0269010603a80e101c648ac00e81a90022416412983e9022e06c402e823f010a13640f8400581c2000c01080e300ea0134037922b04a608ac3ba8045003a0fa40dc805500ce1cfc3998251009208fc01e8337000a016402080ef042638d2033c18501e9016607081850005015607180e100420174054805100921522028ce711cda027c737404d81c6008407840498e661cfc0aa84c5046604ba023c0ab1bcd00d60578ec3012a3b02010c05501c601d4070805d006a006c023802102a2000c03f84168043044c08b81b1003a469421b8619096e0082023c0350226045c0d8812d00aa038c03a805d008e0fa425a8ee90092013425b8134809b044c26c80808093038c02e80b8808f00d4071805d0172038407180350362012402383a4809300d409680e300ba450c03a80e104b6097c024804d218205bc8f580c2809b04b40fc80dd0e99) (q (ReplayFast.packedGroup 4 0x1f6400c812902ee0042002c00300021d2402e81cd010d000e00380010e921d2c071807501c2000c1268009000a091c11d80e5001601cc0079033007a1dd4152400b808605dc07a400381c60004003874b0e9201d402e8015016a005c00180cd039a045404e81410036002c08380131c21006e6bf8024802f00043a5800701c6005405a874901c205f40724015800e00043a580150e92038c03a80e100ba005c00c807d06de075c878854900750066000807501c207b200bc00100ea038410d4011806a011a001c0e100060036067800700021d24066400780ba038403a80e30002005c00e811702a20034008800705223cc42c28089089e323400c80f30035001e00080e101c6005c0a8805d00ea007400340118002005c07080e302a2017403a801d01b1003603a80e3002e054400680010032113c26e87490e9616140f9400d81c6045c00b805d01c201d4000801d02a206c40068011041e13743a4874b0a3a186431386ab03e500460d681a7035603cc6468028801b13540a88011001a349c22781eb0c2a187c7c780390d5d007608b824d0106119c3108011016e006e28e820e802f045c00080e301c2005c00483750036012c1ff81b902a235aa00dc00101c6038400b8375000a09340d8874908ea430425a8853070e0e4c0a8820103dd) (ReplayFast.packedGroup 0 0x7080010e920394001800700021d2c071807500ba001400684c9086e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38281 : (runProg 6 (evenMask 217) (s38281,get4 s38281 0) p38281).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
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
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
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
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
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
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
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
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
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
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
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
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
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
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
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
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h56 h62 h64 h72 h80 h84 h103 h108 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s38281 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3582,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z921 84),(R (R Z4737 u8 8) u72 72),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1653 u80 80),Z6088,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u108 Z2467 108),Z6833,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z139,Z3826,Z139,Z139⟩,⟨Z1119,(R (R Z4843 u8 8) u72 72),Z1119,Z1119⟩,⟨Z1856,Z6258,Z1856,Z1856⟩,⟨(R u113 Z2615 113),Z7255,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z455,(R (R Z4025 u8 8) u72 72),Z455,Z455⟩,⟨Z1330,Z5063,Z1330,Z1330⟩,⟨(R u56 Z2042 56),Z6470,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2999,Z7567,Z2999,Z2999⟩⟩,⟨⟨Z573,Z4251,Z573,Z573⟩,⟨(R u29 Z1475 29),Z5646,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u124 (R u108 Z2284 108) 124),Z6608,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨(R (R Z3314 u120 120) u126 126),Z7770,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3639,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z970 84),(R (R Z4758 u8 8) u72 72),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1729,Z6134,Z1729,Z1729⟩,⟨(R u113 Z2512 113),Z6861,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3874,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1152,(R (R Z4871 u8 8) u72 72),Z1152,Z1152⟩,⟨Z1927,Z6356,Z1927,Z1927⟩,⟨(R u62 (R u56 Z2748 56) 62),Z7323,(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z498,Z4066,Z498,Z498⟩,⟨Z1370,Z5148,Z1370,Z1370⟩,⟨Z2156,Z6496,Z2156,Z2156⟩,⟨Z3044,Z7652,Z3044,Z3044⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4380,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1497 93),Z5974,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2317 109),Z6666,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3355,(R Z7814 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3677,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1026 84),(R (R Z4783 u8 8) u72 72),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1786 u39 39),Z6180,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2530 49),(R Z7015 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z291,(R (R Z3975 u8 8) u72 72),Z291,Z291⟩,⟨Z1195,Z4925,Z1195,Z1195⟩,⟨Z1966,Z6392,Z1966,Z1966⟩,⟨(R u103 Z2830 103),Z7362,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z519,Z4136,Z519,Z519⟩,⟨Z1413,Z5261,Z1413,Z1413⟩,⟨Z2182,(R Z6532 u64 64),Z2182,Z2182⟩,⟨(R u124 Z3093 124),Z7691,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z724,Z4486,Z724,Z724⟩,⟨(R u93 Z1529 93),Z6006,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2334 45),Z6696,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3739,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1044 29),(R (R Z4819 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1831,Z6216,Z1831,Z1831⟩,⟨(R u49 Z2577 49),(R Z7187 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z340,(R (R Z4002 u8 8) u72 72),Z340,Z340⟩,⟨(R u29 Z1255 29),Z4992,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2011 103),Z6432,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u49 Z2895 49),Z7507,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z551,Z4196,Z551,Z551⟩,⟨(R u84 Z1447 84),Z5466,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2230,(R Z6568 u64 64),Z2230,Z2230⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7732 u64 64),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u16 Z790 16),Z4567,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1581 93),Z6050,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2394 45),Z6766,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3591,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z925 84),(R (R Z4741 u8 8) u72 72),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1657 u80 80),(R Z6100 u64 64),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2485 u80 80),Z6840,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z163 u8 8),Z3843,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1132,(R (R Z4850 u8 8) u72 72),Z1132,Z1132⟩,⟨Z1860,Z6270,Z1860,Z1860⟩,⟨Z2628,(R Z7264 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z471,(R (R Z4030 u8 8) u72 72),Z471,Z471⟩,⟨Z1348,Z5092,Z1348,Z1348⟩,⟨(R u103 Z2057 103),Z6476,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R Z3023 u60 60),Z7606,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 Z582 16),Z4322,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1485 93),Z5674,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u124 (R u108 Z2288 108) 124),Z6616,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨Z3320,Z7782,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z980,(R (R Z4763 u8 8) u72 72),Z980,Z980⟩,⟨Z1736,Z6146,Z1736,Z1736⟩,⟨(R u113 Z2516 113),(R Z6873 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3878,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1160,(R (R Z4888 u8 8) u72 72),Z1160,Z1160⟩,⟨Z1940,Z6364,Z1940,Z1940⟩,⟨Z2770,Z7341,Z2770,Z2770⟩⟩,⟨⟨Z502,Z4080,Z502,Z502⟩,⟨Z1382,Z5215,Z1382,Z1382⟩,⟨Z2161,Z6504,Z2161,Z2161⟩,⟨(R u124 (R u108 Z3081 108) 124),(R Z7666 u64 64),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4394,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1501 29),Z5982,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2321 109),Z6673,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3373,Z7835,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1030 84),(R (R Z4802 u8 8) u72 72),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u103 Z1796 103),Z6186,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2550 113),Z7087,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z3980 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1201,Z4956,Z1201,Z1201⟩,⟨Z1971,Z6402,Z1971,Z1971⟩,⟨(R u56 Z2841 56),Z7372,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z533,Z4147,Z533,Z533⟩,⟨Z1425,Z5279,Z1425,Z1425⟩,⟨(R Z2210 u44 44),Z6538,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 (R u108 Z3097 108) 124),Z7697,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨(R Z771 u80 80),Z4510,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1553,Z6014,Z1553,Z1553⟩,⟨(R u45 Z2338 45),(R Z6706 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3762,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1077 93),(R (R Z4826 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1842 u44 44),Z6224,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u49 Z2587 49),Z7233,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4007 u8 8) u72 72),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1292 93),Z5006,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2019 103),Z6440,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u113 Z2934 113),Z7523,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z559,Z4206,Z559,Z559⟩,⟨Z1451,Z5521,Z1451,Z1451⟩,⟨(R u108 Z2269 108),Z6580,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3237 u61 61),Z7739,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4599,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1591 93),Z6058,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2411 109),Z6771,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,(R (R Z4746 u8 8) u72 72),Z936,Z936⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6118,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2497 49),(R Z6847 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3850,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1137,(R (R Z4858 u8 8) u72 72),Z1137,Z1137⟩,⟨Z1867,Z6278,Z1867,Z1867⟩,⟨(R u124 (R u84 Z2674 84) 124),(R Z7271 u64 64),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z483,(R (R Z4046 u8 8) u72 72),Z483,Z483⟩,⟨Z1356,Z5115,Z1356,Z1356⟩,⟨Z2083,Z6482,Z2083,Z2083⟩,⟨(R u124 Z3030 124),Z7625,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u108 Z600 108),Z4336,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u93 Z1489 93),Z5742,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2303 45),(R Z6626 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3328,Z7803,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3652,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1018 84),(R (R Z4771 u8 8) u72 72),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1753,Z6154,Z1753,Z1753⟩,⟨(R u113 Z2521 113),(R Z6877 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z256,Z3882,Z256,Z256⟩,⟨Z1170,Z4904,Z1170,Z1170⟩,⟨Z1947,Z6372,Z1947,Z1947⟩,⟨(R (R Z2784 u120 120) u126 126),Z7345,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z507,Z4096,Z507,Z507⟩,⟨Z1396,Z5238,Z1396,Z1396⟩,⟨Z2171,Z6516,Z2171,Z2171⟩,⟨(R u124 Z3085 124),Z7680,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u16 Z682 16),Z4422,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1505 29),Z5989,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2325 109),Z6680,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3403,(R Z7845 u64 64),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3718,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1034 84),(R (R Z4807 u8 8) u72 72),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1818,Z6196,Z1818,Z1818⟩,⟨(R u113 Z2554 113),(R Z7169 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z3990 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u56 Z1216 56),Z4967,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1975,Z6412,Z1975,Z1975⟩,⟨(R u56 Z2847 56),(R Z7387 u64 64),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z539,Z4156,Z539,Z539⟩,⟨(R (R Z1439 u20 20) u60 60),Z5433,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2215,Z6550,Z2215,Z2215⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7706,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z776,Z4528,Z776,Z776⟩,⟨(R u29 Z1557 29),Z6022,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2359 109),Z6748,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3773,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1095,(R (R Z4831 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1848,Z6238,Z1848,Z1848⟩,⟨(R u49 Z2591 49),Z7240,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z406,(R (R Z4012 u8 8) u72 72),Z406,Z406⟩,⟨Z1307,Z5020,Z1307,Z1307⟩,⟨(R u103 Z2024 103),Z6450,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u62 Z2952 62),Z7542,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z563,Z4219,Z563,Z563⟩,⟨(R u124 Z1455 124),Z5532,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6588,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3258,Z7744,Z3258,Z3258⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4656,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1595 93),Z6068,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2421 109),Z6798,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z959 u20 20),(R (R Z4754 u8 8) u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6126,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2508 113),Z6854,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3861,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1145,(R (R Z4863 u8 8) u72 72),Z1145,Z1145⟩,⟨(R u109 Z1906 109),(R Z6292 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2713 113),(R Z7286 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z491,Z4052,Z491,Z491⟩,⟨Z1360,Z5132,Z1360,Z1360⟩,⟨(R u109 Z2122 109),(R Z6489 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3034 124),Z7641,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u108 Z607 108),Z4366,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u93 Z1493 93),Z5962,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2313 109),Z6658,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3339,Z7808,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3671,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1022 84),(R (R Z4775 u8 8) u72 72),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1761,(R Z6168 u64 64),Z1761,Z1761⟩,⟨(R u49 Z2525 49),Z6987,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3886,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1181,Z4910,Z1181,Z1181⟩,⟨Z1957,Z6384,Z1957,Z1957⟩,⟨(R u56 Z2796 56),Z7356,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z511,Z4119,Z511,Z511⟩,⟨Z1409,Z5249,Z1409,Z1409⟩,⟨(R u108 Z2177 108),Z6524,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u124 Z3089 124),(R Z7686 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z719 u80 80),Z4450,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5994,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2330 45),(R Z6685 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3733,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1038 84),(R (R Z4814 u8 8) u72 72),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1824,Z6204,Z1824,Z1824⟩,⟨(R u113 Z2558 113),Z7180,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z3996 u8 8) u72 72),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u84 Z1232 84),Z4979,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u103 Z2007 103),Z6420,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u56 Z2856 56),Z7493,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z545,Z4172,Z545,Z545⟩,⟨(R u124 Z1443 124),Z5443,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u108 Z2220 108),Z6558,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7722 u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u16 Z783 16),Z4553,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u29 Z1567 29),Z6030,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2382,Z6756,Z2382,Z2382⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3797,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1111,(R (R Z4838 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u108 Z1852 108),Z6248,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2605 113),Z7248,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4016 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1321,Z5058,Z1321,Z1321⟩,⟨(R u103 Z2028 103),Z6458,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u124 Z2976 124),Z7552,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z567,Z4231,Z567,Z567⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5597,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6596,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u124 Z3296 124),(R Z7758 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R Z904 u20 20),Z4706,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1637,Z6080,Z1637,Z1637⟩,⟨Z2435,Z6824,Z2435,Z2435⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3585,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z922 84),(R (R Z4738 u8 8) u72 72),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1654,Z6090,Z1654,Z1654⟩,⟨(R u108 Z2472 108),Z6834,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z141,Z3827,Z141,Z141⟩,⟨Z1122,(R (R Z4844 u8 8) u72 72),Z1122,Z1122⟩,⟨Z1857,Z6260,Z1857,Z1857⟩,⟨(R u113 Z2616 113),Z7257,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z459,(R (R Z4026 u8 8) u72 72),Z459,Z459⟩,⟨Z1332,Z5067,Z1332,Z1332⟩,⟨(R u56 Z2044 56),Z6472,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3012,Z7573,Z3012,Z3012⟩⟩,⟨⟨(R u16 Z576 16),Z4314,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1477 29),Z5653,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6610,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z3317,Z7771,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z971 84),(R (R Z4759 u8 8) u72 72),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1730,Z6136,Z1730,Z1730⟩,⟨(R u113 Z2513 113),(R Z6862 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3875,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1154,(R (R Z4875 u8 8) u72 72),Z1154,Z1154⟩,⟨Z1928,Z6358,Z1928,Z1928⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z7331 u64 64),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z499,Z4070,Z499,Z499⟩,⟨Z1375,Z5209,Z1375,Z1375⟩,⟨(R Z2157 u44 44),Z6498,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3051,Z7661,Z3051,Z3051⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4382,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1498 93),Z5976,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2318 109),Z6668,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3357,(R Z7817 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3689,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1027 84),(R (R Z4799 u8 8) u72 72),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1788 u39 39),Z6182,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2531 49),Z7029,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z292,(R (R Z3976 u8 8) u72 72),Z292,Z292⟩,⟨Z1196,Z4927,Z1196,Z1196⟩,⟨Z1967,Z6396,Z1967,Z1967⟩,⟨Z2831,Z7364,Z2831,Z2831⟩⟩,⟨⟨Z522,Z4139,Z522,Z522⟩,⟨Z1414,Z5262,Z1414,Z1414⟩,⟨Z2187,Z6533,Z2187,Z2187⟩,⟨(R u124 (R u108 Z3094 108) 124),Z7692,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨(R u16 Z729 16),Z4487,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1531 93),Z6008,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6698 u64 64),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1051 29),(R (R Z4820 u8 8) u72 72),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1834,Z6218,Z1834,Z1834⟩,⟨(R u49 Z2578 49),Z7207,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4003 u8 8) u72 72),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1281 93),Z5002,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2013 103),Z6434,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2921 113),(R Z7511 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z555,Z4198,Z555,Z555⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5474,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2231,Z6570,Z2231,Z2231⟩,⟨(R (R Z3233 u61 61) u64 64),Z7733,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u16 Z793 16),Z4568,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1582 93),Z6052,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2395 45),Z6768,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3593,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z926,(R (R Z4742 u8 8) u72 72),Z926,Z926⟩,⟨(R Z1658 u80 80),Z6106,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2490 49),Z6842,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3847,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1133,(R (R Z4852 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u108 Z1861 108),Z6272,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7266,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z472,(R (R Z4031 u8 8) u72 72),Z472,Z472⟩,⟨Z1353,Z5093,Z1353,Z1353⟩,⟨(R u103 Z2058 103),Z6478,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u124 Z3026 124),Z7607,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z593,Z4328,Z593,Z593⟩,⟨(R u93 Z1486 93),Z5679,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u108 Z2290 108),Z6618,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨Z3321,Z7785,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z35,Z3647,Z35,Z35⟩,⟨Z988,(R (R Z4767 u8 8) u72 72),Z988,Z988⟩,⟨Z1737,Z6148,Z1737,Z1737⟩,⟨(R u113 Z2517 113),Z6874,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z244,Z3879,Z244,Z244⟩,⟨Z1165,(R (R Z4889 u8 8) u72 72),Z1165,Z1165⟩,⟨Z1943,Z6366,Z1943,Z1943⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7342 u64 64),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z503,Z4084,Z503,Z503⟩,⟨Z1383,Z5216,Z1383,Z1383⟩,⟨(R u108 Z2164 108),Z6510,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u124 Z3082 124),(R Z7677 u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4398,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1502 29),Z5984,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2322 109),Z6674,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3375,(R Z7836 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3712,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1031 84),(R (R Z4803 u8 8) u72 72),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u103 Z1798 103),Z6188,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2551 113),Z7147,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z3982 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1203,Z4957,Z1203,Z1203⟩,⟨Z1972,Z6404,Z1972,Z1972⟩,⟨(R u56 Z2843 56),Z7373,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z534,Z4148,Z534,Z534⟩,⟨(R (R Z1435 u20 20) u60 60),Z5284,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R Z2211 u44 44),Z6540,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z7699,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨(R Z772 u80 80),Z4511,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1554 29),Z6016,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6708 u64 64),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3473⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1082 93),(R (R Z4827 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1845,Z6228,Z1845,Z1845⟩,⟨(R u49 Z2588 49),(R Z7237 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4008 u8 8) u72 72),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1293 93),Z5011,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2021 103),Z6444,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u113 Z2939 113),Z7531,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z560,Z4207,Z560,Z560⟩,⟨(R u124 Z1452 124),Z5522,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u108 Z2270 108),Z6582,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3242,(R Z7740 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4600,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1592 93),Z6060,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2412 109),Z6773,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z954,(R (R Z4750 u8 8) u72 72),Z954,Z954⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6120,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2505 49),Z6848,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3854,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1140,(R (R Z4859 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u45 Z1879 45),Z6280,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2681,Z7278,Z2681,Z2681⟩⟩,⟨⟨Z486,(R (R Z4047 u8 8) u72 72),Z486,Z486⟩,⟨Z1357,Z5116,Z1357,Z1357⟩,⟨(R u45 Z2084 45),Z6484,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3031 124),(R Z7629 u64 64),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u108 Z601 108),Z4342,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u93 Z1490 93),Z5954,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2305 45),(R Z6628 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3333,Z7805,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3653,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1019 84),(R (R Z4772 u8 8) u72 72),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1756,Z6156,Z1756,Z1756⟩,⟨Z2522,(R Z6880 u64 64),Z2522,Z2522⟩⟩,⟨⟨Z267,Z3883,Z267,Z267⟩,⟨Z1172,Z4906,Z1172,Z1172⟩,⟨Z1948,Z6378,Z1948,Z1948⟩,⟨(R Z2785 u126 126),(R Z7352 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z508,Z4099,Z508,Z508⟩,⟨Z1406,Z5241,Z1406,Z1406⟩,⟨(R u108 Z2173 108),Z6520,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u124 (R u108 Z3086 108) 124),(R Z7681 u64 64),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z696,Z4432,Z696,Z696⟩,⟨(R u29 Z1506 29),Z5990,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2326 109),Z6681,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3417,Z7846,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1035 84),(R (R Z4808 u8 8) u72 72),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1819,Z6198,Z1819,Z1819⟩,⟨(R u113 Z2555 113),Z7177,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z300,(R (R Z3991 u8 8) u72 72),Z300,Z300⟩,⟨(R (R Z1222 u8 8) u20 20),Z4968,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z1976,Z6414,Z1976,Z1976⟩,⟨(R u56 Z2850 56),Z7390,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z541,Z4164,Z541,Z541⟩,⟨Z1440,Z5434,Z1440,Z1440⟩,⟨(R u108 Z2217 108),Z6552,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7707,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 Z778 16),Z4531,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u29 Z1564 29),Z6024,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2360 109),Z6753,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3774,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1101,(R (R Z4832 u8 8) u72 72),Z1101,Z1101⟩,⟨(R u108 Z1849 108),Z6242,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2602 113),Z7242,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4013 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1309,Z5022,Z1309,Z1309⟩,⟨(R u103 Z2025 103),Z6452,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u62 Z2953 62),Z7543,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z564,Z4220,Z564,Z564⟩,⟨(R u84 Z1456 84),Z5591,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u108 Z2275 108),Z6590,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3260,Z7746,Z3260,Z3260⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4675,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1606,Z6070,Z1606,Z1606⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6801,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z960 u20 20),(R (R Z4755 u8 8) u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6128,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2509 113),(R Z6855 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3866,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1146,(R (R Z4867 u8 8) u72 72),Z1146,Z1146⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6350,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2720 113),(R Z7289 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z492,Z4055,Z492,Z492⟩,⟨Z1362,Z5138,Z1362,Z1362⟩,⟨(R u109 Z2128 109),(R Z6490 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3035 124),(R Z7642 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u108 Z611 108),Z4370,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u93 Z1494 93),Z5964,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2314 109),Z6660,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3351,Z7809,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3672,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1023 84),(R (R Z4777 u8 8) u72 72),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1762,Z6170,Z1762,Z1762⟩,⟨(R u49 Z2526 49),Z7001,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z281,Z3922,Z281,Z281⟩,⟨Z1184,Z4911,Z1184,Z1184⟩,⟨Z1961,Z6386,Z1961,Z1961⟩,⟨(R u103 Z2827 103),Z7357,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z512,Z4123,Z512,Z512⟩,⟨Z1410,Z5252,Z1410,Z1410⟩,⟨(R u108 Z2178 108),Z6528,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 (R u108 Z3090 108) 124),(R Z7687 u64 64),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨(R Z720 u80 80),Z4466,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5996,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2331 45),(R Z6688 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3735,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1039 84),(R (R Z4815 u8 8) u72 72),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1825,Z6210,Z1825,Z1825⟩,⟨Z2574,Z7182,Z2574,Z2574⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z3998 u8 8) u72 72),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u84 Z1238 84),Z4980,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u103 Z2008 103),Z6426,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u56 Z2859 56),Z7496,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z546,Z4187,Z546,Z546⟩,⟨(R u84 Z1444 84),Z5448,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u108 Z2223 108),Z6560,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7725,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u16 Z784 16),Z4554,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 Z1568 29),Z6034,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2383 45),Z6758,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3799,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1114,(R (R Z4839 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u108 Z1853 108),Z6252,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2612 113),Z7249,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4022 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1322,Z5060,Z1322,Z1322⟩,⟨(R u103 Z2029 103),Z6460,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u124 Z2987 124),Z7558,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z568,Z4234,Z568,Z568⟩,⟨(R u29 Z1469 29),Z5601,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u108 Z2281 108),(R Z6598 u64 64),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u124 Z3297 124),Z7760,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4733 u8 8) u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1641,Z6082,Z1641,Z1641⟩,⟨(R u16 Z2444 16),Z6829,(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3586,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z923 84),(R (R Z4739 u8 8) u72 72),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1655 u80 80),Z6092,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u108 Z2473 108),(R Z6838 u64 64),(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨Z150,Z3829,Z150,Z150⟩,⟨Z1124,(R (R Z4848 u8 8) u72 72),Z1124,Z1124⟩,⟨(R u108 Z1858 108),Z6262,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2617 113),Z7259,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z460,(R (R Z4027 u8 8) u72 72),Z460,Z460⟩,⟨Z1341,Z5072,Z1341,Z1341⟩,⟨(R u56 Z2047 56),Z6473,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3018,Z7576,Z3018,Z3018⟩⟩,⟨⟨(R u16 Z577 16),Z4316,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5666,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u108 Z2286 108),Z6612,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3318,Z7774,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z972 84),(R (R Z4761 u8 8) u72 72),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1734,Z6138,Z1734,Z1734⟩,⟨(R u113 Z2514 113),Z6869,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3876,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1155,(R (R Z4883 u8 8) u72 72),Z1155,Z1155⟩,⟨Z1936,Z6360,Z1936,Z1936⟩,⟨(R u56 Z2750 56),Z7332,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z500,Z4071,Z500,Z500⟩,⟨Z1380,Z5211,Z1380,Z1380⟩,⟨(R Z2158 u44 44),Z6500,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 Z3079 124),Z7662,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4384,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1499 93),Z5978,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2319 109),(R Z6670 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3359,Z7833,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3707,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1028 84),(R (R Z4800 u8 8) u72 72),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1789,Z6184,Z1789,Z1789⟩,⟨(R u49 Z2532 49),(R Z7030 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z293,(R (R Z3978 u8 8) u72 72),Z293,Z293⟩,⟨Z1198,Z4954,Z1198,Z1198⟩,⟨Z1968,(R Z6398 u64 64),Z1968,Z1968⟩,⟨(R u103 Z2833 103),(R Z7369 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z524,Z4143,Z524,Z524⟩,⟨Z1416,Z5267,Z1416,Z1416⟩,⟨Z2189,Z6534,Z2189,Z2189⟩,⟨(R u124 (R u108 Z3095 108) 124),Z7695,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨Z750,Z4492,Z750,Z750⟩,⟨(R u93 Z1532 93),Z6010,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2336 45),(R Z6700 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3758,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1070 93),(R (R Z4821 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1837,Z6220,Z1837,Z1837⟩,⟨(R u49 Z2579 49),Z7210,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4004 u8 8) u72 72),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1286 93),Z5003,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2015 103),Z6436,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u113 Z2927 113),Z7514,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z556,Z4202,Z556,Z556⟩,⟨(R u124 Z1449 124),Z5476,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2235,Z6572,Z2235,Z2235⟩,⟨(R (R Z3234 u61 61) u64 64),Z7735,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u16 Z796 16),Z4587,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1583 93),Z6054,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2398 45),Z6769,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3594,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z927,(R (R Z4744 u8 8) u72 72),Z927,Z927⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6108,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2492 49),Z6843,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3848,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1134,(R (R Z4853 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u108 Z1862 108),Z6274,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z7267,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z475,(R (R Z4032 u8 8) u72 72),Z475,Z475⟩,⟨Z1354,Z5097,Z1354,Z1354⟩,⟨(R u103 Z2061 103),Z6480,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u124 Z3028 124),(R Z7611 u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z594,Z4332,Z594,Z594⟩,⟨(R u93 Z1487 93),Z5711,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2299 45),Z6620,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3325,(R Z7786 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1016 84),(R (R Z4769 u8 8) u72 72),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1749,Z6150,Z1749,Z1749⟩,⟨(R u113 Z2518 113),Z6875,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z247,Z3880,Z247,Z247⟩,⟨Z1167,(R (R Z4893 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1945,Z6368,Z1945,Z1945⟩,⟨(R (R Z2782 u120 120) u126 126),Z7343,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z504,Z4087,Z504,Z504⟩,⟨Z1386,Z5217,Z1386,Z1386⟩,⟨(R u108 Z2166 108),Z6512,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u124 Z3083 124),Z7678,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4402,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1503 29),Z5986,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2323 109),Z6676,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3382,(R Z7839 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3715,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1032 84),(R (R Z4804 u8 8) u72 72),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u103 Z1808 103),Z6192,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2552 113),Z7158,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z3983 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u56 Z1205 56),Z4961,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1973,Z6408,Z1973,Z1973⟩,⟨(R u56 Z2844 56),(R Z7376 u64 64),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z536,Z4151,Z536,Z536⟩,⟨(R (R Z1437 u20 20) u60 60),Z5302,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R Z2212 u44 44),Z6546,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3100 124),Z7700,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z773 u80 80),Z4516,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1555 29),Z6018,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2356 109),(R Z6712 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3765,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1083 93),(R (R Z4828 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u108 Z1846 108),(R Z6230 u64 64),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2589 49),Z7238,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4010 u8 8) u72 72),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1299 93),Z5012,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2022 103),(R Z6446 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2942,Z7540,Z2942,Z2942⟩⟩,⟨⟨Z561,Z4211,Z561,Z561⟩,⟨(R u84 Z1453 84),Z5523,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6584,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3245,Z7742,Z3245,Z3245⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4603,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1593 93),Z6062,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6774,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z957 u20 20),(R (R Z4751 u8 8) u72 72),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6122,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2506 113),Z6850,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3855,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1142,(R (R Z4861 u8 8) u72 72),Z1142,Z1142⟩,⟨(R u45 Z1880 45),Z6284,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2682 49),Z7284,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z488,(R (R Z4048 u8 8) u72 72),Z488,Z488⟩,⟨Z1358,Z5117,Z1358,Z1358⟩,⟨(R u109 Z2110 109),Z6486,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3032 124),Z7638,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z605,Z4346,Z605,Z605⟩,⟨(R u93 Z1491 93),Z5958,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2306 45),Z6654,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3335,Z7806,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3654,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1020 84),(R (R Z4773 u8 8) u72 72),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1759,Z6160,Z1759,Z1759⟩,⟨(R u49 Z2523 49),Z6909,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3884,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1175,Z4907,Z1175,Z1175⟩,⟨Z1950,Z6380,Z1950,Z1950⟩,⟨(R (R Z2786 u120 120) u126 126),Z7353,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z509,Z4104,Z509,Z509⟩,⟨Z1407,Z5247,Z1407,Z1407⟩,⟨(R u108 Z2175 108),Z6521,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u124 Z3087 124),Z7682,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z715,Z4444,Z715,Z715⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5992,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2328 109),Z6682,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3422,(R Z7848 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z87,Z3722,Z87,Z87⟩,⟨(R u84 Z1036 84),(R (R Z4812 u8 8) u72 72),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1821,Z6200,Z1821,Z1821⟩,⟨(R u113 Z2556 113),Z7178,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z314,(R (R Z3992 u8 8) u72 72),Z314,Z314⟩,⟨(R u84 Z1228 84),Z4969,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u103 Z2004 103),Z6416,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u56 Z2852 56),(R Z7391 u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z543,Z4167,Z543,Z543⟩,⟨(R u84 Z1441 84),Z5436,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u108 Z2218 108),Z6554,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7709,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u16 Z780 16),Z4535,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1565 29),(R Z6026 u64 64),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2362 109),Z6754,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3793,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1107,(R (R Z4833 u8 8) u72 72),Z1107,Z1107⟩,⟨Z1850,Z6244,Z1850,Z1850⟩,⟨(R u113 Z2603 113),Z7243,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z429,(R (R Z4014 u8 8) u72 72),Z429,Z429⟩,⟨Z1311,Z5041,Z1311,Z1311⟩,⟨(R u103 Z2026 103),Z6454,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u62 Z2965 62),Z7544,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z565,Z4227,Z565,Z565⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5592,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6592,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3261,(R Z7747 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z883,Z4691,Z883,Z883⟩,⟨(R u16 Z1623 16),Z6072,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6809,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3633,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z967 84),(R (R Z4756 u8 8) u72 72),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1712,Z6130,Z1712,Z1712⟩,⟨(R u113 Z2510 113),Z6857,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z194,Z3868,Z194,Z194⟩,⟨Z1148,(R (R Z4869 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1924,Z6352,Z1924,Z1924⟩,⟨Z2731,Z7312,Z2731,Z2731⟩⟩,⟨⟨Z496,Z4056,Z496,Z496⟩,⟨Z1368,Z5141,Z1368,Z1368⟩,⟨Z2133,(R Z6492 u64 64),Z2133,Z2133⟩,⟨Z3037,Z7644,Z3037,Z3037⟩⟩,⟨⟨(R Z612 u80 80),Z4374,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1495 93),Z5966,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2315 109),Z6662,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3352,Z7810,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3674,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1024 84),(R (R Z4778 u8 8) u72 72),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1763,Z6172,Z1763,Z1763⟩,⟨(R u49 Z2528 49),Z7011,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z282,(R (R Z3973 u8 8) u72 72),Z282,Z282⟩,⟨Z1190,Z4922,Z1190,Z1190⟩,⟨Z1962,Z6388,Z1962,Z1962⟩,⟨Z2828,Z7358,Z2828,Z2828⟩⟩,⟨⟨Z513,Z4124,Z513,Z513⟩,⟨Z1411,Z5258,Z1411,Z1411⟩,⟨Z2179,(R Z6529 u64 64),Z2179,Z2179⟩,⟨(R u124 Z3091 124),Z7688,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z721 u80 80),Z4471,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1527 93),Z5998,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6692,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3737,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1040 84),(R (R Z4816 u8 8) u72 72),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1828,Z6212,Z1828,Z1828⟩,⟨Z2575,Z7183,Z2575,Z2575⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R (R Z3999 u8 8) u72 72),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R (R Z1251 u72 72) u120 120),Z4981,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u103 Z2009 103),Z6428,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R (R u56 Z2864 56) u64 64),Z7501,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z548,Z4188,Z548,Z548⟩,⟨Z1445,Z5455,Z1445,Z1445⟩,⟨(R u108 Z2224 108),Z6564,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7726 u64 64),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u16 Z787 16),Z4555,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1569 29),Z6038,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2385 45),Z6759,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3800,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1116,(R (R Z4840 u8 8) u72 72),Z1116,Z1116⟩,⟨Z1854,Z6254,Z1854,Z1854⟩,⟨(R u113 Z2613 113),Z7251,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4023 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1323,Z5061,Z1323,Z1323⟩,⟨Z2030,Z6462,Z2030,Z2030⟩,⟨(R u124 Z2988 124),Z7559,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u16 Z570 16),Z4236,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1473 29),Z5608,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u124 (R u108 Z2282 108) 124),(R Z6600 u64 64),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z3300,Z7761,Z3300,Z3300⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4734 u8 8) u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1643,Z6084,Z1643,Z1643⟩,⟨(R (R Z2456 u44 44) u64 64),Z6830,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3589,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z924 84),(R (R Z4740 u8 8) u72 72),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1656 u80 80),(R Z6098 u64 64),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u108 Z2478 108),Z6839,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z3830,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1127,(R (R Z4849 u8 8) u72 72),Z1127,Z1127⟩,⟨(R u108 Z1859 108),Z6264,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2626,Z7260,Z2626,Z2626⟩⟩,⟨⟨Z466,(R (R Z4028 u8 8) u72 72),Z466,Z466⟩,⟨Z1347,Z5089,Z1347,Z1347⟩,⟨(R (R Z2052 u8 8) u39 39),Z6474,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z3019,(R Z7577 u64 64),Z3019,Z3019⟩⟩,⟨⟨Z579,Z4318,Z579,Z579⟩,⟨(R u93 Z1484 93),Z5671,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 (R u108 Z2287 108) 124),Z6614,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨Z3319,(R Z7775 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z979,(R (R Z4762 u8 8) u72 72),Z979,Z979⟩,⟨Z1735,Z6140,Z1735,Z1735⟩,⟨(R u113 Z2515 113),Z6872,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3877,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1158,(R (R Z4884 u8 8) u72 72),Z1158,Z1158⟩,⟨Z1937,Z6362,Z1937,Z1937⟩,⟨(R u62 Z2754 62),Z7338,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z501,Z4075,Z501,Z501⟩,⟨Z1381,Z5213,Z1381,Z1381⟩,⟨(R Z2159 u44 44),Z6502,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z3080 124),Z7663,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4388,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1500,Z5980,Z1500,Z1500⟩,⟨(R u109 Z2320 109),(R Z6672 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3372,Z7834,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3708,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1029 84),(R (R Z4801 u8 8) u72 72),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1791 u39 39),Z6185,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2549 113),(R Z7067 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z3979 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1200,Z4955,Z1200,Z1200⟩,⟨Z1969,(R Z6400 u64 64),Z1969,Z1969⟩,⟨(R Z2835 u120 120),Z7371,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z531,Z4144,Z531,Z531⟩,⟨Z1419,Z5278,Z1419,Z1419⟩,⟨Z2209,Z6536,Z2209,Z2209⟩,⟨(R u124 Z3096 124),(R Z7696 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z767,Z4494,Z767,Z767⟩,⟨(R u93 Z1534 93),Z6012,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6704,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3759,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1076 93),(R (R Z4825 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1840 u44 44),Z6222,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2586 49),Z7227,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z343,(R (R Z4006 u8 8) u72 72),Z343,Z343⟩,⟨(R u93 Z1287 93),Z5005,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2016 103),Z6438,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2933 113),Z7517,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z557,Z4203,Z557,Z557⟩,⟨(R u84 Z1450 84),Z5514,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2241,Z6578,Z2241,Z2241⟩,⟨(R (R Z3235 u61 61) u64 64),Z7736,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4588,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u93 Z1590 93),Z6056,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6770,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3596,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z934,(R (R Z4745 u8 8) u72 72),Z934,Z934⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6114,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2496 49),Z6846,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3849,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1135,(R (R Z4854 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u108 Z1864 108),Z6276,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z7269,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z478,(R (R Z4045 u8 8) u72 72),Z478,Z478⟩,⟨Z1355,Z5103,Z1355,Z1355⟩,⟨(R (R Z2082 u72 72) u120 120),Z6481,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u124 Z3029 124),Z7618,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u108 Z595 108),Z4334,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u93 Z1488 93),Z5716,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2301 45),Z6624,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3326,Z7789,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1017 84),(R (R Z4770 u8 8) u72 72),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1751,Z6152,Z1751,Z1751⟩,⟨(R u113 Z2519 113),Z6876,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z255,Z3881,Z255,Z255⟩,⟨Z1169,(R (R Z4897 u8 8) u72 72),Z1169,Z1169⟩,⟨Z1946,Z6370,Z1946,Z1946⟩,⟨(R Z2783 u120 120),Z7344,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z506,Z4088,Z506,Z506⟩,⟨Z1394,Z5235,Z1394,Z1394⟩,⟨Z2170,Z6514,Z2170,Z2170⟩,⟨(R u124 (R u108 Z3084 108) 124),Z7679,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨Z671,Z4418,Z671,Z671⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5988,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2324 109),Z6678,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3385,Z7844,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1033 84),(R (R Z4806 u8 8) u72 72),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1815,Z6194,Z1815,Z1815⟩,⟨(R u113 Z2553 113),Z7165,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z298,(R (R Z3984 u8 8) u72 72),Z298,Z298⟩,⟨(R u56 Z1210 56),Z4966,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1974,Z6410,Z1974,Z1974⟩,⟨(R u56 Z2846 56),Z7383,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z537,Z4155,Z537,Z537⟩,⟨(R (R Z1438 u20 20) u60 60),Z5418,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R Z2213 u44 44),Z6548,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7704 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z774 u80 80),Z4520,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1556 29),Z6020,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2357 109),Z6743,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3767,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1091,(R (R Z4829 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1847,(R Z6232 u64 64),Z1847,Z1847⟩,⟨(R u49 Z2590 49),Z7239,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4011 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1304,Z5014,Z1304,Z1304⟩,⟨(R u103 Z2023 103),(R Z6448 u64 64),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2946,Z7541,Z2946,Z2946⟩⟩,⟨⟨Z562,Z4212,Z562,Z562⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5526,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u108 Z2272 108),Z6586,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3246,Z7743,Z3246,Z3246⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4619,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1594 93),Z6066,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2420 109),(R Z6778 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z958 u20 20),(R (R Z4753 u8 8) u72 72),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6124,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2507 113),Z6851,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3857,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1143,(R (R Z4862 u8 8) u72 72),Z1143,Z1143⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6288,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2708 113),Z7285,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z489,Z4051,Z489,Z489⟩,⟨Z1359,Z5128,Z1359,Z1359⟩,⟨(R u109 Z2121 109),Z6488,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3033 124),Z7640,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u108 Z606 108),Z4350,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u93 Z1492 93),Z5960,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6656,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3337,(R Z7807 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3656,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1021 84),(R (R Z4774 u8 8) u72 72),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1760,Z6164,Z1760,Z1760⟩,⟨(R u49 Z2524 49),Z6951,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3885,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1180,Z4908,Z1180,Z1180⟩,⟨Z1951,Z6382,Z1951,Z1951⟩,⟨Z2787,Z7354,Z2787,Z2787⟩⟩,⟨⟨Z510,Z4118,Z510,Z510⟩,⟨Z1408,Z5248,Z1408,Z1408⟩,⟨(R u108 Z2176 108),Z6522,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 (R u108 Z3088 108) 124),(R Z7684 u64 64),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨(R Z718 u80 80),Z4447,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1508 29),Z5993,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2329,Z6684,Z2329,Z2329⟩,Z3427⟩⟩,⟨⟨⟨Z88,Z3724,Z88,Z88⟩,⟨(R u84 Z1037 84),(R (R Z4813 u8 8) u72 72),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1822,Z6202,Z1822,Z1822⟩,⟨(R u113 Z2557 113),Z7179,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z3994 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1229,Z4972,Z1229,Z1229⟩,⟨(R u103 Z2006 103),Z6418,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u56 Z2853 56),(R Z7397 u64 64),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z544,Z4168,Z544,Z544⟩,⟨Z1442,Z5438,Z1442,Z1442⟩,⟨(R u108 Z2219 108),Z6556,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7711 u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u16 Z781 16),Z4536,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u29 Z1566 29),(R Z6028 u64 64),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2364 109),Z6755,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3794,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1108,(R (R Z4837 u8 8) u72 72),Z1108,Z1108⟩,⟨Z1851,Z6246,Z1851,Z1851⟩,⟨(R u113 Z2604 113),(R Z7247 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4015 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1316,Z5046,Z1316,Z1316⟩,⟨(R u103 Z2027 103),Z6456,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2970 u60 60),(R Z7545 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 Z566 16),Z4228,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u124 Z1458 124),Z5593,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6594,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨Z3263,Z7754,Z3263,Z3263⟩⟩,⟨⟨Z901,Z4692,Z901,Z901⟩,⟨(R Z1628 u64 64),Z6078,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 Z2424 109),Z6813,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3635,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z968 84),(R (R Z4757 u8 8) u72 72),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1723,Z6132,Z1723,Z1723⟩,⟨(R u113 Z2511 113),Z6858,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3873,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1149,(R (R Z4870 u8 8) u72 72),Z1149,Z1149⟩,⟨Z1925,Z6354,Z1925,Z1925⟩,⟨Z2734,Z7320,Z2734,Z2734⟩⟩,⟨⟨Z497,Z4062,Z497,Z497⟩,⟨Z1369,Z5142,Z1369,Z1369⟩,⟨Z2136,Z6494,Z2136,Z2136⟩,⟨Z3038,(R Z7651 u64 64),Z3038,Z3038⟩⟩,⟨⟨Z618,Z4378,Z618,Z618⟩,⟨(R u93 Z1496 93),Z5968,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2316 109),Z6664,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3353,(R Z7811 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3675,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1025 84),(R (R Z4779 u8 8) u72 72),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1765,Z6178,Z1765,Z1765⟩,⟨(R u49 Z2529 49),Z7012,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z290,(R (R Z3974 u8 8) u72 72),Z290,Z290⟩,⟨Z1193,Z4924,Z1193,Z1193⟩,⟨Z1963,Z6390,Z1963,Z1963⟩,⟨(R u103 Z2829 103),(R Z7361 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z518,Z4132,Z518,Z518⟩,⟨Z1412,Z5259,Z1412,Z1412⟩,⟨Z2180,(R Z6530 u64 64),Z2180,Z2180⟩,⟨(R u124 (R u108 Z3092 108) 124),Z7689,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨Z722,Z4476,Z722,Z722⟩,⟨(R u93 Z1528 93),Z6000,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2333 45),Z6694,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3738,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1041 84),(R (R Z4817 u8 8) u72 72),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1830,Z6214,Z1830,Z1830⟩,⟨(R u49 Z2576 49),Z7185,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z326 u39 39),(R (R Z4000 u8 8) u72 72),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1254,Z4991,Z1254,Z1254⟩,⟨(R u103 Z2010 103),Z6430,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R (R u56 Z2866 56) u64 64),Z7504,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z550,Z4194,Z550,Z550⟩,⟨(R u124 Z1446 124),Z5464,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u108 Z2225 108),(R Z6566 u64 64),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3211,(R Z7729 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u16 Z789 16),Z4556,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1580 93),Z6046,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2386 45),(R Z6763 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1117,(R (R Z4842 u8 8) u72 72),Z1117,Z1117⟩,⟨(R u108 Z1855 108),Z6256,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2614 113),Z7252,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4024 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1327,Z5062,Z1327,Z1327⟩,⟨Z2041,Z6464,Z2041,Z2041⟩,⟨(R Z2997 u126 126),(R Z7560 u64 64),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u16 Z571 16),Z4250,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1474 29),Z5633,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u108 Z2283 108),Z6606,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R u124 Z3309 124),(R Z7762 u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4736 u8 8) u72 72),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1647,Z6086,Z1647,Z1647⟩,⟨(R u108 Z2466 108),Z6831,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3581⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38281 ok38281)
