import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s14244 : Store4 := (node (node (node (node (node (lf 57349) (lf 9076653869361651925158) (lf 15906480301) (lf 138552156323916)) (node (lf 13624254603) (lf 98530627489893313900199942) (lf 974965) (lf 1130533258775068692)) (node (lf 10478164998020038606860) (lf 7852433429) (lf 3244337) (lf 9002947946860493013028)) (node (lf 130303739076749) (lf 1925349) (lf 17046683676) (lf 130303739076749))) (node (node (lf 1409392645) (lf 1564861) (lf 17248936173) (lf 139654889193596)) (node (lf 1216014783430647814) (lf 57729259986953) (lf 141304224719037) (lf 1130538757541249062)) (node (lf 99517145063557) (lf 135804116066455) (lf 3244369) (lf 99517145063557)) (node (lf 131403384938639) (lf 1941733) (lf 11543511084) (lf 131403384938639))) (node (node (lf 4764803079) (lf 8389107765) (lf 2007157) (lf 7379517380278345973806)) (node (lf 12147925125) (lf 13758980235) (lf 17249059068) (lf 1130533264412213352)) (node (lf 127005875364007) (lf 1810635) (lf 3342703) (lf 127005875364007)) (node (lf 8929043885775664726162) (lf 15638257863) (lf 12080234548) (lf 8929043885775664726162))) (node (node (lf 13356032135) (lf 17114325175) (lf 8523800663) (lf 1130538755527983112)) (node (lf 14429642899) (lf 61028331806735) (lf 3277077) (lf 7674584201973245181964)) (node (lf 828755251310133384) (lf 6241755165) (lf 12214362166) (lf 828755251310133384)) (node (lf 9002857884217955877012) (lf 15906726091) (lf 639040) (lf 9002857884217955877012)))) (node (node (node (lf 77978150488493595035746308) (lf 9076653868811560468630) (lf 1957999) (lf 786510)) (node (lf 1155085) (lf 118210990497927) (lf 958569) (lf 1130512368188047382)) (node (lf 122058542596238) (lf 16443482325) (lf 3506491) (lf 9076861025044543668262)) (node (lf 1062952877763674252) (lf 1892515) (lf 13423149128) (lf 1062952877763674252))) (node (node (lf 11074084997) (lf 1564851) (lf 17248919761) (lf 954875276826345500)) (node (lf 1204243) (lf 7047028745) (lf 9445872513899808129212) (lf 1130533261190987832)) (node (lf 8412490009117514285188) (lf 1108003719927611542) (lf 3408225) (lf 8412490009117514285188)) (node (lf 1071961176664260750) (lf 1876133) (lf 109962840309806) (lf 1071961176664260750))) (node (node (lf 2617434119) (lf 12685058221) (lf 68727329169461) (lf 900815588220796974)) (node (lf 1252047976952643590) (lf 59928820162573) (lf 3293443) (lf 1130534364192292972)) (node (lf 8486322021408760414342) (lf 2056415) (lf 3219847) (lf 8486322021408760414342)) (node (lf 64325255864341) (lf 16040911015) (lf 138550545711156) (lf 64325255864341))) (node (node (lf 1188989884648439812) (lf 1441187619047702584) (lf 140204310421687) (lf 1130512367516958732)) (node (lf 1237141) (lf 53331750412365) (lf 3391773) (lf 7674521155976508391444)) (node (lf 11745468587) (lf 16980353229) (lf 11543085084) (lf 11745468587)) (node (lf 65424767508519) (lf 1941613) (lf 16912449600) (lf 65424767508519)))) (node (node (node (lf 1138823) (lf 4362543157) (lf 17114718443) (lf 14227865684)) (node (lf 112159649513604) (lf 1035945575462789254) (lf 1024123) (lf 1130517866685792292)) (node (lf 1368227) (lf 1761367) (lf 3522881) (lf 9076861061328427384936)) (node (lf 3154468903) (lf 7315726437) (lf 95669054717996) (lf 3154468903))) (node (node (lf 1155205) (lf 2056371) (lf 140753462198480) (lf 900815594260594734)) (node (lf 945853788350218387) (lf 128107132035271) (lf 14093884496544365527102) (lf 1130531063107223622)) (node (lf 10847144912193109418018) (lf 6510272585) (lf 3178857) (lf 10847144912193109418018)) (node (lf 20401618988) (lf 7047274535) (lf 117659421818926) (lf 20401618988))) (node (node (lf 10134560903) (lf 1564735) (lf 139104664461493) (lf 1130485978969063432)) (node (lf 14429642899) (lf 15906513101) (lf 3178761) (lf 1130538762238869612)) (node (lf 128104447402149) (lf 1126021967398977738) (lf 3506557) (lf 128104447402149)) (node (lf 103916265447589) (lf 9076870068535266164902) (lf 12214452278) (lf 103916265447589))) (node (node (lf 13490004103) (lf 14295834757) (lf 135805189939383) (lf 1130538755796418572)) (node (lf 12416376969) (lf 14027423944) (lf 3195173) (lf 7674584207470803320854)) (node (lf 15772016811) (lf 8523604047) (lf 524316) (lf 15772016811)) (node (lf 65424633159703) (lf 15906726061) (lf 116561655005256) (lf 65424633159703)))) (node (node (node (lf 1089541) (lf 12416622761) (lf 17114718383) (lf 138552827412566)) (node (lf 1171471) (lf 57729796874311) (lf 2056435) (lf 1130531060959739942)) (node (lf 10773132750418740527108) (lf 65426780905495) (lf 3293511) (lf 10773132750418740527108)) (node (lf 7449468943) (lf 16443580645) (lf 112161729380396) (lf 7449468943))) (node (node (lf 1105927) (lf 4362575917) (lf 16443662515) (lf 1135017068535447624)) (node (lf 10182981059645083369476) (lf 15638012041) (lf 9445881521099733975230) (lf 1130538759688732742)) (node (lf 100617059377319) (lf 794697) (lf 3342697) (lf 100617059377319)) (node (lf 12148170899) (lf 7986798631) (lf 100067638165556) (lf 12148170899))) (node (node (lf 11208351879) (lf 8523341879) (lf 1135041812513849524) (lf 1130517864806744072)) (node (lf 12282159239) (lf 44535523139655) (lf 3326217) (lf 7674512142180183867400)) (node (lf 101716168319113) (lf 6510321693) (lf 3506559) (lf 101716168319113)) (node (lf 6936804533563976614036) (lf 15638257833) (lf 138550679928886) (lf 6936804533563976614036))) (node (node (lf 900812293645844612) (lf 125358017413252) (lf 1112522164304265398) (lf 1130494775867523092)) (node (lf 1515657) (lf 16309215443) (lf 3260711) (lf 7674737337554715590692)) (node (lf 3020201997) (lf 1585320401457348688) (lf 14227767324) (lf 3020201997)) (node (lf 135802102669479) (lf 16980484325) (lf 13690847308) (lf 135802102669479))))) (node (node (node (node (lf 155653) (lf 9076653869361651925142) (lf 139104127590605) (lf 139651667968076)) (node (lf 11476787339) (lf 98531217785703672605851654) (lf 974953) (lf 1130534358286712852)) (node (lf 1237135) (lf 64327672045589) (lf 3309873) (lf 9076734923155465437220)) (node (lf 846771849111306380) (lf 1990885) (lf 11544100908) (lf 846771849111306380))) (node (node (lf 2483134469) (lf 1548467) (lf 17248936169) (lf 109962437656604)) (node (lf 11745222795) (lf 7047094345) (lf 9445872513900345131228) (lf 1130512370469748792)) (node (lf 99517413499013) (lf 1108007568553951430) (lf 3490139) (lf 99517413499013)) (node (lf 855780147877691534) (lf 15906676901) (lf 139649520484396) (lf 855780147877691534))) (node (node (lf 1543626759) (lf 4094009373) (lf 8389566549) (lf 7896026214343152943150)) (node (lf 14295408773) (lf 15772246155) (lf 3162371) (lf 1130534363923857512)) (node (lf 6715398561535624495238) (lf 2056413) (lf 3252619) (lf 6715398561535624495238)) (node (lf 1482805) (lf 15638257831) (lf 116560312827956) (lf 1482805))) (node (node (lf 1122313) (lf 1564847) (lf 8523800631) (lf 1130484879725854732)) (node (lf 12282159239) (lf 61028197523471) (lf 3162391) (lf 9076861010750892507148)) (node (lf 1044928033423917192) (lf 8389369885) (lf 13423108168) (lf 1044928033423917192)) (node (lf 9002857885867424645268) (lf 16040943819) (lf 14227767360) (lf 9002857885867424645268)))) (node (node (node (lf 1106053) (lf 1515577) (lf 69826438094895) (lf 16912449614)) (node (lf 42334217805837) (lf 126458200129735) (lf 7852597305) (lf 1130531059885998102)) (node (lf 303139) (lf 14832803989) (lf 3350935) (lf 9076861034940148318264)) (node (lf 8707709974640019669132) (lf 1990891) (lf 14228455508) (lf 8707709974640019669132))) (node (node (lf 1122437) (lf 1564843) (lf 17248886993) (lf 1135019264605519900)) (node (lf 1543675923) (lf 14027399367) (lf 9335178535360133824700) (lf 1130534360702631992)) (node (lf 8412526037914533249156) (lf 1108007568553853078) (lf 3490145) (lf 8412526037914533249156)) (node (lf 1071961176664227982) (lf 1892455) (lf 112161863598126) (lf 1071961176664227982))) (node (node (lf 4764917767) (lf 16980091061) (lf 139104664576213) (lf 1135006070465888308)) (node (lf 10256777044238822162438) (lf 14027432139) (lf 3514795) (lf 1130537662727225452)) (node (lf 8486322024707295297670) (lf 1728715) (lf 3375485) (lf 8486322024707295297670)) (node (lf 64324987297813) (lf 16577781959) (lf 139650057355316) (lf 64324987297813))) (node (node (lf 1188989884648439812) (lf 581699) (lf 140204310323415) (lf 1130531059214909452)) (node (lf 12416376981) (lf 53331750412361) (lf 3440925) (lf 7674584206371291693076)) (node (lf 11611234443) (lf 6510338127) (lf 11677319196) (lf 11611234443)) (node (lf 65424767508503) (lf 68726792233005) (lf 17046683712) (lf 65424767508503)))) (node (node (node (lf 1204359) (lf 101717107974313) (lf 16040943791) (lf 138552693194836)) (node (lf 112161729912970) (lf 126458200121478) (lf 1040507) (lf 1130504672680280102)) (node (lf 1400995) (lf 7986667591) (lf 3162439) (lf 9076870070726705397868)) (node (lf 7449468971) (lf 7852597349) (lf 98967589650476) (lf 7449468971))) (node (node (lf 11074183301) (lf 2056363) (lf 140753462165712) (lf 954863187835650102)) (node (lf 1220629) (lf 128106595147913) (lf 141304358953199) (lf 1130533262130511942)) (node (lf 10847144907794593103878) (lf 794711) (lf 3211625) (lf 10847144907794593103878)) (node (lf 1466419) (lf 7449927751) (lf 11677728814) (lf 1466419))) (node (node (lf 11208302727) (lf 4362592311) (lf 139104664330421) (lf 1130494775062216712)) (node (lf 1237127) (lf 14027432077) (lf 3211529) (lf 1130537662861443182)) (node (lf 101716168335497) (lf 6510321749) (lf 3359103) (lf 101716168335497)) (node (lf 101716973625493) (lf 1908841) (lf 116560447045686) (lf 101716973625493))) (node (node (lf 11342520453) (lf 15369576581) (lf 1144050111280365782) (lf 1130485979371716622)) (node (lf 1220745) (lf 14430150867) (lf 3260709) (lf 9076861016248450646038)) (node (lf 8633859947400709554314) (lf 17114587351) (lf 13422362652) (lf 8633859947400709554314)) (node (lf 101717107957927) (lf 139104127639757) (lf 117661166649416) (lf 101717107957927)))) (node (node (node (lf 872488965) (lf 101717040857256) (lf 140203773485231) (lf 139652339056726)) (node (lf 1215997189164187654) (lf 44535120453641) (lf 2056427) (lf 1130533259983028262)) (node (lf 10773348923200854310916) (lf 135804116164807) (lf 3342663) (lf 10773348923200854310916)) (node (lf 61026049777679) (lf 1908965) (lf 11543363628) (lf 61026049777679))) (node (node (lf 1006706695) (lf 4362575901) (lf 16577880275) (lf 1144024267790205000)) (node (lf 12147925139) (lf 1044949476249747592) (lf 9445881521099197104318) (lf 1130531063778312272)) (node (lf 127005338443943) (lf 104576584825608356753915930) (lf 3162479) (lf 127005338443943)) (node (lf 16308936883) (lf 6912794663) (lf 12080119860) (lf 16308936883))) (node (node (lf 13355835527) (lf 8523341871) (lf 1103514964915290292) (lf 1130531058946473992)) (node (lf 14429642887) (lf 52232238784583) (lf 3162383) (lf 7674584199774221926408)) (node (lf 128105521160357) (lf 8389369941) (lf 3539327) (lf 128105521160357)) (node (lf 9002857885867424759972) (lf 15638012073) (lf 139650191573046) (lf 9002857885867424759972))) (node (node (lf 1138699) (lf 125358554284164) (lf 1144050110474928310) (lf 1130504671472320532)) (node (lf 101165137297544) (lf 14430134419) (lf 3309863) (lf 8560226089090658467876)) (node (lf 7315234829) (lf 876645) (lf 14362001436) (lf 7315234829)) (node (lf 135802102669463) (lf 15906676909) (lf 116561923440716) (lf 135802102669463))))) (node (node (node (node (lf 90119) (lf 9076626847213796245654) (lf 139104127393965) (lf 14227767374)) (node (lf 13624270987) (lf 98531217821732469624815622) (lf 7986815033) (lf 1130494776001740822)) (node (lf 1564815) (lf 16443416787) (lf 3424565) (lf 1153035864822644772)) (node (lf 1062952877763674276) (lf 1925351) (lf 11678318638) (lf 1062952877763674276))) (node (node (lf 2483200005) (lf 1548459) (lf 16040927441) (lf 1135001672419213340)) (node (lf 11745222791) (lf 5436416009) (lf 9445872513900345131196) (lf 1130517868027969592)) (node (lf 125906229502117) (lf 999917328870719638) (lf 3318163) (lf 125906229502117)) (node (lf 1071961176664260774) (lf 2007269) (lf 98967723868206) (lf 1071961176664260774))) (node (node (lf 2617368583) (lf 8389107757) (lf 8389566517) (lf 819750796135940142)) (node (lf 14295670933) (lf 128656552321162) (lf 3195139) (lf 1130538761970434152)) (node (lf 8486322024707362447522) (lf 1827027) (lf 3449251) (lf 8486322024707362447522)) (node (lf 64324987412501) (lf 16577847527) (lf 117659824472116) (lf 64324987412501))) (node (node (lf 145136138895364) (lf 17114325167) (lf 7986667575) (lf 1130494775330652172)) (node (lf 14429642887) (lf 100948774286038799349235726) (lf 3277079) (lf 7674584203072756809742)) (node (lf 1044936279962468488) (lf 14832804045) (lf 1335392) (lf 1044936279962468488)) (node (lf 1499191) (lf 16040943787) (lf 14362001472) (lf 1499191)))) (node (node (node (lf 1138821) (lf 35737953558581) (lf 13503584176538450182190) (lf 17046683726)) (node (lf 112711552835723) (lf 117661167575174) (lf 958521) (lf 1130534358420930582)) (node (lf 319523) (lf 16443416725) (lf 3375425) (lf 9076861042636729712710)) (node (lf 1062952877763625100) (lf 1089999768121016482) (lf 14362673238) (lf 1062952877763625100))) (node (node (lf 10000375941) (lf 2056383) (lf 140753462198504) (lf 900814494748966956)) (node (lf 10134659219) (lf 15638012103) (lf 2089087) (lf 1130538758749208632)) (node (lf 8412526040113556504708) (lf 9076798001593970114710) (lf 3514795) (lf 8412526040113556504708)) (node (lf 4362461229) (lf 7449944167) (lf 11677581358) (lf 4362461229))) (node (node (lf 4765048839) (lf 16980091053) (lf 139104664576181) (lf 7896107283534492270646)) (node (lf 1237139) (lf 15906480331) (lf 3547567) (lf 1108015258624950299)) (node (lf 101716168335525) (lf 2056403) (lf 3391869) (lf 101716168335525)) (node (lf 93091568025198314593337364) (lf 16577781927) (lf 109963377180726) (lf 93091568025198314593337364))) (node (node (lf 145140366778374) (lf 14295867593) (lf 140204310323383) (lf 1130534357749841932)) (node (lf 1237129) (lf 1513254010252525640) (lf 3490077) (lf 8560226080294565445652)) (node (lf 15772000427) (lf 8523620447) (lf 12080021532) (lf 15772000427)) (node (lf 30239992635415) (lf 16980484331) (lf 112163608428616) (lf 30239992635415)))) (node (node (node (lf 1204363) (lf 12416639157) (lf 17114718439) (lf 139652204838996)) (node (lf 918828891447050372) (lf 1646665) (lf 2072827) (lf 1130512369261789222)) (node (lf 1466531) (lf 5839052823) (lf 3227975) (lf 9076897092324469669996)) (node (lf 3154436111) (lf 7047258149) (lf 100067101294636) (lf 3154436111))) (node (node (lf 1220741) (lf 1126004373065187498) (lf 140753327947984) (lf 109962437705800)) (node (lf 46732801187861) (lf 15638077641) (lf 9445881521099734106334) (lf 1130534361642156102)) (node (lf 10847144912192639614982) (lf 712777) (lf 3228009) (lf 10847144912192639614982)) (node (lf 3691421747) (lf 7449927719) (lf 138550143057966) (lf 3691421747))) (node (node (lf 13355786375) (lf 4362592303) (lf 1135041812513980628) (lf 1130504670667014152)) (node (lf 1499287) (lf 15906480269) (lf 3227913) (lf 1130538762373087342)) (node (lf 128105521160359) (lf 6510321741) (lf 3383707) (lf 128105521160359)) (node (lf 134702591025317) (lf 1621353597059760200) (lf 117659958689846) (lf 134702591025317))) (node (node (lf 13490004101) (lf 15369674957) (lf 1144050111280365750) (lf 1130512367651176462)) (node (lf 1515669) (lf 16309199059) (lf 3309861) (lf 7674593222366639472676)) (node (lf 1417261) (lf 1827031) (lf 13690830876) (lf 1417261)) (node (lf 105015777091751) (lf 139104127639725) (lf 13422559304) (lf 105015777091751)))) (node (node (node (lf 1409359877) (lf 516147) (lf 140203773452463) (lf 16912449632)) (node (lf 9961593105863866925062) (lf 7047028807) (lf 14020088513050675216444) (lf 1130534359494672422)) (node (lf 10773348927598900822020) (lf 135804653068487) (lf 3359055) (lf 10773348927598900822020)) (node (lf 131403384971431) (lf 15638241445) (lf 116559775957036) (lf 131403384971431))) (node (node (lf 1543577607) (lf 8389140541) (lf 16577880243) (lf 810742495222071340)) (node (lf 14295408787) (lf 5302231115) (lf 9408965512754617893054) (lf 1130537660848177232)) (node (lf 127005875314855) (lf 1827037) (lf 3285391) (lf 127005875314855)) (node (lf 12282388627) (lf 16040927463) (lf 109963242962996) (lf 12282388627))) (node (node (lf 11208417415) (lf 12819292335) (lf 1135041811574325428) (lf 1130534357481406472)) (node (lf 14429905047) (lf 61028331806791) (lf 3211535) (lf 9076861008551869251592)) (node (lf 128104447385737) (lf 6241820701) (lf 1376419) (lf 128104447385737)) (node (lf 9002857885867424759956) (lf 1049465172316979368) (lf 13422362688) (lf 9002857885867424759956))) (node (node (lf 1006739467) (lf 125358554316932) (lf 9372058511608756486326) (lf 1130512368053829652)) (node (lf 237595) (lf 1744981) (lf 3326247) (lf 8707800041680603316260)) (node (lf 95119232770189) (lf 843843) (lf 786460) (lf 95119232770189)) (node (lf 135801968320663) (lf 16980484301) (lf 117661435084876) (lf 135801968320663))))) (node (node (node (node (lf 155659) (lf 9076653869361651826838) (lf 9298226494919463764140) (lf 14362001486)) (node (lf 909820592747806859) (lf 127008023060679) (lf 974905) (lf 1130504671606538262)) (node (lf 12819030159) (lf 14295916693) (lf 3359035) (lf 9076861023945032040484)) (node (lf 1062944631225090188) (lf 1990887) (lf 1376320) (lf 1062944631225090188))) (node (node (lf 9463472261) (lf 2056381) (lf 17248936145) (lf 138546787123228)) (node (lf 95667109314694) (lf 57729796874249) (lf 9445872513900345000124) (lf 1130531062167699512)) (node (lf 6641602578041397330052) (lf 1108007568553951382) (lf 3375457) (lf 6641602578041397330052)) (node (lf 1071952929991475342) (lf 16443547813) (lf 11677466670) (lf 1071952929991475342))) (node (node (lf 4764852231) (lf 8389107741) (lf 7852433461) (lf 9371765740242601426990)) (node (lf 1252030384766599174) (lf 1679437) (lf 3219847) (lf 140754334580840)) (node (lf 8486285992611741450374) (lf 1827019) (lf 3187075) (lf 8486285992611741450374)) (node (lf 31339638464533) (lf 16040911047) (lf 12080382004) (lf 31339638464533))) (node (node (lf 1188989884648439812) (lf 2089151) (lf 140204310421719) (lf 1130504670935449612)) (node (lf 14429905047) (lf 1712209) (lf 3375389) (lf 9076861011850404134926)) (node (lf 1044936279962452104) (lf 16980353237) (lf 1376284) (lf 1044936279962452104)) (node (lf 31339772698647) (lf 9224444023324234301610) (lf 786496) (lf 31339772698647)))) (node (node (node (lf 1204357) (lf 4362543159) (lf 13503516619794991923246) (lf 117661971955796)) (node (lf 112711552835717) (lf 126457260597382) (lf 860217) (lf 1130538756467507222)) (node (lf 1351843) (lf 1098999269653364884) (lf 3408193) (lf 9076861048134287851600)) (node (lf 1433647) (lf 1876069) (lf 1376352) (lf 1433647))) (node (node (lf 11074117765) (lf 1466539) (lf 130857723298000) (lf 819750800967778350)) (node (lf 14161207443) (lf 13490512009) (lf 14093884496544902398014) (lf 1130517868967493702)) (node (lf 10846928735012479320070) (lf 712789) (lf 3539297) (lf 10846928735012479320070)) (node (lf 20401471532) (lf 7047274567) (lf 116559910174766) (lf 20401471532))) (node (node (lf 9597689991) (lf 138551150149804) (lf 139104664461525) (lf 1130481580922486792)) (node (lf 12282159251) (lf 13758980237) (lf 3383707) (lf 1108015258960576620)) (node (lf 92919941079177) (lf 2056395) (lf 3416479) (lf 92919941079177)) (node (lf 101716973740197) (lf 15503777959) (lf 112162400469046) (lf 101716973740197))) (node (node (lf 145140366778372) (lf 15369609417) (lf 140204310192311) (lf 1130537656284774412)) (node (lf 1515671) (lf 14027432137) (lf 3178789) (lf 9076861015148939018260)) (node (lf 11745452171) (lf 8523604055) (lf 12214255644) (lf 11745452171)) (node (lf 34638307581975) (lf 15906726093) (lf 13422411848) (lf 34638307581975)))) (node (node (node (lf 729663413244969092) (lf 12416639145) (lf 16040911023) (lf 14362083414)) (node (lf 112161729912964) (lf 5436416071) (lf 2089211) (lf 1130517866820010022)) (node (lf 1351717) (lf 7986667543) (lf 3260743) (lf 1153056760375722092)) (node (lf 7449468967) (lf 7852564517) (lf 11543248940) (lf 7449468967))) (node (node (lf 1351813) (lf 4362575925) (lf 16577896691) (lf 963880282695057480)) (node (lf 10182836931262867980292) (lf 14027399305) (lf 9445881521099734106302) (lf 1130537660177088582)) (node (lf 88859811120685952352403462) (lf 794709) (lf 3309929) (lf 88859811120685952352403462)) (node (lf 12282405043) (lf 7986798663) (lf 139649654702126) (lf 12282405043))) (node (node (lf 10134610055) (lf 8523358271) (lf 1135041812513980596) (lf 1130512367248523272)) (node (lf 1761431) (lf 8707854109071898132620) (lf 3293449) (lf 1130538762775740532)) (node (lf 128104447402121) (lf 8389402717) (lf 3408255) (lf 128104447402121)) (node (lf 134702322458773) (lf 15638257865) (lf 12214599734) (lf 134702322458773))) (node (node (lf 13490266249) (lf 14295867525) (lf 1144050111280234678) (lf 1130531059349127182)) (node (lf 12416360585) (lf 14295916691) (lf 3162407) (lf 7674674287159932289060)) (node (lf 59926403964941) (lf 2089183) (lf 639004) (lf 59926403964941)) (node (lf 101717107859607) (lf 130307900154029) (lf 139651399532616) (lf 101717107859607)))) (node (node (node (lf 2483101701) (lf 94905178124558540946620442) (lf 1144045712696983726) (lf 17046683744)) (node (lf 1216014783430647818) (lf 4899528713) (lf 14020088513050138345532) (lf 1130537658029604902)) (node (lf 99517413531813) (lf 122609976533143) (lf 3178833) (lf 99517413531813)) (node (lf 131404458746023) (lf 16443613413) (lf 117659287601196) (lf 131404458746023))) (node (node (lf 2617319431) (lf 4094074909) (lf 9224480056519836713138) (lf 9297969755648862617644)) (node (lf 117110136283283) (lf 15772262603) (lf 17249067261) (lf 1130538760359821392)) (node (lf 100617059360903) (lf 1810643) (lf 3309935) (lf 100617059360903)) (node (lf 16308953267) (lf 16577798375) (lf 112162266251316) (lf 16308953267))) (node (node (lf 13355901063) (lf 1564855) (lf 2023543) (lf 1130537656016338952)) (node (lf 12282159251) (lf 44535523106831) (lf 3195157) (lf 7674512144379207122956)) (node (lf 128105521160329) (lf 8389369933) (lf 11543273516) (lf 128105521160329)) (node (lf 9002839869819446395028) (lf 7449976939) (lf 13690830912) (lf 9002839869819446395028))) (node (node (lf 9597722763) (lf 1630279) (lf 7986913385) (lf 1130531059751780372)) (node (lf 10478164998020038606868) (lf 64327135158293) (lf 3178801) (lf 8781587017975575740452)) (node (lf 103915460010125) (lf 1892581) (lf 16912449564) (lf 103915460010125)) (node (lf 7010591510958326464662) (lf 16980484269) (lf 13690994764) (lf 7010591510958326464662))))))
set_option maxRecDepth 524288 in
private def p14244 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1b941b28195059a0a2c167c31d06350b3616782cd0dc21e7c37e806502f6140e26b81af0a4a140a001c6fb018e0f0401c82950f321c0c00184e58e521bc2001c137021a00fc1dc813509f214f427284f70a8e134418b80cb000601923ccc039052a1bec06383c1026e00fc08687a30de2138c02d86e5032a04bc27b84f90a8e14f426884e50f311e8e02f832105211e6601c8137007e1bec06383c1052a019400180cb06220a2a09bc6fb018e0f0401c8295026e1bd231ec0490c791d861b2830e8aab0154147453f852a0a3a271c0c700720a543a686fa826f018414740f186da1d82063c6f900721bec063829f09c61b6c37a815f0a7e043402683bb077a0efc07880f70dfe1c0c37886eb062602ac0f880cb09ca14f427c8197026d136e2a384da8a0f13fc0d740c78df200e437b84e30dea0a7c36d87c90776013418a863d0f45001e00380c689c700e437d829f0f821b6a26ec5550a0e087a01cc6fb09ba138c02d86e500aa1b6c03086f50072000426b852509f61ebc1da87b089c7137437d879901f21bec27184dc8f5f04343d74513886e11ca271c79901de138c37a879900721bc436d86f9077609ac18a82850a26151c26887ba8f6f007403544e38f3200e402e86f90de21b6c18a87b7003a02ac27180668f331be43cc805300a200e437a83bb0dee1bc413587bc8f5b0ecc171828289c713442a384e301911e6637b86f90f5a1b6a3c3c1e70f6513763c386db0df613741e082b3051d1526088854480db013403644dd8df61e1c36d80f90f8d1316026810d04d601f40ca8799098a152426e809a8f8f1f2437b86f904d6012c3e087c68f7b079c18a87bd05091f1e37a810d0776079c3e381348f9303b437844ff89fe13da3e3c4fd0a16146c3e2c31505091f0e1c184728f830f0c0ab853f857214fa1a2c54709c501b61db8345021a01b23dfc0ab01950c6613581f106321ef63d98345868a146218dc31b06a11eee07a806b003a1baa3dcc18f014d1dce3b980008f0701041db41498222052229fc39b07b901be28c840f0a4a14fa036c3b90f050006036800100dd1e1e37d87550f0d1ede07a86ea8f6b05c411a47878f0e1bea3d9c10d077604d23d5c10d03ce04d43d584f68f0f1be402087ad0dee1ecc37a8111078605540a481f90f0d1ece37c83bb021a010403684d70a4a13ec09981970f631bfc21187048f5f065409947ad808209ac243848d00da1c14381870109b2135c1df84370a16149428d84fb0f5a1bd43d781fd0de20c5414283b308461bfa3d7c26b08f21e3c18886ff07660a123d6c26b021a0eec09a828503ca0c4423c47878e061e1c1db47ab8a8e134403647a98a320d1409943b784d60edc1898284868b149427d432b832e04ca194c329068a0caa3d3c2f3064d1e9621b83a507191e8e07986ea8f4307c431f479f803e006c370451784d60a1406482230a2d0c661db831905091e7629b806b0f37149426b4207879601541484205840a08a41034799808601f4004463f821a18fa325c10d02661dec035463f8762012409a463d821a02ac0f38135019613e4111c53d09c9078e02d828e83bf078c11181de8a8b01842a2445d81ae0dd4193424588ba192c122863c88bb08f411b82390c7d116622e838308b11e5e1d4812c8f2b09740ff47938a1614e23c8c4370f1d02b6056807f002d11ee24b8495098111de23b838708f5062e053816b00fe062a3c7c3c5096611d23c6c185031a05ac048478b80fe024217ac2f5087d1e26089816b002d1e1e3b9806c8f0b01043bb478383d204d23c0c3bb050709ac141477f84d60134142477d82220f241c6477b8a221342277c29b09dd1de63bc85c90886170a3bcc445088e184a278c06909e2152426945018a8614023b8c5110a6113fe2a384fe89df13bc3b880688a3f1dbc28f477784d60a0c3bac0690ee7144c3b8c54709a110ee1c6849908760d42277c26b021a13dc289813508ca0a12261c00909de151c261476f8a8e144a08dc10b02351db622984a68ed7035c3b4c3750211025e1bb82670975024e049800d012d1d9e24b837308de12e2227c44f08960e323b2c24507d6127a254c36909510e7e24a84a7095210dc1cf838c8ec7043c01483a703aa056409544c78012131c262476186f212c43afc5530a4d1d761ca811a896f098425b475b86ca0b5a25ec49709791d660878037002d1d5e17983508eab0ab43a644df8a92137a29dc5470a751d4e1d4803704f11d462a484f08e9f10dc23c474d87820a3a28ec3cd0291052e088814a818702f40618016899f0dac1ac82e5099e14723a5c3cf05251d2608883cf02951d1e2aa851c89c314f42704745886e11523a1c495095115161e781488a0b13a429444cf899e149c1bc44eb8a0a151427544b7892e12da3a0c4450482127239fc16903491cf61bf84748aa3132c2a8473b81120fa43994739878a11d239bc5530a951cbe11f872e8e6b044c08a82348e6705a40c44731892a093420284aa8e3f124438f472f89220d8c222849c8e5b1c84134454f8a1e13a62a784e88e57023c091818a8e53017c1474727836e1c960b4824904691c8e07e836301fd1c862a6850e8e3f0d8c24e471d874a09ea288c54709ed133626685108e370bcc187454d8a9e15322a9c5550aa513b62a985550a19132e26584ec8e3303f41ac823b01fd) (ReplayFast.packedGroup 6 0x1b9c02180530e1a015437087110566151c14880790e120c440af81950e16079c09784f904461efc37840cb82fe049a029c6f300421b9c00486e3004e09fc19480cb01ee1c24029854700f21c440a986da81ef0c540218027032a0eec07b871104d6146c0fc85190c6d09ae14681578e1e0e6c10f40f787760a74296826a8197032c15b870e81971bcc18a86e705be181a010c0090dc6009c379804f004201e414a80cb0e120124157870d062a0eec135851b03f2146438580f70dde02ac28b40cb809e008429580090dc6009c03c80cb05721c42065c04f07a61bdc217402180121b8c379802101961c240a981570df1032e14a84c5009201fc0278315077609ac28d81f90991008600486e30c6e013c013807f0de6123c388871702ae1c2402481e7004213e427d822309ca108c38983b5019610ac387828d051e1c32146c315052e09aa065c3890782005c38680a9062a032a010c7b9025d002637980090dce130c2af802b01f203cc38586ef0156008437d828d0e0e071c08c84f309c202e417e830104f60e9438a428d81e61bbc07c870b029e0574384871107621b9431e828d0e191bee0bc86fa8df31be438546fb8e0e057437cc48f0e21157e027802b00f1130e26184c5855e1c32261c6f300ee09fc18a83290b19081624487148013002437980f30dde02ac01080f30dde18dc038807700ea01f402186d109861c1c2478711056607f438684c50e1107f61e1839d0292051c09581fd0251002637880f900421bcc055807d00861c2c26187070052002403c805500a61c34372870880131c2c379814f02ba1c24102871103ce0ec400444c38042022408b810b02f2071c0c3855f0986046237bc02b056e01e237ac3a902511bc607986ee8dd7138427946e5877603e407680f30e161bcc2b086ee8dc303e436dc48f0e1518de07c870a8a7b00fc3db4515877601340cb82dd0a7913263dc8132853310042174283875e0a6414185150ede13242988636829706841e4814a8a57068429540eb84be080a025c04b01d51a460db81d88c970f340a341bf837e0bd2050c19d0469027e0b8838c800b0284002809e85db0bb4141440f8332103a31fc30d04f914e61e382928a3f011429c42ed8a3e0bb205fc0bf016118de17683d5058e0e3c13c4561862a18f22a3c15700a601e22a2c3bf0a25150e2e082110bc10b06186871c821b0ddc08440878582021a004c10d0ac2031c00484fa89c701142714541876204ca29ec52d095514e626b83bb032a14b628d81f9026514ae1e4814685230f0414844ef877213ba28bc04b0a2d149601f864a8a470e441ea4039876600e2290c03b09c5147601f87ae8633013418c4519809a1e1a285c10b0eb914262488764850b12543b640ff81fa03fa08cc10b02310476085811c820303f4080412f821a04ba135c26b050904ce08681328263043409844af892612ba27ec4910e811276248849c850309ac140449f8922127a258c493096113de296852a89b3142c26c40098a4a0022272c5250a3113262a185208013132400444d78776013425dc2df0505011e02387ac897301343d944b5853e1e0a256c10f0f2d0bd624c82f4895701343c044a9892a12a221fc499087d05ce0898172894f125c25a44a5892e12e2251c4970975051e0888146828b04440a2412d821e04b2095c10f025504a60878128828704440a143e789360f9a206c495094d0ede24a84a4838312542514115822a0702093c10f024d0cee24a84aa8643091c38f413580ba04d218ec2610ecd025e24b809686270da4398421f85a609e20c6c0cd002d061e0c38225031907ee19d821f03f6148a146c05506220a32166c3c7051d07f612e872683f714b428441f98a1613f20cdc77107a9000e37080f9000504d608881fd0a3903ae13587c4818f043409a4039821a1eb40cd87a880071b6c00180390622031c37c86e101d607e43788321059907e60018311018e1be418986f50a7a0aa43dd80030762043426b852509f618fc09987a103ca065c38186ff09121c043c8870481d71b8436d803900060f4c0b180030552000400182cd0622031c37c806100060aa426c850b01d61d240c785410a720f3c00184890e021c1421b878f08ea1bfc25683ad081a0dec1ea40eb83f2000a063c003055209ac1d78041018e0a1201cc6db01d61b840fd80388637044427240398a7a000c15483130dea0c6c01c84f68637000c1d885470d220a4a189c003022215140fcc1f9059b120c38141fb81d6000c1e982cd02c503ae00186db05520f4c37c82bb075e0104370831d0dea058c0868637062a0c4c378870303f603ac375801d00d6136426b850b0a4a14e427d8133032e1bfc1e2831a863b010400183af055203ac375801d00d6031c26c83b70a161c0c29c831c81d7010400183af04d60aa407580c70f8a1bc2370c003091e1bda348c3cf078e1bd437f832b821a0caa2a3c00300c2016c37a84e30dc914f601f853d02221bd229ec03f007a1bd437884e583ee1512271c3b10f5d0c761e681f906371d3c1ea83930e010b36030874a83e31e4c26c40c780060a843b940398a8e134400040038df6031c1e08039052a000c2aa86da80071bec06383c100720a5400184e4826f1dec0324003800604dc01f86fb018e0f0401c82950d2207c4381839b09c6002c02d827b04f2)) (q (ReplayFast.packedGroup 6 0xb6c16c84df0a22140405c80b7097204cc0d8830305fe08ec0f681ef032207ea01dc0590a55001e01d86e300be1c4408c870f054a001a02fc0090dba0aa4003c291000e1c2400486dd0dce134428880950a421c4201dc0cb006a017c388803b0582081201dc0070e12002436e805f0e220ec4373829505da1344288803b018e047403d870a823b001c38480cb03ce03a4379407b81ea032a02fc6e700121b7400d80070e1200ec02f870d07760a7c08e82b50e1e1dd403d411d81960e6c0028089006a09ec13c830b023a0e6c065803504f2002436e805f0e1a0a7c373801b000e1c2401d82cb0e1e1dd426b405f8736032c00283bd006a0ab413d8307026e0d1c3a6828b00be0c9a09bc0cb073600d4156827b0616057c0028089023b109416b40cb8dde0254065871082170ea40e340cb800e1c2400486dd003a1b9c01d813709c50286212870e812b032c00240818066027203dc0090dba00ec14a82ad09761c32018c033074e075c095400780121b74373803b000e0514018870d004205ca018c0a102fe1b8c01880050792018429f811100121b74368829109a61e6c3a88537091e12243858715029a0e94383827d0216007c1ca850b06120c1418683d502ea1bbc1be807b015202ac00b86f301020d4418f829280f7131c03d8094814305fc37180050792018429f83d300121b7436882d3086a051c136826f0522134c3a8848f09121c2c38a814d0e0e007c1ca811d0386116422d84bf09420e2c21c841f033e02820bfc0050792018429f80090dba006c03484d30ea205cc011c395004505f61d4803704f905ce383814d0db5051e030800507920a3a0a2c1270009001e3738005000e049e38880cb88461c5a008c0090dba0a6c08d806909a21dbc18a8280800f123c00486dd000a0f2401d86d10e16001c0a285490292067c0ce870d0026002c02e80210de61c1c0a38235039e04541c1812a800f1c2c00486dd000a0f2401d86d103ca07dc0fa81f30de600440c7819d027e08d400380cb006e1c1a065c01900121b741ca80210e1a0a4c1478311052a01a426984d10ea20d1401186e3005a1efc37740078e16002436e803b028e1c34147829501961c1c00f8069000e1342065c0090dba032c0e886e3024e0bb40ba8502828f002436e803b00421c1c06581730dc500861d782a102f900460fb86f303e607d400283c900121b7401d81470022002c030870d05420ebc010870702fb007c1ca817880431b4401081730dc6032c0be4173875e002436e82a105da011e268876f00950086093812903a20e040b98234800b1c4c0028711008e1b8c0bf82c70e0e0e541d6802100450bb600d803b00d10b1e16384d10a221c4c00486dd05da1c2401f81f885db0b1c3cd853702fe1c4c0028711075a0f541c78393091e00dc38a870b03aa053409542e1829a0c6a163c17f0523002400086dc838f00dc13d417f80121b7400282a90e21011e002871100121b741548046812305fc08e40478e26001438883ad00121b740238707072a071a023c29100121b7404886e7007601ac04886e7008e1c3438980050e220eb4268879b0a7614dc1ea837b071e103c0fe82e10e1d0246017810f0522011c38680050e22002436e807f00b6005c05482c700d61344288834501220c4407080c90de50b1e00486dd007a00fc379870901c21d2a048c05b014e0a4c0c783cf01210a46023870d000a002436e801f0e0e0ea40fe842e82fb05f411a41fd8556087a0e3c3d50a6e1e6c00040478062011a0bcc79d07a902462a08708808f002436e80410e26024437380470a3613640358005085e001438880090dba007c00e87070dde0ea4169827d02ab0c34102409180fe002436e80410e26001438883ad01220b1c169870f05ba0bb208cc39b056a087a002c0090dba0c04386829f0e260c0438683b300121b74020839b000a1c240cb851502661c3c27d82b50f36087c034801b0dc5001638983010e1a0ecc00486dd00820014368805902aa1c1c08c801f05221c3a0aac03703f904661cd82b5043e1b8c00486dd0e0e007c03484d30ea2061c0bc8023023218b41cb81550e2a1c2c0e386ef006a0b0210fc031043d0a9600482a50db90c06002805b0ea907f60a881fc85bf0e6c0af41f9876a0caa002c0050dcd046e00486dd0032007c00e87070dde02760ad839d00fb074c095400580121b74389807d0dc6001400c801f0e0e0e7404e84d100020a54152821f0e1d027600486dd0a221dbc04e811b0e121c340308754800b01f437180090dba1c4c01d830109a21dbc08d80050e19046e08d8046813b0ed428e40058e26066400486dd00760c04268809d09b6001204ec71305c20b7c158870e80fb002436e8713033200ec00d807d0602134426d809d05c20b8c16f81f90e1d0c0600480650db90b7e00486dd00761c4c171870d0e9a0184032870909a20ed4288851c8567040c379429185ba1e12146c0c503b909ae15f83e6844706dc10141f985621c320bfc6eb0171046e018811a82bf0ab413c4157879e051a0a9c3b30082006c16e87768237002436e82950536055a065c1d10195008e0118179023503de02481e7018d03461d3812a81370cf4193405384921cca021c0c50e35009e06880b080431d4429983d4800f010c26d8345000e026a004c0ed0de6002437180270042) (q (ReplayFast.packedGroup 6 0x77a0a4c2b30961044e0898111034904ee09d812681c7126c3da40df81c6037c00b405d829201740d1436f836e0dba17fc49905fd05260d481a307920522202c3650ead0fbe21b873d08a90a6e0db829a87cb0da41fe833a86fb03041be439581ce0e521f1c72106410ece1ba80e702110eb61e68474874b132c2ac4107836e041a1c2c41107090a2e1ff828a81b3153c13440cb81b2032a1d1c1ef012e0f141cf4397848e1c8a1cac1b703fd0b6e02882da851f0fec147437b84c610641bd830285930d7c164849e871f08f424e438988de12f21c2c3ef04d50e0e08f818686fb04840ef437b84ca10740d283cd05b10dbe09c81ec86c30ff4254404786e2011a159c2b30ab5036e06d828906510d6e06281b901990d16076810c8657106404b418d893605b411a40d381a6063218fc04f00f1033606680aa863706e4392430d86c6091c18680fe86130294184430d8aa20c82185c1230f15027e1178225013d0c260518016860f02ec00b4305837610fa165c46d05950c0e0d283030351027e39a809f04690c0e02c81488603047c0b140ef81de043217fc1bb04690bb61c1837f08f10b8611a873502da0e320e7c18b039e013c0c542db809e043216cc37704ce12f2166c41d07190b2e234838c858f05b413542c184a61cb2159c4cd04d10ab620c83db085d0a9620d826a8537097c11a429382da0f9a148c3db0521080e0db80d5040503ae0db80ea852301dc08f8166851f0924092828b82d20612142c413082e0e32078c49301e10a061d88522828f08f40a3406b807e01aa0cfc29f033d041e130810680cb0074032409d8492027213dc2a90a790556121815483b7091c0ed40b786b602da096c3a3025900d61d2803484f300dc37a4205806e12b20aac36102a907ee1b082690a9e05520fac13b082e1cfa0f9c75f095d07be1bb8267094907b606a825f03fd008e11e802283b70d8c08041d7880206220c0c40509510436133810c825b00bc0c0812c806b00d431f419b833604ca01cc04d0071074615581cb85a21d4a094c02f074606040944091872e072c04841cf80b60aea0abc363048e127a030c06102ad071e1b1849e82a70a6c0a941ab832e141c0fc41a785a206220ccc3a100560adc0cc40678036019a0d0c0690ef607e20cfc041033b1dd425a419985a209e20c8c385080d019601e806482e701041c882a102e505fe0cc81ae82f3065c1da803f035e13fc0994173875e05e20afc36704960a120aac08b0201052e062821901f5051e1ab872d093d039624d83e306a1038607080e5002d05161fc83ed0719050e22684510719004612c8010827f14141bc413786960d1c1934127835608ac0d3411d88320472083c46f020d047613284a282370d5c27e411780b2050a083c0dd040500461b6801081eb0d7c28440cb827e1e52064c3fb07e20e32050c36f014102e612b84ae816f0904224849c815f154c25840ab85ee02c2050c461095d027608f81da812b0bcc192407b87fe1d0a023c40b0961008e1ad844309390086221832080331cdc24e401188c612ba004c3cb0aa9001e0148128800b025400486dd0e2200443838005007a00fc02086f30e121c3417086da800b1c4400c870d00461bbc00283c7000e016c29f80090dba007401084d1068a0a4c188848f0e1603bc37980ab0191008e38880f50db5006600887070e22002436e827f0046006400e801b0dde1b8c1d4815504f605f416982ba8047002436e871105420ebc01084d10ede012c15980068043002403586dc803f007c27880228023002436e80110e1a010401087108023045c0088007000a002402d80470dc601fc0b181a1014d011e3888005078e001c02d853f00121b7400f81170022008c0b3816309ea052c3cd81f700d200f43794011808e002436e8005000e00ec384803f00221c1c00f806909a61d4403d805f01421b8c011809c81430284003807b00b601fc05340a1808e002436e8005000e00ec384803f00221c1c00f806909a2144403d805f031e150404ec2ad0e2101ee3868005024e001c0088707000a00ec38480090dba00fc0104047800e001400486dd052a017c38682a1008e1c4202fc05b0599011e00280090dba0a6c0504011800a002436e8011008e0a54166870d05420a6c0508710808f0044023870d000a0b3401b83a9055a04ac38884890e2a075436d40478022001c05b8711073a011c03d805f03a200dc09487590f1201fc0c4405f816e1c441ce805e80f7011c00486dd013a1bbc00e80b70e220e7400283bd000e00ec38483bb021e00fc368800f0256073c0ea81d1015e01ec37940af815e10fc1c683e5020e08d204ec0b70e2200cc018809d0e2a123438540b7816e1bbc0188204816f011c002800700761c241dd80090dba00fc00e806b0f3614dc04081d50e2a0e4c1ea40818752017e01b812a808f017c08180068023002436e800700b61c3400887110542001401d87090776015c3798047000101ee023806a80bf0014003803b0e120eec37980090dba00fc3d5870a80230014003803b0e12016c38683bb00ae1bcc00486dd007e0ef41ce80110e160f7414a87aa8023002c1ce812902ea001c02b86f30256070c00283bd00761c2402d870d0776002436e803f0d9a1b3c08d808103aa1bbc38a80ab07ba109414a870f00d6004426984d109aa) (ReplayFast.packedGroup 6 0x126c1a783490686125c08780ad0daa10ec35a8001033313443b783f3062211da056c03f03f2126424a847f015905961d4849b092a075408f86cb0cde0b54203413380ae03dc1d8803f018e13e41e28133000205761d88499092a13443cd876f0a6e0fcc1ea8465072604bc36b413389f20f141e38499092a1ae423f86b7025f075421f40ad887e1b4a02bc0f702b600e4087865b0d320594056803709f20eac1e383c50d621b1418c868b026613ec28e867700ae04ba099c4e5096904be01f849b092e04bc36283b90266063c20f83c7033a1ac2097c49b0932125c1e28739083e07940c7812e815b02b40b280f702b600e432d804b8d3200fc36181f909f61e6c033866b005e13941da810f075207f435884ab05c6012c33b868b00ae0572056c16501ee056c01c865b0d3200fc05686c303f213ec0d5879b02ea01a400e867f032b074c10240ad81ee056c35d81650d32065405683c709f102b627c815b0d6200e432d810f078a1b1418c868b006e067c02bc0570036007433580ad0cfd065634c849b046608b424b81a30cee107c28f83c70d6105e614f86b082cb03dc0ad86990072196c0b286b102b20864102416582b600e414f865a82bb1a6401f81a10d85056627c83c70d8605d40bc414f8936126422141318036007433140f7807205941ec84f8809308cc11681a5092e1a5435a81e9032e190c23086468073053c0ac8039052a03b40248009046208b40ff8349092e0d34026c32508ed0126024815909890126076815d029e1a640ac86a70d16012435883bb01e6158433f404982ba053c34c8039052a05640768049032e0654361805f0ced012634c86a70d160a54024805f0d860ed4079867f0c7a0c4418b82070d89012634c86a70d16079c118822d03fe0a5411981a300921b0c079867f009a0ed431e8311040d01361a4834d0c8a0c9c19886428093126c24b8198807305740a78159009a00e428886a70d320124076868a8093126c24b804901ee079c0fc83ab025e13d4361404d807214440ac814f093608b424b823101da07fc0f583b109c60c5424c8349092e0d343438673009e04c434783af0d120c94026847d03f20f1434643af879613e2098c349069a117c0f4806d064e04c434481970a721a3218ac04901ee1e8409981f90d561ab40c784fc83d7053c07680390ede1a140f583af00961a520f5c0ed029e1a140ac8693046208b40ff8349069a0c541e586a1064e0c5c0f580770c990c5624d8499021e0e341d3848a83330f1c20f40398a6205640a7815d03321a9c34c84f30d6201b40ae814f02b214c40cc869909e61ac41dd804d0d8a13fc09984fb09ca0fcc1888039078a11ca01cc6990776013409984fb09ca0fcc36180390cee040c18a868a88e7126424b847289ff0574362814f0d32126c24b818f032e1b0c27ec3c5083d13e624d8499021e0ea41c644f382ba053c0ac84f289eb063c20f44f38d321a9c24d8233069e12641a4822d068608c408783a9055e10ec1c686c504020f1c0f481a50d86065c320419989360d3c1a48343021e06641d4843b0989122e245869e833313cc0cc43af875e0ec434a44f38936126408783a9071a0f1426244f1890a1a82262c48f0337120c35641998332123c35141998332123c3554199875e0f541c8819b0a2a123c35481990d49066e2478692808b01140ca83b10335097612e84c489df083c211445783ca144425c43f387761dfa159c2b301710d561b68457017107ce1b681f286a70d641a9857906aa0ce4136857284d70fcc1354469846e11a2275c23f01fd0df610c837c819b02f406642a582e20a92023c25b008d138602684ee817f09c405f801689bf08ec06c8100804f02ec01340f58aa203d226dc3cf07190d2e1a58341061d1366125833a88af115c2ac41f383e60de2269c36d01710c2e12481850616062217bc25701e1016602c84d2817f0bdc05f435586b20d542ba44d785fe11d20fdc24303f50f261ff83c885f708ec080402785f6009a269c1170c96088a265c35906aa0d4c31441b98496050c19d4161821e058205fc1b9017d009e0dc802683230dfc0c8430786ae0d641aa862a85c30924170402d805a0c1a0b0c11102c1132611d8239047a189202ac055098f00a403c44c5859612f218fc029063d130e08180fa897708bc11281e0895b035c19241c7838e161a22bc4f706f1111e19b83390be10e1e1c3837f08a9008e011823d0e59071e2c281ad0b05061e12384e90a9a076c0e38089030d073622381cc887f0e9c22b443d801a10fa08ac43d022906d60da81cc88770f2c21d4181849a06021fac24d046904e609c821703d9073611f81cd08490e8e13384970e6a0e8c3a14013802a004c05343a387ea0e8a0c3c3e9030d12a623787a68307023c0c1414984ae0522250c23708d9124e2128551016d073605a81cc88f3152c273823f0e460714190446d84ae11a61088268814314342a980a088b70dd43d3445982ee1372228c0d50219112621b8474871309841c4444387820e3221fc00b014d0ece12f83b28827091c209442b805e04ae1ce812a884b08fc1ae80b501fd108e1298268883b091c1b184e90a9a076c39d849e883713a407f441389d2153439181c90641073627581cc881f12fc19542cd88360b321b7c21906dd0f26125845306ce0cea1ccc39d0732)))) (q (q (ReplayFast.packedGroup 6 0x13e400d83cd07960134002401b803a131400d402d848e1cb40ab401d803a00141d4800106860d343b1814c803b0ea40be801b005a000413c8499092a115424484010d95006e002802d00020ea413c8343069a006c15c86c1003a1d8c019830f080205f200ec00500360ae402786b109f2012400e401b800a013c01684f90002020413c80490ea6042c00d803508021aca01ac0c5044e0d24118834d03ba00741df83230802046424386a8803b1a9c00e80570d31007603685150d8a0f14361401b82161d4c002800107520d343b180330ec100161d48001006e006c0198041000a054427c83ab00921ac433e83bd0786007435a812b0d29001602080010752006c019808103aa00dc17384f9075609e40ba80490936126408780050d6e19f41c9801d015a067434a85350a6e1df4280879b0d6a06bc0bf8065031e19d434481f7022d001608783a9006a006c01c84f900020204020810f07520d241a1849b069e10ec00d81d5006e00b417383ab009200fc00280690f3614dc0d040418002020400d81d5006e195c32f812f0912196a00dc03709f20ea4000849b069e0d2411683430462043c00d86570caa00d421d83c70ca6080433081e90259006e01b84f900360f0c1e780f6803700dc000827902ea13e400d81510d621a541de803f03561ad200dc037005a13e41d580490002010409480450cd21a8c34a801b0a4a12140cb86b9078a1ad2022c3d309f20eac000827902ea0ea4024849b069e0d241a1810f08760f1c02280510d5604ac349405189e200fc24281ab0da90106000827902ea13e4359869b078e00fc0d586c8806f09fc17384f90752126c24c803707861df415d800104f20b9c14c8752806f012427c8037008200b40008051077a0f1436086990d8a04a402284e080a300b40008051005a13e400080490a2a1b243618129077e018c36a801b09c10106119822d0ca6196c1de81a50cba0b740cb83d70c9100de02480370082194c28a865c80830f4c13f84f907a200b40008049092e010402a806700d2006c031812900f9019e26884570331018e28a866c80ab00b400080518d361a7409481530cc900de1e9802d09f200041e2803700a21a6c3508129008a067a028c4f9078a00b4002804900a201aa002c3d30752000400e804502520014340848500661aa2028c4f9078a000413c81750092134426a85110ede140425c83f30362083c232815d0d5901161d48001003604c40198172806f13e41e2800101021984242865503aa053a016c2e709f20fa40318051005a059432b83e900920ea427c806300a200b432d8391006e0eac13f80450ca601bc1e286610632040c328404580a20fa417383a90936126403340378cb60b9c24d84990c9e01140338652805b000413c83e90466089c0c4802d01da056a016c001010200dc118834d021e00b2027c001055e0152016c04f00fe1d64069802d01610146000806309f20eac01b8049069208b409783bd078601bc15c8079063e0144084406f8cae197432983df05ba065c03784aa809b0d24116849704620d3407681ff0099018e1f4806282e719ac33884850ccd018e17384f900c604bc0b2c3c7085d018e00084f90092018c1eb858880c7000413c8233044e0624044806305ce13e40248495092e0aec21784170c4618d431886390c760d8c1238101074a011a0acc233044e06220a6c033061d02b61d880ac8257065c2924119892e1b042a2800480fb14543644033806601f2024c2950ea60a54085804902ca000401980c5025501260b2800106860d340b9842b02320c3c0b2829500020e741ee83bd077e0f0c0ac814d069208b4118834d03aa080419181790d7201243514179853e0a5c32c4173800209e4119822703ad05960b28159029a05e432d416582b20534154829d0cad05660ac804f00a2056e11683490211056614a8001098d053614a8159029a000402a415985520546097810f075200d434c800102b209e20a6c295025e196c151814d0cb1053e23f865e829b000413c83a90466089c0e88133843e0622096c65d0ca608cc11681a5025904be087839d029d04b60cb862e81ef0f3435186b1090a1ae2033c77d085d00d624d849909b500060008151006a053435384f900af0f3424386c4806b123c00084f9079a05340cd4001800203dc02b80350d2a00e61a4810f07520d0c24d834f08761a84099847f0d3d00d627c80370072000432980f700ae056c13f8041006a0aec34b828305ba1a741e284830d4100d600080570072194c033801b003a199433c82d3006a122434f4067800203dc02b80390ca613e40ad8499092a05cc34d82d10912064434f8301087d000601c800100ae019c244865e80cf04cc07b400181ee015c00084fb0f361444298812f054204cc01f8067050212243378165025a1b2a097c0010a2214c402b83b101ee126424a8195025e06861d4849b069e0d241a1810f033a0e4c35b843b09061b5a0cac499092a04bc0ca81d109121ada0cac195052a0aac14086b2832b0ea4119822706860d34085821f061e06240ca419d833a0a9c1ea419d89360d3c1a483430d5e1af421d847f0d7d000602b82a9000104ce24c8495025d031e02d80a6800300fc02b83b101ee07e4099800103aa074c369868307260074056c3d503e201aa000c03f03f20ea41d880c703ca) (q (ReplayFast.packedGroup 6 0x35c1ba845d02ba0c920c9c3390bb900be017878a8313064c30a40b789d2153405b81890afe184c21285c8833315cc2f884250b79065e2f1857900ae174a0c9c5810b96124c310406780ce023400b419184320a420c7c3370b1506263bc838e80bf0ca416c805f0219061e01d80e48163099c1f883fb00de02c421082d882fb10441f34179866e174a0b0c36d066e00440bc860482b70cdc2fd4159894217020abc4a10b7102de2f185e9016e16ea0a9c36b0c19053e19b861481370cfc04d4149866e184a087c3370bc503960db820880cf019c00b40d18bba16f425085f6818f13b426940b9836e11c417040af84fa05f41cd83a1039d023e1318152810f12541ba82f308b602542258351079611d409683b30586031a03dc0e5022d019e3c4808680cb08dc032405387fe1cca027c21d03990006189810b074e09341fe8733005e05a4000826301a2043c0fa84390266045c094404b846e019a000c263080209240b4828f00a60bfc000808f02660c6c03d401d803a185c1b58606803b007430b40218816052200ec01d004212fc30d83530af6179402583370c1e0ce430385f3009a09b42fe404b84ae08ec293852f0aa6133400880b904d212842ea845f0416012c2e24021809e167c30c83530af6179430380210bfa0134174852902b213a42a685b103b6055c397819a8043053c2f2861906a615ec010804f0b3e179430c80af02b1053e303861b009e167c30c83530af606242fe804d0a4e154c02385b10bca14a40ad852e804316c420c818f06ee14a4297854d099a055c010805707d2183c2ea82a504ea053a027c619032215ea00ec01d0c32013c0c085fd032e007430c804f008a0d9c30783ff06a615ec1bc852909d210942e285e505f602241c1858c803b007430d8161065616c20b0c5e5009e05640b081970bf9058602785e502b20b9c200860705d617cc0ce843482b309542bd824706a60de4294852f030e13342c68269023e104c2e2401d8af6013c1a985e5003a0de40ac85290a5e16c40adc4e90a9a133420e8397064200c412481c90b8900762f2857b031217f400e850f0031056612b857b048e124407e835305ee0de40c985270a52163426e84e90a9a061c08f8397064207142e2415585d2102c17b404f8bca167c027861902aa186c207819882ab17942cf857b04ae056c2fe81fb02aa139c2a9815882b7179412b859f009e18641a9836107fa092c2e2815b0aa612c4204816105ce10c20b0c37902c214ba027c04f0c36025c20c85b1035a17920c7c379015f0cdc175818e809f181c2bd83530bca095c02782e705d617cc057819d87b61632057c195015e10ca027c3790a5213a42a6804e833702241f480530b8906660d685b0832f0ba430340f58a1a152c134848d01e906561b184e70a96013e0278156832300d40c485fc831f17cc136860e83130cdc307833904da17ca0c2c367025a07020bfc3e10e8502b620880ac82f70bcc1bb83268213120424e40e186ea038408441798ab213dc0264173821a025402d80850286029a035c41500d505c6237807e82cb099c3b5416386d60b920b0c4cd094105761e581e282b714342504159890e02e204ac3750129054e0a1810882a31804174860a8223055c24f835f0ae9006612b823d06ae09a4243848d0032134a058c0b10221028605880a080d302c4034406f816201ba002c0b10009053e058825c817f02c405f414d816206e206fc0b101bd051605882cc828702c4184413f81620b2a064c0b1019104ce058828481c302c407040c38162030a098c0b1028904be0588142825b02c4227412b81620e7a094c0b10719005e00b80b181621572057c409015d046615581e281bb0dcc06e84a8815b12fc056407f84ca01fa04fc22b013d045e1fb82c6822709341d1409f8466027a088c37300de1292087c49507e9042e126828a8207097c1ca403986ba00e207fc0b3083503de106823d0582127207ac357071d034e1f182688163034c088810f01f2058c1ed80b081db04dc16b40d382c201dc058c56306721592056c3ed015a128c19e83470e8608941f340ad844208ac3a1834107cd028616584b680d711ac0354081841a06d203fc4190979010e229804280fb187c23185d680f706a4089830880f306dc10a81dc80e305c4135406f88d6119c1c6406d89da00c201cc23b007200c2035c373094d01a603a8071002d019e2668065841a108a031c22f044a076202bc23b09dd015612f80d5042a088a018c23b0061014609f8154809f090c0bd8100800300041198227030901061328040809b0ba41bc404b84be080a024c24d07fe0eda022c24d00f5010620c81a8807f095c11b80a108d900e62a780fe806f0dcc1a8403581ea0552019c215072900c612b8268803b091c274854d0592076a00dc375095900161e587a48003001400d84f90002020401886a503aa1af42448481003900c6243848f003b1afc1df86ba803700041d482790466089c01a801b000202040ea803109f2012415b82b5055600cc15a82b709f2012400e8487091e109c362865b079a012a01ac1cb026500ce24b867b0d4e195435184c5079a1a4c033827a803b123c363401b800209e400d83a900660d0c1a6830f02fa0b4c16881588037000413c8233044e006c0be82d3034d006e0008081044e08c41464005803a) (ReplayFast.packedGroup 6 0x41c23780e701ca084c01d4019815e16940578019015a003419b85ae8033016405785b5003216dc2c8856b006a0cdc2d585af017702b40b280b985e602de136815c815f02bc0d680590b2500661ab801881630db40a940af80b206b40e383370b3a0024056c3330039002617980d7012a002422e405986660162055c36309220654016845909bd026e1278234812306f405e80aa80d712fc056809100d5013e201804e80d702b425f8185025a0fe404d8130808712fc0358042814302ec0608016813704fc0df4097888a0844026409186fe1054050408d84920a6a043c4bf009202b40f78097078a04ba03dc11f092e092414d816b04c206dc0c68125024604fc06f82d9030e043200dc2d905ea105400d4079845e08940ee4019847a095c00c80f50a1e154c2a6810909a5019e11c82370b25019620b813a80bf15bc01a859480b3000400e404d8476034a012c0250121010e25f80ad0496010c097833f076e0fe4098806f0609010e125812f081900de23181f2806717e41f5859a805f177c17485e0800b13240028244803710440944015892e00da009c3730711003e00a800f00260382002c241047e189a000c01b0066001400085df005e006c019815f0bd215c4123835304921784021836b009a17ac29385290aa613a42a6804703b6044439d85a680870dd4019802f023a0162017c01b008600cc14783c909820dcc03f802f02d2017c020406186ea035c047405f81620c2a021c01b00660f24260801b00ca00ce000810e801b0d9c021400b867217da000c00b003605a412480d7004e0dd4047812303060002005c0010802003400d800501ae0dd40058447032200cc192834d05f2017c13780788067009c12483cb00c20a240338105087a00cc3c484d680f3097c05c400b8002006c002844701ae026c09b840105de036c16b800b00cf009c124876b00ce08ac395405f88be03441078178801b006c000800502ca017c006844704de01ba02fc16d0709003605880d700be026c09b80db05de0b5c005c08d014d000606b801b004e0dd400082f30f4e0c941e5807904c6023c3b5800d001602fc0f1407981ae0dd400082f3064a1e9c00d80c5049201641e484c10012018403c807b042a040a03cc0d706ea1e9c1798325079605741d9876b089208a43a981e080b3019400d400181ae006c0138375049201640b4828f04c6023c000876b05fe0304185813308aa02c439f837d00f215241d6832880b30d4c00d805905ce021c05780c908be0d540a78497016202da064c2e701ae07bc22e832905f20ac414380c906a6053c0cd82f6815f006c043805905ce035c1a9847b0852109c057845f016e0d540a740d182e2053c03684d2816f09240b2826708ce11ac21e830b0f1a08bc09282e0815f0b6404d81370652130426c8287052604ba043c2f100b3035c1a9801b088e064404380b7015e097c1d980590205021e043801a818f180c174860c816f0d4c10a80af82b605e40b0814e810f09240b2843d015d00be259802e800b0d94179800480f70f2c124847508920e2c0dd81e1083e048c16f82ab08650196179845d01ae02541e58027049205940588467087a016c0c5878902e604940be8128800b0dd403d82f3018a035c22e8761000a0252004c14b00ee0022029c3c10651013e1b4814c805f045c037401b805e0d4c00d85bb0ae2178411f83370bc60bcc02785270a521d1c274854d09d60404059808904da177c15e82e90e5e17a41b3830f06ce093406b812b00a6021a027c36b009a008613685de8037008400d80c706ce093408d401b81a202dc027802105e60d4c01781550a4e14bc3a384cd00ca055c04c826d003609fc0ac81130c0105661b582bd05d20b920aac36b009a044c1368600822708dc1368211088a03dc06985cf04ae037430140d1816e013c017802101a214bc2668065094215bc06e858081a30dac1a9826d009a15d205bc56d009e00841a9802f016e172406385cb04da16fc0aa80010b49031e0688020816f0dac13685bf009a14bc2668057003216e406e85ca809f150c2bb85c100420bcc1a98375009e182c24a824d06ce0d4400d845d0796117c08984bf0c1a031c0ac404f846e111407b80d308ba174412b846f0c190086027836b02c605c405b817f0a5214bc27484cd084a065c250861500420c720bfc36b06a601340ad8181066e008611b8211000212fc2d780210c2902de1a980b70a1e01940bc833706ea1284234818904aa0e2420c85ae82e30cdc2bc4163866e170a027c5770c0a170421284e90a1e150c027846882570bcc0b2809902c609fc00d411b81ae0ffc00080870675044e0bf812a81a30d9c25f8112805f0d4c06885dd0b7615c42f082eb06d60de429484e90a9a10942f1811b005e17a2068c171033e0dd40cc8065033a0bac06885cd071211a420c82550b5106760ac85d108d2183412a8389083216b20ccc1a105ce0d4c28784e905f61c6404480b3033a0ba417585ed033210043ad80d7012a116c1a582bf000906862b982eb0aed067e2de82eb0b8105c60b8819f005e111a0cfc353033a0dac1bc85290a5e02dc26682f300ca05740abc1650766055c2ed419d867217ba0b8c3390b79042e1b98170805f0ffc1b3824d008a0cec25f80d7010e000612682630002042c029802f0ed5066e204842c82bb))) (q (ReplayFast.packedGroup 6 0x1411d800d00aa117c00780390029003e000800508a2000c019400180220064002823b001a00a4129803b00ae143428784e90002124404b8023009a00b40ed8397000e008422080b300f2003c00f802504da0e1400982750035003e00c80050052015c28784e90002076c0448253001a00b41f48097000e0e0c007401b81fa05dc26e81b3003601bc19a801c806706b40134011801e086400280110052094c00c8007012e0002018c0d5002a00dc0038019000a08ec0068031007e00cc0174017808e005a000c009000a003401a84bf003208ec0004035807a00ec0228367004201242208019000a00a401a8081000d00ee002803b003100f6002801904760034000840f001500ee11d800d0003001400a8001007300bc01bc371002d00d604a804300420cbc00e40038216007419780210006050c1978021066a09c40094033803a117c22d4025804a022c00c4031800a00840188019016a001a018c00d002a006401c8020805f095c159402b892e01ec25d808c801b0014006820f005100360068005001e06dc105801904be07b41b7813d004e06b400f8249023e02740c68691088204bc059830d00110006000807c805300042eb4027800216ca012c0010bfd00860008610803f00042d04019800215f200bc0010c110056000861e802700042fa4011842e003e000858e801700042f3800b0b41003600085c70422179a005c1ad0b650026000861c800f00042e340058bce000602c80008007033c0484001800600041338377092e004c00380ad02ca035c06e82f3064a003c21e817b00b605cc08a80a7002a020c1b3809a8007002c0008013001a006405180a50186000c05680d701ba0bcc0ae80050022130c00b807700420332002c02f05ce001c105821b055a0fa40a8814704a6017c2e7400380020ddc00c8013015a035c179832502ba0abc056801900260bcc0ae829500020ddc06b832500fe11ac06e80a50146030c006800b01260bf400384c30416086c1ed8005040a04641388003002e02a401286d90dbe1ba4376803d003d00161838007000a0de41b580090ba2182c07b85c0800b0c1c00380050a5214bc2a684cd093a002421185d8804308bc1bd401980020594056400d881e0002005c0130176000600c8013066600740068307000e00141ba80d70f4e117c005800102a200bc12b84d30aae154c2a6849f00660ba42cc85bf0aea03f420984790155000600c801306660074006837501ae1e9c22f800b060e0d5400085de801b004c1b38333003a0bcc1ba80d7064a1e9c1e5845f0032002c1b6800706a600843b483b3005209441318449005e12bc1878067001a03fc2ab402186ea035c3d382f3064a0d9c24a82cf0796057402d8085058a0e2c13884750122005a00cc01306660074013801906ea035c3d3845f00160db41a980b90ed20ecc0148251095e09b42ad819300960082014c0d70ed209440f9402785e6098c05b876a8017168c2c0800b018e02c4013400b8016004a013c35900a2180a010c5d105d61732009c3370bc6004c19b859d035a16ba009c3370bc60cdc00980ad000e0d4c2e1840f0216184c3bc80f70ba5004e00980d702e20d6419b80070b3a18542e185e304ae128404b82110a1a184c0fd84df0aa617ec044844709a60bbc1b483fd08be03b2009c10f003a0cdc0038615007e170a006c569035a15aa003c1c3000e0062005c26d001500260c980010041001e0038009068a001c00482db01f2028c05080ad0026009c039802900550026003840f000e0034077800906b6050c01880ac8013001c0068037004e086401a8447001211ac1958273013d00de0038009006a0bb43a2800d014a028c0508219006e12ec1bd4037801a086413c400d800e002401a800d006e0434074803b00ca01043a780788077001c01b810d01d20034004803505da098c09a805d00f210dc0a28126806f028c05280a1098500d60db80d5042a032c08684c301460282015c06306f500261bb807e800f002401a81b70272085407980d50f2a050402a802b03be00a400380270f8500ae0db821501aa1e540a080550a2600ac013403580120854056800d81ae00ec0134009801202b4131876b004e0034018c2f304e20572006c00d02b600d404c4009806200241be80ad004f009c0304009801a00c4056821904c60dd406b876b004e002403083ef070e030403981210022078c19682f908aa0e640b34031815a063c1ad827700c1004603a80fa801b1254125800d036e035410a80cb05361e540b78141014202ba006c00d015a0864131837501ae1dac013808f018201cc261400d815a00340278053041600dc063802f0ace00c428683370aa600443194037801a132c0bc814f04b200da029c2630ed6029405180a1004e003406b80fb00d2111a027c00d01ae092c1f2804f07fa11340998071025202f421783bf00a502f61778446813f09942598467013d013e1bf8381009d027e04f8302815f098c071812f03b900d60b880350291000600085710bd200d42cb4099866e167201dc0c101f5006601d80190b4d00ee01d80190b75025625f815e8077006401d80ad02ca026406b802706ee125c21e810f012a05cc13f8405005e15c42f084cf057a177a01dc0190bd615c41ac825b0bc2102c19c85dd01e20cdc017826d0bc5004e13383b30026) (q (ReplayFast.packedGroup 2 0xdc017845f08c2007407380eb0025001e00680050032009c003801500da0022003c019004e001412a800b003e000411d800d01b2001a004c0170029001e004808700d6001c2128020801300340028009012e01341cb8007088202cc015400b82ea0004007801308a2000c005401380620002007c0010032) (ReplayFast.packedGroup 0 0x2001c002800308a1001600080110032001411d800d002a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14244 : (runProg 5 (evenMask 217) (s14244,get4 s14244 0) p14244).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h44 h60 h64 h76 h79 h80 h98 h103 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u80 (R u79 (R u76 Z804 76) 79) 80)
  have u72 := (R u80 (R u79 (R u76 Z808 76) 79) 80)
  have u96 := (R u80 (R u79 (R u76 Z809 76) 79) 80)
  have u112 := (R u80 (R u79 (R u76 Z810 76) 79) 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s14244 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1408,(R u120 Z2776 120),(R (R Z4874 u8 8) u72 72)⟩,⟨(R u65 Z227 65),Z1787,(R u60 (R u44 Z3055 44) 60),Z6216⟩,⟨(R Z695 u16 16),(R u44 Z2152 44),Z3547,Z7543⟩,⟨Z1140,(R u113 Z2507 113),(R (R (R Z4767 u8 8) u72 72) u78 78),Z1140⟩⟩,⟨⟨(R u1 Z40 1),(R u93 Z1484 93),(R u120 Z2868 120),(R (R Z4903 u8 8) u72 72)⟩,⟨(R (R Z325 u8 8) u15 15),Z1828,Z3197,Z6444⟩,⟨Z923,Z2235,Z3691,Z923⟩,⟨Z1193,(R u113 (R u98 Z2554 98) 113),(R (R (R Z4808 u8 8) u72 72) u112 112),Z1193⟩⟩,⟨⟨(R u1 Z92 1),(R u29 Z1507 29),Z2946,Z5522⟩,⟨(R u76 Z499 76),(R u109 Z1906 109),(R (R (R Z3313 u96 96) u112 112) u124 124),Z6656⟩,⟨Z980,(R u109 Z2315 109),Z3825,Z980⟩,⟨Z1304,(R u113 Z2604 113),(R (R (R Z4830 u8 8) u72 72) u103 103),Z1304⟩⟩,⟨⟨(R u65 Z130 65),(R u93 Z1592 93),(R u60 Z3005 60),Z6024⟩,⟨(R u79 Z551 79),Z1987,Z3417,Z6951⟩,⟨(R Z1036 u88 88),(R u45 Z2338 45),(R (R Z4003 u8 8) u72 72),(R Z1036 u88 88)⟩,⟨Z1358,(R u113 Z2713 113),(R (R (R (R Z4851 u8 8) u72 72) u96 96) u103 103),Z1358⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),Z1412,Z2787,(R (R (R (R Z4878 u8 8) u72 72) u103 103) u112 112)⟩,⟨Z247,Z1800,(R u60 (R u44 Z3066 44) 60),Z6260⟩,⟨(R u79 (R Z776 u77 77) 79),(R u98 Z2179 98),Z3595,Z7625⟩,⟨(R Z1145 u88 88),(R u113 Z2514 113),(R (R (R Z4789 u8 8) u20 20) u72 72),(R Z1145 u88 88)⟩⟩,⟨⟨(R u65 Z64 65),(R u93 Z1489 93),(R u120 Z2880 120),(R Z5158 u78 78)⟩,⟨Z406,(R u44 Z1838 44),Z3208,Z6516⟩,⟨Z932,(R Z2239 u108 108),Z3759,Z932⟩,⟨(R Z1198 u88 88),(R u113 (R u98 Z2558 98) 113),(R (R Z4816 u8 8) u72 72),(R Z1198 u88 88)⟩⟩,⟨⟨(R u1 Z102 1),(R u93 Z1531 93),Z2965,(R Z5543 u103 103)⟩,⟨(R (R Z534 u12 12) u15 15),Z1940,Z3325,Z6676⟩,⟨Z986,(R u109 Z2320 109),Z3868,Z986⟩,⟨Z1323,(R u113 Z2614 113),(R (R Z4836 u8 8) u72 72),Z1323⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z1629 u16 16) u64 64),Z3038,Z6068⟩,⟨(R u80 (R u76 Z592 76) 80),Z2032,Z3452,Z7180⟩,⟨(R u93 Z1070 93),(R u109 Z2363 109),(R (R (R Z4753 u8 8) u72 72) u78 78),(R u93 Z1070 93)⟩,⟨Z1369,Z2734,(R (R (R Z4857 u8 8) u72 72) u96 96),Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u60 Z1426 60),(R u120 Z2815 120),(R (R (R Z4884 u8 8) u72 72) u112 112)⟩,⟨(R (R Z295 u72 72) u78 78),(R Z1815 u97 97),(R u45 (R u29 Z3115 29) 45),Z6372⟩,⟨(R u113 (R u65 Z872 65) 113),Z2189,Z3619,Z7835⟩,⟨(R u24 Z1149 24),(R u49 Z2523 49),(R (R Z4799 u8 8) u72 72),(R u24 Z1149 24)⟩⟩,⟨⟨(R u98 (R u65 Z68 65) 98),(R u93 Z1495 93),(R u120 (R Z2890 u88 88) 120),(R Z5330 u20 20)⟩,⟨(R Z455 u77 77),Z1850,(R Z3235 u64 64),Z6580⟩,⟨(R Z958 u20 20),(R u44 Z2247 44),Z3793,(R Z958 u20 20)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R u49 Z2579 49),(R (R Z4820 u8 8) u72 72),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56)⟩⟩,⟨⟨(R u65 Z116 65),Z1553,Z2990,Z5968⟩,⟨(R u76 Z542 76),(R u98 Z1962 98),Z3351,Z6684⟩,⟨Z1019,(R u109 (R Z2328 u77 77) 109),Z3878,Z1019⟩,⟨Z1344,Z2626,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1344⟩⟩,⟨⟨(R u76 Z176 76),(R u98 Z1753 98),Z3045,Z6096⟩,⟨(R u76 Z599 76),(R (R (R Z2078 u72 72) u103 103) u112 112),Z3489,Z7312⟩,⟨(R u93 Z1083 93),(R u45 Z2396 45),(R (R (R (R Z4757 u8 8) u72 72) u78 78) u96 96),(R u93 Z1083 93)⟩,⟨Z1380,(R u120 Z2764 120),(R (R Z4861 u8 8) u72 72),Z1380⟩⟩⟩,⟨⟨⟨Z35,(R u76 Z1453 76),(R u120 Z2822 120),(R (R Z4892 u8 8) u72 72)⟩,⟨Z300,Z1824,(R u109 (R u93 Z3150 93) 109),Z6428⟩,⟨(R Z904 u20 20),Z2209,Z3649,(R Z904 u20 20)⟩,⟨(R u24 Z1158 24),(R u113 Z2550 113),(R (R Z4804 u8 8) u72 72),(R u24 Z1158 24)⟩⟩,⟨⟨Z88,(R u29 Z1502 29),(R u113 Z2928 113),(R Z5380 u20 20)⟩,⟨(R Z483 u12 12),(R u98 Z1860 98),Z3260,Z6596⟩,⟨Z967,(R u60 (R u44 Z2259 44) 60),Z3800,Z967⟩,⟨(R u93 Z1286 93),(R u49 Z2590 49),(R (R Z4826 u8 8) u72 72),(R u93 Z1286 93)⟩⟩,⟨⟨(R u65 Z126 65),(R u29 Z1566 29),(R Z2995 u124 124),Z6000⟩,⟨(R u76 Z546 76),Z1978,Z3359,Z6756⟩,⟨Z1029,(R u45 Z2333 45),Z3885,Z1029⟩,⟨Z1354,(R u120 Z2661 120),(R (R Z4847 u8 8) u72 72),Z1354⟩⟩,⟨⟨(R Z190 u72 72),(R u98 (R Z1761 u97 97) 98),(R Z3049 u124 124),Z6184⟩,⟨(R u80 (R u76 Z608 76) 80),(R u109 Z2121 109),Z3503,Z7531⟩,⟨(R u24 Z1107 24),(R (R Z2459 u16 16) u64 64),(R (R (R Z4761 u8 8) u72 72) u78 78),(R u24 Z1107 24)⟩,⟨Z1395,(R u120 Z2771 120),(R (R (R Z4868 u8 8) u72 72) u103 103),Z1395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1409,Z2777,(R (R Z4875 u8 8) u72 72)⟩,⟨(R u65 Z232 65),Z1788,(R u60 (R u44 Z3060 44) 60),Z6220⟩,⟨(R u80 (R u79 Z755 79) 80),Z2155,Z3550,Z7544⟩,⟨(R Z1142 u88 88),(R u113 Z2508 113),(R (R (R Z4784 u8 8) u20 20) u72 72),(R Z1142 u88 88)⟩⟩,⟨⟨(R u1 Z41 1),(R u93 Z1485 93),(R u120 Z2871 120),(R (R Z5078 u20 20) u78 78)⟩,⟨(R u79 Z340 79),(R u44 Z1835 44),Z3205,Z6500⟩,⟨Z926,(R Z2236 u108 108),Z3739,Z926⟩,⟨(R Z1195 u88 88),(R u113 Z2555 113),(R (R Z4812 u8 8) u72 72),(R Z1195 u88 88)⟩⟩,⟨⟨(R u1 Z99 1),(R u29 Z1508 29),(R u60 Z2958 60),Z5526⟩,⟨(R u76 Z500 76),(R u109 Z1917 109),Z3317,Z6660⟩,⟨Z983,(R u109 Z2316 109),Z3854,Z983⟩,⟨Z1307,(R u113 Z2605 113),(R (R Z4831 u8 8) u72 72),Z1307⟩⟩,⟨⟨Z141,(R u93 (R u79 Z1593 79) 93),(R u60 Z3006 60),Z6036⟩,⟨(R u79 Z555 79),Z1996,Z3422,Z7029⟩,⟨(R Z1038 u88 88),(R u45 Z2339 45),(R (R Z4010 u8 8) u72 72),(R Z1038 u88 88)⟩,⟨Z1359,(R u113 Z2719 113),(R (R (R Z4852 u8 8) u72 72) u96 96),Z1359⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1413,Z2807,(R (R (R Z4881 u8 8) u72 72) u103 103)⟩,⟨Z267,(R (R Z1812 u97 97) u103 103),(R u60 Z3067 60),Z6272⟩,⟨(R u49 (R u1 Z840 1) 49),(R u98 Z2180 98),Z3613,Z7725⟩,⟨Z1146,(R u113 Z2515 113),(R (R (R Z4792 u8 8) u20 20) u72 72),Z1146⟩⟩,⟨⟨(R u98 (R u65 Z65 65) 98),(R u93 Z1490 93),(R u120 Z2883 120),(R Z5163 u78 78)⟩,⟨(R u1 Z408 1),(R u98 Z1845 98),Z3209,Z6520⟩,⟨Z933,(R Z2240 u108 108),Z3762,Z933⟩,⟨(R Z1199 u88 88),Z2575,(R (R Z4817 u8 8) u72 72),(R Z1199 u88 88)⟩⟩,⟨⟨(R u1 Z103 1),(R u93 Z1533 93),Z2978,(R Z5606 u96 96)⟩,⟨(R Z536 u12 12),(R u98 Z1951 98),Z3337,Z6680⟩,⟨Z988,(R u109 Z2322 109),Z3873,Z988⟩,⟨Z1327,(R u113 Z2615 113),(R (R Z4837 u8 8) u72 72),Z1327⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R u49 (R u1 Z1675 1) 49),Z3042,Z6080⟩,⟨(R u76 Z594 76),Z2035,Z3454,Z7207⟩,⟨(R u93 Z1076 93),(R u45 Z2384 45),(R (R (R Z4754 u8 8) u72 72) u78 78),(R u93 Z1076 93)⟩,⟨Z1370,Z2754,(R (R (R Z4858 u8 8) u72 72) u96 96),Z1370⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1441,(R u120 Z2817 120),(R (R Z4887 u8 8) u72 72)⟩,⟨(R (R Z297 u72 72) u78 78),(R (R Z1817 u97 97) u103 103),(R u45 (R u29 Z3121 29) 45),Z6408⟩,⟨(R u113 (R u65 Z875 65) 113),(R u44 Z2197 44),Z3642,Z7844⟩,⟨(R u24 Z1152 24),(R u49 Z2524 49),(R (R Z4800 u8 8) u72 72),(R u24 Z1152 24)⟩⟩,⟨⟨(R u65 Z69 65),(R u93 Z1497 93),(R u120 (R Z2891 u88 88) 120),(R Z5356 u20 20)⟩,⟨Z459,Z1854,Z3242,Z6584⟩,⟨(R Z959 u20 20),(R u60 (R u44 Z2248 44) 60),Z3794,(R Z959 u20 20)⟩,⟨Z1254,(R u49 Z2587 49),(R (R (R Z4821 u8 8) u72 72) u112 112),Z1254⟩⟩,⟨⟨(R u65 Z117 65),(R u29 Z1554 29),Z2991,Z5980⟩,⟨(R u79 (R u76 Z543 76) 79),(R u98 Z1963 98),Z3352,Z6692⟩,⟨Z1023,(R u45 Z2330 45),Z3880,Z1023⟩,⟨Z1347,Z2628,(R (R Z4842 u8 8) u72 72),Z1347⟩⟩,⟨⟨(R u76 Z181 76),(R u98 Z1754 98),(R Z3046 u124 124),Z6108⟩,⟨(R u80 (R u76 Z602 76) 80),(R u109 Z2110 109),Z3493,Z7390⟩,⟨Z1091,(R u109 Z2420 109),(R (R (R Z4758 u8 8) u72 72) u78 78),Z1091⟩,⟨Z1388,Z2768,(R (R Z4862 u8 8) u72 72),Z1388⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z1461 u96 96) u124 124),Z2828,(R (R Z4893 u8 8) u72 72)⟩,⟨(R (R Z321 u8 8) u15 15),Z1825,(R u109 (R u93 Z3151 93) 109),Z6432⟩,⟨(R Z906 u20 20),Z2229,Z3651,(R Z906 u20 20)⟩,⟨Z1167,(R u113 (R u98 Z2551 98) 113),(R (R (R Z4805 u8 8) u72 72) u103 103),Z1167⟩⟩,⟨⟨(R u1 Z89 1),(R u29 Z1503 29),(R u113 Z2933 113),(R Z5381 u20 20)⟩,⟨(R u76 Z488 76),(R Z1869 u108 108),Z3261,Z6608⟩,⟨Z969,(R u45 Z2312 45),Z3818,Z969⟩,⟨(R u93 Z1287 93),(R u49 Z2591 49),(R (R (R Z4827 u8 8) u72 72) u96 96),(R u93 Z1287 93)⟩⟩,⟨⟨(R u65 Z127 65),(R u29 Z1568 29),(R Z2996 u124 124),Z6008⟩,⟨(R u76 Z547 76),Z1982,Z3382,Z6798⟩,⟨Z1030,(R u45 Z2335 45),Z3886,Z1030⟩,⟨Z1355,(R u120 Z2673 120),(R (R Z4848 u8 8) u72 72),Z1355⟩⟩,⟨⟨Z194,(R u98 (R Z1762 u97 97) 98),(R Z3050 u124 124),Z6192⟩,⟨(R (R u76 Z615 76) u108 108),(R u109 Z2122 109),Z3505,Z7540⟩,⟨(R u24 Z1111 24),(R u49 Z2491 49),(R (R (R Z4762 u8 8) u72 72) u78 78),(R u24 Z1111 24)⟩,⟨Z1396,(R u120 Z2773 120),(R (R Z4869 u8 8) u72 72),Z1396⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z1410,Z2780,(R (R (R Z4876 u8 8) u72 72) u103 103)⟩,⟨(R u65 Z233 65),Z1789,(R u60 Z3061 60),Z6244⟩,⟨(R u80 (R u79 Z758 79) 80),(R u98 Z2170 98),Z3566,(R Z7545 u64 64)⟩,⟨(R Z1143 u88 88),(R u113 Z2511 113),(R (R (R Z4785 u8 8) u20 20) u72 72),(R Z1143 u88 88)⟩⟩,⟨⟨(R u1 Z43 1),(R u93 Z1486 93),(R u120 Z2872 120),(R Z5100 u78 78)⟩,⟨(R u79 Z343 79),(R u44 Z1836 44),Z3206,Z6504⟩,⟨Z927,(R Z2237 u108 108),Z3756,Z927⟩,⟨(R Z1196 u88 88),(R u113 (R u98 Z2556 98) 113),(R (R Z4813 u8 8) u72 72),(R Z1196 u88 88)⟩⟩,⟨⟨(R u1 Z100 1),(R u29 Z1509 29),(R u60 Z2959 60),(R Z5527 u112 112)⟩,⟨(R u76 Z501 76),(R (R Z1920 u97 97) u103 103),Z3319,Z6668⟩,⟨Z984,(R u109 Z2318 109),Z3861,Z984⟩,⟨Z1317,(R u113 Z2612 113),(R (R Z4832 u8 8) u72 72),Z1317⟩⟩,⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R u93 Z1594 93),(R u60 Z3009 60),Z6052⟩,⟨(R u79 Z556 79),Z1999,Z3427,Z7087⟩,⟨(R Z1040 u88 88),(R u109 Z2360 109),(R (R (R Z4030 u8 8) u72 72) u112 112),(R Z1040 u88 88)⟩,⟨Z1360,(R u113 Z2720 113),(R (R (R Z4853 u8 8) u72 72) u96 96),Z1360⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),Z1414,(R Z2809 u56 56),(R (R (R Z4882 u8 8) u72 72) u103 103)⟩,⟨Z283,(R (R Z1813 u97 97) u103 103),(R u60 (R u44 Z3068 44) 60),Z6280⟩,⟨(R u49 (R u1 Z846 1) 49),(R u98 Z2182 98),Z3614,Z7789⟩,⟨(R Z1147 u88 88),(R u113 (R Z2521 u97 97) 113),(R (R (R Z4793 u8 8) u20 20) u72 72),(R Z1147 u88 88)⟩⟩,⟨⟨(R u65 Z66 65),(R u93 Z1492 93),(R u120 (R Z2888 u88 88) 120),(R Z5317 u20 20)⟩,⟨(R u65 Z434 65),(R u98 Z1847 98),Z3211,Z6528⟩,⟨Z934,Z2241,Z3763,Z934⟩,⟨(R u24 Z1203 24),(R u49 Z2576 49),(R (R (R Z4818 u8 8) u72 72) u103 103),(R u24 Z1203 24)⟩⟩,⟨⟨(R u1 Z104 1),(R u93 Z1535 93),Z2979,Z5666⟩,⟨(R u79 (R u76 Z539 76) 79),(R u98 Z1956 98),Z3339,Z6681⟩,⟨Z1017,(R u109 Z2323 109),Z3874,Z1017⟩,⟨Z1330,(R u113 Z2616 113),(R (R Z4839 u8 8) u72 72),Z1330⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R u98 Z1749 98),Z3043,Z6088⟩,⟨(R u80 (R u76 Z596 76) 80),(R (R Z2053 u8 8) u56 56),Z3456,Z7266⟩,⟨(R u93 Z1077 93),(R u45 Z2385 45),(R (R (R Z4755 u8 8) u72 72) u78 78),(R u93 Z1077 93)⟩,⟨Z1374,(R u120 Z2762 120),(R (R Z4859 u8 8) u72 72),Z1374⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u76 Z1442 76),(R u120 Z2818 120),(R (R Z4888 u8 8) u72 72)⟩,⟨(R Z298 u78 78),Z1818,(R u109 (R u93 Z3141 93) 109),Z6416⟩,⟨(R u113 (R u65 Z876 65) 113),(R u44 Z2198 44),Z3645,Z7846⟩,⟨(R u24 Z1154 24),(R u49 Z2526 49),(R (R Z4801 u8 8) u72 72),(R u24 Z1154 24)⟩⟩,⟨⟨(R u98 (R u65 Z70 65) 98),(R u93 (R Z1499 u77 77) 93),(R u120 (R Z2892 u88 88) 120),(R (R Z5374 u20 20) u103 103)⟩,⟨Z478,(R u98 Z1856 98),Z3258,Z6588⟩,⟨(R Z960 u20 20),(R u60 (R u44 Z2250 44) 60),Z3795,(R Z960 u20 20)⟩,⟨(R u29 Z1255 29),(R u49 Z2588 49),(R (R Z4824 u8 8) u72 72),(R u29 Z1255 29)⟩⟩,⟨⟨(R u65 Z118 65),(R u29 Z1555 29),(R Z2993 u124 124),Z5988⟩,⟨(R u79 (R u76 Z544 76) 79),(R u98 Z1969 98),Z3353,Z6696⟩,⟨Z1024,(R u45 Z2331 45),Z3881,Z1024⟩,⟨Z1348,(R (R Z2651 u20 20) u56 56),(R (R Z4843 u8 8) u72 72),Z1348⟩⟩,⟨⟨(R u76 Z182 76),(R u98 Z1755 98),(R Z3047 u124 124),Z6136⟩,⟨(R u80 (R u76 Z603 76) 80),(R u109 Z2115 109),Z3495,Z7493⟩,⟨Z1095,(R u109 (R u79 Z2421 79) 109),(R (R (R Z4759 u8 8) u72 72) u78 78),Z1095⟩,⟨Z1391,Z2769,(R (R (R Z4863 u8 8) u72 72) u112 112),Z1391⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u29 Z1473 29),Z2831,(R (R (R Z4896 u8 8) u72 72) u112 112)⟩,⟨(R Z323 u8 8),(R u44 Z1826 44),(R Z3181 u64 64),Z6436⟩,⟨(R Z907 u20 20),Z2232,Z3680,(R Z907 u20 20)⟩,⟨Z1187,(R u113 Z2552 113),(R (R Z4806 u8 8) u72 72),Z1187⟩⟩,⟨⟨(R u1 Z90 1),(R u29 Z1504 29),(R u113 Z2934 113),(R Z5432 u96 96)⟩,⟨(R u76 Z489 76),(R u45 Z1873 45),Z3263,Z6620⟩,⟨Z971,(R u109 Z2313 109),Z3823,Z971⟩,⟨(R u93 Z1292 93),(R u113 Z2602 113),(R (R Z4828 u8 8) u72 72),(R u93 Z1292 93)⟩⟩,⟨⟨(R u65 Z128 65),(R u93 Z1590 93),(R Z2998 u124 124),Z6016⟩,⟨(R u76 Z548 76),Z1983,Z3384,Z6876⟩,⟨Z1031,(R u45 Z2336 45),(R (R (R Z3986 u8 8) u20 20) u72 72),Z1031⟩,⟨Z1356,(R Z2678 u124 124),(R (R (R Z4849 u8 8) u72 72) u96 96),Z1356⟩⟩,⟨⟨(R u1 Z195 1),(R u98 (R Z1763 u97 97) 98),Z3051,Z6200⟩,⟨(R u45 (R u29 Z628 29) 45),Z2136,Z3506,Z7541⟩,⟨Z1127,(R u49 Z2497 49),(R (R (R (R Z4763 u8 8) u72 72) u78 78) u112 112),Z1127⟩,⟨Z1406,(R u120 Z2774 120),(R (R Z4870 u8 8) u72 72),Z1406⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1411,Z2785,(R (R (R Z4877 u8 8) u72 72) u103 103)⟩,⟨(R Z244 u77 77),Z1799,(R u60 (R u44 Z3062 44) 60),Z6252⟩,⟨(R u79 Z767 79),(R u98 Z2171 98),Z3589,Z7559⟩,⟨(R Z1144 u88 88),(R u113 Z2512 113),(R (R (R (R Z4788 u8 8) u20 20) u72 72) u96 96),(R Z1144 u88 88)⟩⟩,⟨⟨(R u65 Z62 65),(R u93 Z1488 93),(R u120 Z2874 120),(R (R Z5146 u78 78) u96 96)⟩,⟨(R (R Z349 u72 72) u103 103),Z1837,Z3207,Z6512⟩,⟨Z930,(R Z2238 u108 108),Z3758,Z930⟩,⟨(R Z1197 u88 88),(R u113 Z2557 113),(R (R (R Z4815 u8 8) u72 72) u96 96),(R Z1197 u88 88)⟩⟩,⟨⟨(R u1 Z101 1),(R u29 Z1510 29),(R u60 Z2962 60),Z5531⟩,⟨(R (R Z533 u12 12) u15 15),Z1924,Z3320,(R Z6672 u64 64)⟩,⟨Z985,(R u109 Z2319 109),Z3866,Z985⟩,⟨Z1321,(R u113 Z2613 113),(R (R (R Z4833 u8 8) u72 72) u112 112),Z1321⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),(R u93 (R u79 Z1595 79) 93),Z3037,Z6060⟩,⟨(R u79 Z557 79),Z2030,Z3451,Z7165⟩,⟨(R Z1041 u88 88),(R u109 Z2361 109),(R (R (R (R Z4752 u8 8) u20 20) u72 72) u78 78),(R Z1041 u88 88)⟩,⟨Z1368,Z2731,(R (R (R (R Z4854 u8 8) u72 72) u96 96) u112 112),Z1368⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u60 Z1420 60),(R Z2810 u56 56),(R (R Z4883 u8 8) u72 72)⟩,⟨Z292,(R (R Z1814 u97 97) u103 103),(R u60 (R u44 Z3072 44) 60),Z6288⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z2185 u108 108),Z3615,Z7810⟩,⟨Z1148,Z2522,(R (R (R (R Z4794 u8 8) u20 20) u72 72) u112 112),Z1148⟩⟩,⟨⟨(R u65 Z67 65),(R u93 Z1493 93),(R u120 (R Z2889 u88 88) 120),(R Z5328 u20 20)⟩,⟨(R u65 Z447 65),(R u98 Z1848 98),(R Z3234 u64 64),Z6572⟩,⟨(R Z957 u20 20),(R u60 (R u44 Z2245 44) 60),Z3764,(R Z957 u20 20)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R u49 Z2578 49),(R (R Z4819 u8 8) u72 72),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56)⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1552 u78 78) u96 96),Z2989,Z5960⟩,⟨(R u76 Z541 76),(R u98 Z1957 98),Z3341,Z6683⟩,⟨Z1018,(R u109 Z2325 109),Z3875,Z1018⟩,⟨Z1335,(R u113 Z2617 113),(R (R Z4840 u8 8) u72 72),Z1335⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),(R u98 Z1750 98),Z3044,Z6092⟩,⟨(R u80 (R u76 Z597 76) 80),(R u120 Z2068 120),Z3488,Z7285⟩,⟨(R u93 Z1082 93),(R u45 Z2394 45),(R (R (R Z4756 u8 8) u72 72) u78 78),(R u93 Z1082 93)⟩,⟨Z1377,(R u120 Z2763 120),(R (R (R Z4860 u8 8) u72 72) u103 103),Z1377⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R u76 Z1447 76),(R u120 Z2820 120),(R (R (R Z4889 u8 8) u72 72) u112 112)⟩,⟨(R (R Z299 u72 72) u78 78),(R u44 Z1823 44),(R u109 (R u93 Z3147 93) 109),Z6420⟩,⟨Z883,(R u44 Z2199 44),Z3647,(R Z7848 u64 64)⟩,⟨(R u24 Z1155 24),(R u49 Z2531 49),(R (R (R Z4802 u8 8) u72 72) u96 96),(R u24 Z1155 24)⟩⟩,⟨⟨(R u98 (R u65 Z71 65) 98),(R u29 Z1501 29),(R u113 Z2921 113),(R Z5376 u20 20)⟩,⟨(R Z480 u12 12),(R u98 Z1857 98),Z3259,Z6592⟩,⟨Z962,(R u60 (R u44 Z2254 44) 60),Z3799,Z962⟩,⟨(R u93 Z1281 93),(R u49 Z2589 49),(R (R Z4825 u8 8) u72 72),(R u93 Z1281 93)⟩⟩,⟨⟨(R u65 Z125 65),(R u29 Z1557 29),(R Z2994 u124 124),Z5996⟩,⟨(R u79 (R u76 Z545 76) 79),Z1974,Z3357,Z6704⟩,⟨Z1025,(R u45 Z2332 45),Z3882,Z1025⟩,⟨Z1353,(R u120 Z2660 120),(R (R (R Z4844 u8 8) u72 72) u112 112),Z1353⟩⟩,⟨⟨(R u76 Z187 76),(R u98 Z1756 98),(R Z3048 u124 124),Z6148⟩,⟨(R u76 Z605 76),(R u109 Z2116 109),Z3498,Z7514⟩,⟨Z1105,(R u109 (R u79 Z2424 79) 109),(R (R (R (R Z4760 u8 8) u72 72) u78 78) u103 103),Z1105⟩,⟨Z1394,Z2770,(R (R Z4867 u8 8) u72 72),Z1394⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u29 Z1483 29),(R Z2839 u103 103),(R (R (R Z4897 u8 8) u72 72) u112 112)⟩,⟨(R (R Z324 u8 8) u15 15),(R u44 Z1827 44),(R Z3182 u64 64),Z6440⟩,⟨Z920,Z2233,Z3689,Z920⟩,⟨Z1192,(R u113 Z2553 113),(R (R Z4807 u8 8) u72 72),Z1192⟩⟩,⟨⟨(R u1 Z91 1),(R u29 Z1506 29),Z2942,Z5441⟩,⟨Z495,(R u109 Z1905 109),(R u120 Z3292 120),Z6624⟩,⟨Z979,(R u109 Z2314 109),Z3824,Z979⟩,⟨(R u93 Z1293 93),(R u113 Z2603 113),(R (R Z4829 u8 8) u72 72),(R u93 Z1293 93)⟩⟩,⟨⟨(R u65 Z129 65),(R u93 (R u79 Z1591 79) 93),Z2999,Z6020⟩,⟨(R u79 Z550 79),Z1984,Z3413,Z6909⟩,⟨Z1035,(R u45 Z2337 45),(R (R Z3991 u8 8) u72 72),Z1035⟩,⟨Z1357,(R u49 Z2682 49),(R (R (R Z4850 u8 8) u72 72) u96 96),Z1357⟩⟩,⟨⟨(R u65 Z221 65),Z1765,(R u60 Z3054 60),Z6212⟩,⟨(R Z694 u16 16),Z2146,Z3545,Z7542⟩,⟨Z1138,(R u113 Z2506 113),(R (R (R Z4766 u8 8) u72 72) u78 78),Z1138⟩,⟨Z1407,(R u120 Z2775 120),(R (R (R Z4871 u8 8) u72 72) u112 112),Z1407⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p14244 ok14244)
