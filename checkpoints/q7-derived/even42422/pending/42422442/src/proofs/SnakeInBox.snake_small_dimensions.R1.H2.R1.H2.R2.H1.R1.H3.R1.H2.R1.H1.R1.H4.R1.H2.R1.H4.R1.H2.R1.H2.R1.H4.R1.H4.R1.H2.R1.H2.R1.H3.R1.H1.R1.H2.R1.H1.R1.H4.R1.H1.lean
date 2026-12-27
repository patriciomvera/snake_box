import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s34460 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136905775308983) (lf 90169080578056) (lf 57349)) (node (lf 11068532865973856010252) (lf 116561319460899) (lf 107763280150566) (lf 11068532865973856010252)) (node (lf 114912455598217) (lf 1135039058432458864) (lf 114912455598217) (lf 114912455598217)) (node (lf 12986944728738600517712) (lf 9372026947921477763116) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7305658333200028598407) (lf 115457101795695841518534718) (lf 8707800028486463782924) (lf 7305658333200028598407)) (node (lf 9002857884217955877012) (lf 12214362166) (lf 9076843033735778336848) (lf 9002857884217955877012)) (node (lf 12322920488879407022094) (lf 1080973869248479248) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 7449927719) (lf 1130517864806744072) (lf 7449927719) (lf 7449927719))) (node (node (lf 1204243) (lf 3309863) (lf 7969876223440722624526) (lf 1204243)) (node (lf 1564843) (lf 109964249595934) (lf 1564843) (lf 1564843)) (node (lf 119311307415701) (lf 116560312827956) (lf 119311307415701) (lf 119311307415701)) (node (lf 130307900154029) (lf 1130531059885998102) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1573020) (lf 3539287) (lf 8560036930209727168534) (lf 1573020)) (node (lf 1630403) (lf 900827140743299136) (lf 1630403) (lf 1630403)) (node (lf 136903762026697) (lf 9150359765465805717532) (lf 136903762026697) (lf 136903762026697)) (node (lf 16577880275) (lf 1130537660848177232) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1204359) (lf 66528440295513) (lf 7969885227341442498568) (lf 1204359)) (node (lf 11142328842320922066958) (lf 107214061027344) (lf 7969930289725995352120) (lf 11142328842320922066958)) (node (lf 5167996939) (lf 12080021520) (lf 5167996939) (lf 5167996939)) (node (lf 942183) (lf 7896026217641687826484) (lf 942183) (lf 942183))) (node (node (lf 11476770955) (lf 3350935) (lf 7674512145478718750734) (lf 11476770955)) (node (lf 101717107859607) (lf 15033172035) (lf 130857453863016) (lf 101717107859607)) (node (lf 53331750395921) (lf 116558702215196) (lf 53331750395921) (lf 53331750395921)) (node (lf 66528037642343) (lf 1130494775330652172) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 117108525670547) (lf 3211577) (lf 9002947934765865107470) (lf 117108525670547)) (node (lf 4094074909) (lf 783720904101576748) (lf 4094074909) (lf 4094074909)) (node (lf 47834326425623) (lf 112163071557696) (lf 47834326425623) (lf 47834326425623)) (node (lf 1957999) (lf 1130534359494672422) (lf 1957999) (lf 1957999))) (node (node (lf 12148056197) (lf 3514795) (lf 8707754997987748134934) (lf 12148056197)) (node (lf 8412670170696942895236) (lf 954873085252239432) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1810587) (lf 9150548916650155622428) (lf 1810587) (lf 1810587)) (node (lf 112434528969722038816768052) (lf 1130538761970434152) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 4630618117) (lf 136905641107641) (lf 9003074032256896827400) (lf 4630618117)) (node (lf 1974447) (lf 116561319460880) (lf 8560226106682844512324) (lf 1974447)) (node (lf 100344237589254090412032012) (lf 1144000075715018768) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1990851) (lf 9150666030031676768320) (lf 1990851) (lf 1990851))) (node (node (lf 81000834017453136196747268) (lf 3375377) (lf 6125057700878335901710) (lf 81000834017453136196747268)) (node (lf 66524279136309) (lf 85766403506204) (lf 66524279136309) (lf 66524279136309)) (node (lf 5704933395) (lf 16643981342) (lf 5704933395) (lf 5704933395)) (node (lf 132506789388489) (lf 1130504671069667342) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10256777044239291965458) (lf 3260741) (lf 6124994653782087483412) (lf 10256777044239291965458)) (node (lf 4362592311) (lf 864786796906020910) (lf 4362592311) (lf 4362592311)) (node (lf 135804653068439) (lf 116561923440716) (lf 135804653068439) (lf 135804653068439)) (node (lf 140203773485231) (lf 1130512371275055172) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1368229) (lf 3408241) (lf 7305658340891777351716) (lf 1368229)) (node (lf 48933166964805) (lf 1080976073842098252) (lf 48933166964805) (lf 48933166964805)) (node (lf 6241820749) (lf 1135002771930857502) (lf 6241820749) (lf 6241820749)) (node (lf 139104664330421) (lf 16846340214) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 2617319431) (lf 14020088513050675347548) (lf 6125057699778824273932) (lf 2617319431)) (node (lf 31339638579237) (lf 10469531676) (lf 8707800060372300988486) (lf 31339638579237)) (node (lf 130305886822541) (lf 918829986595848208) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638241477) (lf 8855446079352376918102) (lf 15638241477) (lf 15638241477))) (node (node (lf 3154255887) (lf 3522845) (lf 8560036925811680657422) (lf 3154255887)) (node (lf 499763) (lf 1116978477548462108) (lf 499763) (lf 499763)) (node (lf 64327403610133) (lf 98967723868206) (lf 64327403610133) (lf 64327403610133)) (node (lf 15772246187) (lf 1130494775867523092) (lf 15772246187) (lf 15772246187))) (node (node (lf 1269899) (lf 3359055) (lf 8707836061681529323540) (lf 1269899)) (node (lf 1581121) (lf 963869282075697204) (lf 1581121) (lf 1581121)) (node (lf 66526963769429) (lf 131956428636256) (lf 66526963769429) (lf 66526963769429)) (node (lf 132507192107241) (lf 1044943975603830854) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1400875) (lf 3187075) (lf 8707755005684329529380) (lf 1400875)) (node (lf 48933703852041) (lf 1135023667417153620) (lf 48933703852041) (lf 48933703852041)) (node (lf 1826911) (lf 1117024657037197342) (lf 1826911) (lf 1826911)) (node (lf 69826975260727) (lf 7231790284410349322248) (lf 69826975260727) (lf 69826975260727))))) (node (node (node (node (lf 286727) (lf 140204310323383) (lf 7231952413996934955016) (lf 286727)) (node (lf 15906218149) (lf 1597456) (lf 114360350015526) (lf 15906218149)) (node (lf 128107668971721) (lf 1144046255204073539) (lf 128107668971721) (lf 128107668971721)) (node (lf 1585320401323098192) (lf 8855256906177794457646) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 1188959098322862084) (lf 1148555360443678910) (lf 8707836057283482812428) (lf 1188959098322862084)) (node (lf 34638441930791) (lf 13087801408) (lf 129756331606096) (lf 34638441930791)) (node (lf 6510223437) (lf 1117024657037197328) (lf 6510223437) (lf 6510223437)) (node (lf 16040927463) (lf 1130531058946473992) (lf 16040927463) (lf 16040927463))) (node (node (lf 12013707411) (lf 3457325) (lf 107761669537806) (lf 12013707411)) (node (lf 1466523) (lf 116553870237726) (lf 1466523) (lf 1466523)) (node (lf 134704470204565) (lf 138550545711156) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104396091565) (lf 1130538756467507222) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1835200) (lf 3359067) (lf 9076545764274534137878) (lf 1835200)) (node (lf 55531042086981) (lf 1008911880586788928) (lf 55531042086981) (lf 55531042086981)) (node (lf 1117012018962530504) (lf 7527055294175667142684) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 2007157) (lf 1130531064315183192) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1335435) (lf 66528306077753) (lf 7969930263337716285448) (lf 1335435)) (node (lf 16040452267) (lf 100060054863888) (lf 118759604551736) (lf 16040452267)) (node (lf 13758980235) (lf 13690830864) (lf 13758980235) (lf 13758980235)) (node (lf 1892581) (lf 9150449851752004452406) (lf 1892581) (lf 1892581))) (node (node (lf 13624500363) (lf 3514795) (lf 6051207674188580175886) (lf 13624500363)) (node (lf 135801968418983) (lf 16107044931) (lf 134156257230956) (lf 135801968418983)) (node (lf 101553901350691461164236816) (lf 139648446742556) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 108807751488355205487820872) (lf 1130512367516958732) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 810733704834072708) (lf 3473723) (lf 8707836058382994440206) (lf 810733704834072708)) (node (lf 8389107741) (lf 918828892922937388) (lf 8389107741) (lf 8389107741)) (node (lf 103367511432038939215151126) (lf 131954281152576) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826572574767) (lf 16845684774) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 8412526040113556504708) (lf 3309923) (lf 8560226081394077073430) (lf 8412526040113556504708)) (node (lf 6912925767) (lf 1135017065582231619) (lf 6912925767) (lf 6912925767)) (node (lf 1826971) (lf 783720896249823262) (lf 1826971) (lf 1826971)) (node (lf 136905641320629) (lf 1130537662727225452) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 9463472261) (lf 1121531563521802424) (lf 135249057988616) (lf 9463472261)) (node (lf 16174817453) (lf 131952334995472) (lf 8560262135479863541828) (lf 16174817453)) (node (lf 114912724082885) (lf 105557411479568) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315726437) (lf 9298122893429356281928) (lf 7315726437) (lf 7315726437))) (node (node (lf 112711552966797) (lf 3522833) (lf 7674584203072756809742) (lf 112711552966797)) (node (lf 1405189058732695606) (lf 819740898585133084) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 16309215443) (lf 98967589650476) (lf 16309215443) (lf 16309215443)) (node (lf 136905372803273) (lf 936833944174329870) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 100065692762246) (lf 3211591) (lf 8560027921910960783380) (lf 100065692762246)) (node (lf 4228309039) (lf 918829992434565166) (lf 4228309039) (lf 4228309039)) (node (lf 9076798002144061571222) (lf 138552156323916) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1144046262788374702) (lf 1130531062973005892) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 12416508041) (lf 3539313) (lf 7305739405685070168100) (lf 12416508041)) (node (lf 57729796874311) (lf 1135019269370642508) (lf 57729796874311) (lf 57729796874311)) (node (lf 6241755165) (lf 963870381587218462) (lf 6241755165) (lf 6241755165)) (node (lf 9298276040563618382004) (lf 8707493781512778776584) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 2617434119) (lf 114852565098911132447113276) (lf 9076536751577721241612) (lf 2617434119)) (node (lf 64325255864341) (lf 1597470) (lf 118760544075846) (lf 64325255864341)) (node (lf 8707854109071898132620) (lf 1116988373152940048) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676901) (lf 9372081028500401651824) (lf 15906676901) (lf 15906676901))) (node (node (lf 95667109314694) (lf 3473695) (lf 9076545759876487626766) (lf 95667109314694)) (node (lf 516147) (lf 1144000075715338268) (lf 516147) (lf 516147)) (node (lf 102762974726248130400632900) (lf 112161863598126) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68726792478765) (lf 1130522263658627092) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10478164998020038606860) (lf 3244369) (lf 134150351650836) (lf 10478164998020038606860)) (node (lf 175926223028284) (lf 1116999922052169780) (lf 175926223028284) (lf 175926223028284)) (node (lf 12691900407449987498068) (lf 138554572243056) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16175194321) (lf 1130534361642156102) (lf 16175194321) (lf 16175194321))) (node (node (lf 11611234443) (lf 3416479) (lf 8560262117887677497380) (lf 11611234443)) (node (lf 114912455614661) (lf 1117010363385823299) (lf 114912455614661) (lf 114912455614661)) (node (lf 6510338079) (lf 1144050653250650142) (lf 6510338079) (lf 6510338079)) (node (lf 113039213253971786519593014) (lf 81372987424776) (lf 113039213253971786519593014) (lf 113039213253971786519593014))))) (node (node (node (node (lf 548883) (lf 9372063017957968232630) (lf 7305793433487435923464) (lf 548883)) (node (lf 1433647) (lf 10938990608) (lf 127554489745446) (lf 1433647)) (node (lf 8560262142083443769540) (lf 1144050657881211000) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15101305049) (lf 9298113871936450363438) (lf 15101305049) (lf 15101305049))) (node (node (lf 1188989885118226438) (lf 3162371) (lf 9076842996352382992396) (lf 1188989885118226438)) (node (lf 30239992635415) (lf 13691543628) (lf 8707908156658962727000) (lf 30239992635415)) (node (lf 7583965257) (lf 1144052852273938448) (lf 7583965257) (lf 7583965257)) (node (lf 16577847527) (lf 1130538755527983112) (lf 16577847527) (lf 16577847527))) (node (node (lf 1220629) (lf 3408175) (lf 8707754993589701623822) (lf 1220629)) (node (lf 2056347) (lf 131952334995486) (lf 2056347) (lf 2056347)) (node (lf 9002984002601856041108) (lf 112162400469046) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 130307497500845) (lf 16845668388) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1351843) (lf 3490139) (lf 9002839852772854530070) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 1116998271643877440) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 761939) (lf 9371729701549977747484) (lf 761939) (lf 761939)) (node (lf 68727329415221) (lf 1130538760896692312) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 7158066364012550996100) (lf 136905775554793) (lf 114358336749576) (lf 7158066364012550996100)) (node (lf 12819226767) (lf 109962102112272) (lf 134152767569976) (lf 12819226767)) (node (lf 42336231399437) (lf 16107044880) (lf 42336231399437) (lf 42336231399437)) (node (lf 1876131) (lf 8855401025763917086774) (lf 1876131) (lf 1876131))) (node (node (lf 42332338626571) (lf 3211529) (lf 7305586271203111387150) (lf 42332338626571)) (node (lf 7010591510958326464662) (lf 16644595832) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 132506252353737) (lf 12214255646) (lf 132506252353737) (lf 132506252353737)) (node (lf 13282196226605860044872) (lf 1130537656284774412) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 7822230220957683957892) (lf 3408193) (lf 8707908115977032499214) (lf 7822230220957683957892)) (node (lf 16980123837) (lf 1080971124496269356) (lf 16980123837) (lf 16980123837)) (node (lf 135804250415303) (lf 112163608428616) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523735143) (lf 1130522266074546232) (lf 8523735143) (lf 8523735143))) (node (node (lf 10847144912192639614982) (lf 3260777) (lf 118757322850326) (lf 10847144912192639614982)) (node (lf 127008023060679) (lf 1144024269602144328) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056395) (lf 1116987273641295902) (lf 2056395) (lf 2056395)) (node (lf 139104933028069) (lf 1130537662861443182) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 11074117765) (lf 1024123) (lf 7969633027961332547596) (lf 11074117765)) (node (lf 12282405043) (lf 136352529055760) (lf 9076843027138708570180) (lf 12282405043)) (node (lf 112713566560397) (lf 138546786844688) (lf 112713566560397) (lf 112713566560397)) (node (lf 7852630117) (lf 9372081006510169096264) (lf 7852630117) (lf 7852630117))) (node (node (lf 918828892453707914) (lf 3293461) (lf 9002749776382260445198) (lf 918828892453707914)) (node (lf 136901614297269) (lf 900827138327379996) (lf 136901614297269) (lf 136901614297269)) (node (lf 1744981) (lf 112161729380396) (lf 1744981) (lf 1744981)) (node (lf 9150666052579048063176) (lf 1130533258372415502) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 117659959222406) (lf 3424585) (lf 7674728321559367811092) (lf 117659959222406)) (node (lf 8523341871) (lf 1135002771931029550) (lf 8523341871) (lf 8523341871)) (node (lf 1777753) (lf 136353669906516) (lf 1777753) (lf 1777753)) (node (lf 62129856946281) (lf 13153894427) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1351817) (lf 3309941) (lf 9076626836764408348708) (lf 1351817)) (node (lf 57729259986953) (lf 963886874261880899) (lf 57729259986953) (lf 57729259986953)) (node (lf 16980386013) (lf 963875879145439262) (lf 16980386013) (lf 16980386013)) (node (lf 2023543) (lf 6051171642093026263048) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10134560903) (lf 1139548161054572732) (lf 7674674273965792755724) (lf 10134560903)) (node (lf 134702322573461) (lf 11677319203) (lf 130855172161606) (lf 134702322573461)) (node (lf 7449747527) (lf 1116991671687872528) (lf 7449747527) (lf 7449747527)) (node (lf 9003074085041038983332) (lf 1130484879457419272) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11678113926) (lf 3195173) (lf 7674674275065304383502) (lf 11678113926)) (node (lf 417835) (lf 95662008287262) (lf 417835) (lf 417835)) (node (lf 119311307530437) (lf 131953073193006) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129722466349) (lf 1130537656821645332) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12684861581) (lf 3391829) (lf 7305649325995941199894) (lf 12684861581)) (node (lf 1581245) (lf 900819991971561526) (lf 1581245) (lf 1581245)) (node (lf 123709622509781) (lf 139654889193596) (lf 123709622509781) (lf 123709622509781)) (node (lf 1085498367919587536) (lf 13288824902) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 8633859947400709554314) (lf 3539325) (lf 9003056033251550101540) (lf 8633859947400709554314)) (node (lf 119311039013063) (lf 1144031961552699459) (lf 119311039013063) (lf 119311039013063)) (node (lf 1040479) (lf 9297969755648862617644) (lf 1040479) (lf 1040479)) (node (lf 140204444672243) (lf 7674521149379438624776) (lf 140204444672243) (lf 140204444672243))))) (node (node (node (node (lf 1204357) (lf 2039929) (lf 8707745983091911983112) (lf 1204357)) (node (lf 61027123585063) (lf 94562496643088) (lf 7674728341350577111096) (lf 61027123585063)) (node (lf 8560262142083443769480) (lf 10469212176) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 843877) (lf 9150666020136072118318) (lf 843877) (lf 843877))) (node (node (lf 109960357789828) (lf 3285391) (lf 134149814779916) (lf 109960357789828)) (node (lf 101717107957911) (lf 14227767363) (lf 134154915053656) (lf 101717107957911)) (node (lf 7583965201) (lf 100066027552796) (lf 7583965201) (lf 7583965201)) (node (lf 16577781927) (lf 16845438984) (lf 16577781927) (lf 16577781927))) (node (node (lf 46731190509573) (lf 3424565) (lf 7969930266636251168782) (lf 46731190509573)) (node (lf 4362575917) (lf 138546787147806) (lf 4362575917) (lf 4362575917)) (node (lf 52232775721031) (lf 136351656640566) (lf 52232775721031) (lf 52232775721031)) (node (lf 8855504637150434525356) (lf 1130517866820010022) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10773348923200854310916) (lf 3408225) (lf 8560172038198548529174) (lf 10773348923200854310916)) (node (lf 125908377247941) (lf 1135014321366990912) (lf 125908377247941) (lf 125908377247941)) (node (lf 1827037) (lf 8855355975473992138780) (lf 1827037) (lf 1827037)) (node (lf 66528305913909) (lf 16846094424) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 2483101701) (lf 136905775456441) (lf 8707908112678497615880) (lf 2483101701)) (node (lf 1433773) (lf 112155286855696) (lf 8560181070686570725444) (lf 1433773)) (node (lf 59928820162573) (lf 783712100156669968) (lf 59928820162573) (lf 59928820162573)) (node (lf 1892515) (lf 9372026953419035902006) (lf 1892515) (lf 1892515))) (node (node (lf 42334217707533) (lf 3326217) (lf 8707538820807587446798) (lf 42334217707533)) (node (lf 9076653869361651826838) (lf 16913031292) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 131956429430984) (lf 14227767326) (lf 131956429430984) (lf 131956429430984)) (node (lf 136904835915977) (lf 698139315632504846) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 47830836371475) (lf 3547567) (lf 9076870019049658892302) (lf 47830836371475)) (node (lf 12684992669) (lf 1144008874291871788) (lf 12684992669) (lf 12684992669)) (node (lf 118211661586583) (lf 131954818023496) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507192090799) (lf 1130537659237564472) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 15503646887) (lf 3244397) (lf 130851950936086) (lf 15503646887)) (node (lf 8486466154191170060422) (lf 1008918477656555596) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6510321749) (lf 864786790262095902) (lf 6510321749) (lf 6510321749)) (node (lf 136905641205941) (lf 16846274670) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 13221798021) (lf 2089211) (lf 7674512144379207122956) (lf 13221798021)) (node (lf 16308953267) (lf 139648916504592) (lf 134153572876356) (lf 16308953267)) (node (lf 114912724033677) (lf 1116987273641295888) (lf 114912724033677) (lf 114912724033677)) (node (lf 7852564517) (lf 9298276018015710412876) (lf 7852564517) (lf 7852564517))) (node (node (lf 17043571204107) (lf 3391773) (lf 7231871352502177021966) (lf 17043571204107)) (node (lf 16711622837) (lf 954848888547205148) (lf 16711622837) (lf 16711622837)) (node (lf 64327135158293) (lf 131952938975276) (lf 64327135158293) (lf 64327135158293)) (node (lf 15906726091) (lf 10403037198) (lf 15906726091) (lf 15906726091))) (node (node (lf 221203) (lf 3440973) (lf 108861583835156) (lf 221203)) (node (lf 12819292335) (lf 900818892459933748) (lf 12819292335) (lf 12819292335)) (node (lf 53332287348809) (lf 131955757547606) (lf 53332287348809) (lf 53332287348809)) (node (lf 1657386792662171752) (lf 936857584546742342) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1908921) (lf 3277175) (lf 8560172045895129923620) (lf 1908921)) (node (lf 57730333745221) (lf 1080980471888609364) (lf 57730333745221) (lf 57730333745221)) (node (lf 14832803997) (lf 1135023662652096542) (lf 14832803997) (lf 14832803997)) (node (lf 69827109511255) (lf 8781289765007005958152) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 13355835527) (lf 14093884496544902529118) (lf 107761535320076) (lf 13355835527)) (node (lf 6936804533563976614036) (lf 12080930868) (lf 8707836094666878156880) (lf 6936804533563976614036)) (node (lf 7449665551) (lf 1116992771199516688) (lf 7449665551) (lf 7449665551)) (node (lf 7047274567) (lf 1130511267736879112) (lf 7047274567) (lf 7047274567))) (node (node (lf 44531361882121) (lf 3326245) (lf 9076626824669780443150) (lf 44531361882121)) (node (lf 1548459) (lf 105564055535646) (lf 1548459) (lf 1548459)) (node (lf 117112149942421) (lf 100067638165556) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104396091627) (lf 1130504671606538262) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10551960982613777399830) (lf 3359063) (lf 7231871356900223533078) (lf 10551960982613777399830)) (node (lf 581699) (lf 1135007169977540662) (lf 581699) (lf 581699)) (node (lf 136904298930391) (lf 7379472334386467536924) (lf 136904298930391) (lf 136904298930391)) (node (lf 111830139851395719213236274) (lf 1044949473161969744) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 59926403915789) (lf 3441023) (lf 134151425392676) (lf 59926403915789)) (node (lf 119310502125705) (lf 1135030264486920288) (lf 119310502125705) (lf 119310502125705)) (node (lf 17114603743) (lf 9150503889449974857772) (lf 17114603743) (lf 17114603743)) (node (lf 140204444672215) (lf 6789140484234552836104) (lf 140204444672215) (lf 140204444672215)))))) (node (node (node (node (node (lf 155653) (lf 140204310421719) (lf 7305658325498614562824) (lf 155653)) (node (lf 11611234469) (lf 286736) (lf 7674737338654227218470) (lf 11611234469)) (node (lf 128107668906181) (lf 1135039055815114819) (lf 128107668906181) (lf 128107668906181)) (node (lf 1585320401457348696) (lf 9298276000423524368428) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1122313) (lf 140204310388959) (lf 9076734909961325903884) (lf 1122313)) (node (lf 9002857885867424645268) (lf 13087719478) (lf 127557308317776) (lf 9002857885867424645268)) (node (lf 12322920488879004368910) (lf 1117004865827602448) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 7986798663) (lf 972862740790706184) (lf 7986798663) (lf 7986798663))) (node (node (lf 1543675923) (lf 3326247) (lf 8560172033800502018062) (lf 1543675923)) (node (lf 1564827) (lf 112161125400606) (lf 1564827) (lf 1564827)) (node (lf 134704738771093) (lf 117659824472116) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104396091621) (lf 1130533258909286422) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1835164) (lf 3178841) (lf 8707610882799672016918) (lf 1835164)) (node (lf 1663171) (lf 918839888039215168) (lf 1663171) (lf 1663171)) (node (lf 136904298930377) (lf 9371720694350722990108) (lf 136904298930377) (lf 136904298930377)) (node (lf 16577880243) (lf 13959913552) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1335431) (lf 66528440295481) (lf 8560181037701221892104) (lf 1335431)) (node (lf 11142328850567594852366) (lf 98966985670672) (lf 8560226100085774745656) (lf 11142328850567594852366)) (node (lf 876619) (lf 12214255632) (lf 876619) (lf 876619)) (node (lf 843843) (lf 9150404814656219037748) (lf 843843) (lf 843843))) (node (node (lf 13624254603) (lf 3416479) (lf 7969660050658608447502) (lf 13624254603)) (node (lf 135802102669479) (lf 15033983072) (lf 134155988795496) (lf 135802102669479)) (node (lf 62127843418129) (lf 117658213859356) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129454243913) (lf 1130504670935449612) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 99516339626117) (lf 3277113) (lf 9076734911060837531662) (lf 99516339626117)) (node (lf 8389107765) (lf 810742501865848876) (lf 8389107765) (lf 8389107765)) (node (lf 65426780905495) (lf 116561118134336) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826572574827) (lf 1130537658029604902) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 15369412773) (lf 3539297) (lf 8781541974282720559126) (lf 15369412773)) (node (lf 8412670172895966150788) (lf 1080973872671359048) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1827027) (lf 9371909845535072895004) (lf 1827027) (lf 1827027)) (node (lf 112434676557187076642734132) (lf 15570526312) (lf 112434676557187076642734132) (lf 112434676557187076642734132)))) (node (node (node (lf 2483200005) (lf 136904835801273) (lf 129751499767816) (lf 2483200005)) (node (lf 16174817455) (lf 117660831105040) (lf 8707800059272789360708) (lf 16174817455)) (node (lf 100344827885064449117683724) (lf 94560953024528) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1990819) (lf 9298077857433082495048) (lf 1990819) (lf 1990819))) (node (node (lf 112710479093899) (lf 3408145) (lf 6789140487533087719438) (lf 112710479093899)) (node (lf 66524816023607) (lf 107212852936732) (lf 66524816023607) (lf 66524816023607)) (node (lf 14430150867) (lf 16912449566) (lf 14430150867) (lf 14430150867)) (node (lf 16175145189) (lf 1130511268139532302) (lf 16175145189) (lf 16175145189))) (node (node (lf 10256777044238822162438) (lf 3293509) (lf 82473304375316) (lf 10256777044238822162438)) (node (lf 4362592303) (lf 864786790463569966) (lf 4362592303) (lf 4362592303)) (node (lf 135804116066455) (lf 117661435084876) (lf 135804116066455) (lf 135804116066455)) (node (lf 140203773452463) (lf 936856485035114564) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1515687) (lf 3457393) (lf 8560036937906308562980) (lf 1515687)) (node (lf 57729259987013) (lf 1117004868713644108) (lf 57729259987013) (lf 57729259987013)) (node (lf 8389369941) (lf 1144009971319816222) (lf 8389369941) (lf 8389369941)) (node (lf 134705544077493) (lf 5534653800828964536328) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 4764803079) (lf 14020088513050675347516) (lf 7305649320498383061004) (lf 4764803079)) (node (lf 31339638579221) (lf 13087506460) (lf 114362497499206) (lf 31339638579221)) (node (lf 8707854109071898132676) (lf 954858784151683088) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638241445) (lf 9150666042126304673878) (lf 15638241445) (lf 15638241445))) (node (node (lf 25840603750411) (lf 3359007) (lf 8707610878401625505806) (lf 25840603750411)) (node (lf 499755) (lf 1116999920441557020) (lf 499755) (lf 499755)) (node (lf 64327672045637) (lf 100067235512366) (lf 64327672045637) (lf 64327672045637)) (node (lf 9224444023324234301610) (lf 1130504671472320532) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1286173) (lf 3408207) (lf 118757188632596) (lf 1286173)) (node (lf 1441187619047702584) (lf 963877534721294388) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 66526426865737) (lf 138553498501216) (lf 66526426865737) (lf 66526426865737)) (node (lf 16175194349) (lf 1130531063107223622) (lf 16175194349) (lf 16175194349))) (node (node (lf 3154485291) (lf 3219847) (lf 9002902910864219226148) (lf 3154485291)) (node (lf 57729796874249) (lf 1144030862041055299) (lf 57729796874249) (lf 57729796874249)) (node (lf 6510338135) (lf 1135039055815114782) (lf 6510338135) (lf 6510338135)) (node (lf 69826975162423) (lf 7305577260705321746440) (lf 69826975162423) (lf 69826975162423))))) (node (node (node (node (lf 548871) (lf 140204310192311) (lf 7674674271766769500168) (lf 548871)) (node (lf 15906349229) (lf 89620666875920) (lf 8707836071577133973542) (lf 15906349229)) (node (lf 119311039013001) (lf 1135043453861691459) (lf 119311039013001) (lf 119311039013001)) (node (lf 15101321433) (lf 9371765740242601426990) (lf 15101321433) (lf 15101321433))) (node (node (lf 9740205138888510980100) (lf 1148555360443547838) (lf 9076770938758344933388) (lf 9740205138888510980100)) (node (lf 31339772698647) (lf 13423108168) (lf 130855843250256) (lf 31339772698647)) (node (lf 7583965261) (lf 1144046255204073488) (lf 7583965261) (lf 7583965261)) (node (lf 16577798375) (lf 1130533257969762312) (lf 16577798375) (lf 16577798375))) (node (node (lf 14161191059) (lf 3506477) (lf 7674737325460087685134) (lf 14161191059)) (node (lf 2056371) (lf 117653516083230) (lf 2056371) (lf 2056371)) (node (lf 9003002018649834406084) (lf 139650057355316) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057627309) (lf 10403102742) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 15033958556) (lf 3391835) (lf 91269531746326) (lf 15033958556)) (node (lf 46734412128261) (lf 1008911876090257472) (lf 46734412128261) (lf 46734412128261)) (node (lf 1117015867454570696) (lf 7895990175650529263644) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 68727597867123) (lf 1130533263338471512) (lf 68727597867123) (lf 68727597867123)))) (node (node (node (lf 1597579) (lf 66528305946681) (lf 8560226073697495678984) (lf 1597579)) (node (lf 12819226791) (lf 105564055535632) (lf 127555697705016) (lf 12819226791)) (node (lf 1053954476615417994) (lf 14227767312) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1925349) (lf 7896107283534492270646) (lf 1925349) (lf 1925349))) (node (node (lf 7453250302387237781643) (lf 3547567) (lf 6124994650483552600078) (lf 7453250302387237781643)) (node (lf 105015642742935) (lf 16107724912) (lf 135255768875116) (lf 105015642742935)) (node (lf 123709085556937) (lf 11543085086) (lf 123709085556937) (lf 123709085556937)) (node (lf 13282196226605860044900) (lf 936833944040112140) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 954848892909928580) (lf 3522875) (lf 8781623034677966864398) (lf 954848892909928580)) (node (lf 12953559221) (lf 918841537910636588) (lf 12953559221) (lf 12953559221)) (node (lf 119311441748167) (lf 136352327729216) (lf 119311441748167) (lf 119311441748167)) (node (lf 7584210991) (lf 1130511270958104632) (lf 7584210991) (lf 7584210991))) (node (node (lf 1368103) (lf 3342691) (lf 8707800033984021921814) (lf 1368103)) (node (lf 5839052807) (lf 1135017070347386952) (lf 5839052807) (lf 5839052807)) (node (lf 1728715) (lf 819749693805658142) (lf 1728715) (lf 1728715)) (node (lf 139104664576213) (lf 15838576667) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 10000343173) (lf 1121531562716496056) (lf 5460875833932270125068) (lf 10000343173)) (node (lf 1974465) (lf 131948912074768) (lf 8707836088069808390212) (lf 1974465)) (node (lf 130306155323595) (lf 109955994861584) (lf 130306155323595) (lf 130306155323595)) (node (lf 7852597349) (lf 9371909869724328706120) (lf 7852597349) (lf 7852597349))) (node (node (lf 774704907278172292) (lf 3358995) (lf 7969732108252646506510) (lf 774704907278172292)) (node (lf 1405189058732695604) (lf 878301993364799516) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 14430134419) (lf 100067101294636) (lf 14430134419) (lf 14430134419)) (node (lf 16712081641) (lf 1130517865209397262) (lf 16712081641) (lf 16712081641))) (node (node (lf 117657878806662) (lf 3260743) (lf 9076536755975767752724) (lf 117657878806662)) (node (lf 4228309023) (lf 954858789453594670) (lf 4228309023) (lf 4228309023)) (node (lf 9076770979996205891734) (lf 139651667968076) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1144046262788341934) (lf 1130533261996294212) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 15637880999) (lf 3359091) (lf 7969822192339821985828) (lf 15637880999)) (node (lf 44535120453641) (lf 1144026466477916236) (lf 44535120453641) (lf 44535120453641)) (node (lf 8389369885) (lf 1080963973643681822) (lf 8389369885) (lf 8389369885)) (node (lf 9150688575524852891828) (lf 9076428662987640897544) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 4764917767) (lf 139104664527037) (lf 90169349013516) (lf 4764917767)) (node (lf 64324987297813) (lf 11544059948) (lf 8707908146763358076998) (lf 64324987297813)) (node (lf 8707854107422429315212) (lf 1135002771930857488) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443547845) (lf 2056219) (lf 16443547845) (lf 16443547845))) (node (node (lf 9597698182) (lf 3490079) (lf 91268994875406) (lf 9597698182)) (node (lf 516139) (lf 1144021518205829148) (lf 516139) (lf 516139)) (node (lf 102762089264516544363790356) (lf 116559910174766) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129722662989) (lf 1130531059751780372) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 85837127663780156267462668) (lf 3293521) (lf 135249863294996) (lf 85837127663780156267462668)) (node (lf 175926223028280) (lf 1144013269854871604) (lf 175926223028280) (lf 175926223028280)) (node (lf 12691900403601495457864) (lf 139654083887216) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16175177961) (lf 1130537660177088582) (lf 16175177961) (lf 16175177961))) (node (node (lf 15772000427) (lf 3441021) (lf 9076770951952484466724) (lf 15772000427)) (node (lf 119310502125765) (lf 1117010368419266646) (lf 119310502125765) (lf 119310502125765)) (node (lf 778327) (lf 9297942734051098345516) (lf 778327) (lf 778327)) (node (lf 113039213253971786519461942) (lf 6124994647185017716744) (lf 113039213253971786519461942) (lf 113039213253971786519461942))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150697582724241866934) (lf 7674728314962298044424) (lf 77978150488493595035746308)) (node (lf 25841409253391) (lf 4496539664) (lf 130853024677926) (lf 25841409253391)) (node (lf 7969930299079227113608) (lf 1144052854756982908) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15101305041) (lf 8855401021365870575662) (lf 15101305041) (lf 15101305041))) (node (node (lf 1188989885118226436) (lf 3187075) (lf 127552744914956) (lf 1188989885118226436)) (node (lf 65424633258007) (lf 13690830915) (lf 127557845188696) (lf 65424633258007)) (node (lf 5436416017) (lf 10469228572) (lf 5436416017) (lf 5436416017)) (node (lf 16040911047) (lf 9127026696) (lf 16040911047) (lf 16040911047))) (node (node (lf 29139004465171) (lf 3457327) (lf 8781541969884674048014) (lf 29139004465171)) (node (lf 9224227824150015983770) (lf 131954482479134) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 9003002017000365523092) (lf 116560447045686) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104127393965) (lf 1130504672680280102) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1368227) (lf 3539291) (lf 101165136543766) (lf 1368227)) (node (lf 117111747322053) (lf 1116999922857476160) (lf 117111747322053) (lf 117111747322053)) (node (lf 761931) (lf 7896017197248293535772) (lf 761931) (lf 761931)) (node (lf 68727597867093) (lf 14496235547) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 1089541) (lf 136905775554777) (lf 8560262102494514708488) (lf 1089541)) (node (lf 16040452239) (lf 109955995164688) (lf 135252279214136) (lf 16040452239)) (node (lf 59928551710733) (lf 16643981328) (lf 59928551710733) (lf 59928551710733)) (node (lf 1925351) (lf 9150548930943806783542) (lf 1925351) (lf 1925351))) (node (node (lf 42332338626565) (lf 3227913) (lf 7674521152677973508110) (lf 42332338626565)) (node (lf 9076653869361651925158) (lf 16912449571) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123159329734856) (lf 12885426206) (lf 123159329734856) (lf 123159329734856)) (node (lf 13282196226605860028488) (lf 1130538755796418572) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 954862087519248516) (lf 3473729) (lf 9076842997451894620174) (lf 954862087519248516)) (node (lf 12685058221) (lf 1116987276527599660) (lf 12685058221) (lf 12685058221)) (node (lf 119311441649815) (lf 116561655005256) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523735087) (lf 1130531062167699512) (lf 8523735087) (lf 8523735087))) (node (node (lf 88859811120685952352403462) (lf 3309929) (lf 8707908120375079010326) (lf 88859811120685952352403462)) (node (lf 1035945575462789314) (lf 954875276826345539) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1663131) (lf 1135001672419213342) (lf 1663131) (lf 1663131)) (node (lf 139104933028053) (lf 1130538762373087342) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 13221601413) (lf 1040507) (lf 9002650696090946486284) (lf 13221601413)) (node (lf 12148170899) (lf 138549404860432) (lf 127556503011396) (lf 12148170899)) (node (lf 130305886871693) (lf 139646432690192) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315693637) (lf 9150548943038434689100) (lf 7315693637) (lf 7315693637))) (node (node (lf 7527046286980775231620) (lf 3277079) (lf 9076536752677232869390) (lf 7527046286980775231620)) (node (lf 136902151184567) (lf 918823944650850332) (lf 136902151184567) (lf 136902151184567)) (node (lf 48933972369477) (lf 116559775957036) (lf 48933972369477) (lf 48933972369477)) (node (lf 7449976939) (lf 1071941932995690510) (lf 7449976939) (lf 7449976939))) (node (node (lf 963870385950048390) (lf 3457353) (lf 8560172037099036901396) (lf 963870385950048390)) (node (lf 8523341855) (lf 1135014320159031342) (lf 8523341855) (lf 8523341855)) (node (lf 53332287348821) (lf 138552693194836) (lf 53332287348821) (lf 53332287348821)) (node (lf 62129856946257) (lf 13154607172) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1908901) (lf 3342709) (lf 101166076067876) (lf 1908901)) (node (lf 48933703852101) (lf 1008922871206674499) (lf 48933703852101) (lf 48933703852101)) (node (lf 15101304989) (lf 963882476215304222) (lf 15101304989) (lf 15101304989)) (node (lf 69827109511283) (lf 6789041405042750504968) (lf 69827109511283) (lf 69827109511283)))) (node (node (node (lf 11208302727) (lf 1139548160517701820) (lf 101164465455116) (lf 11208302727)) (node (lf 103916265447573) (lf 11678277678) (lf 134153707094086) (lf 103916265447573)) (node (lf 5436399631) (lf 1135006070465789968) (lf 5436399631) (lf 5436399631)) (node (lf 1892455) (lf 1130485978969063432) (lf 1892455) (lf 1892455))) (node (node (lf 9346855575561) (lf 3227941) (lf 7969822180245194080270) (lf 9346855575561)) (node (lf 94905178124558540946620442) (lf 107214061027358) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 134704738771155) (lf 136351119769646) (lf 134704738771155) (lf 134704738771155)) (node (lf 68726792233005) (lf 1130538756333289492) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 8117414155484147122316) (lf 3424597) (lf 8560027923010472411158) (lf 8117414155484147122316)) (node (lf 1581241) (lf 1008906383028650038) (lf 1581241) (lf 1581241)) (node (lf 119311441764553) (lf 783712100156686364) (lf 119311441764553) (lf 119311441764553)) (node (lf 1990771) (lf 13288562758) (lf 1990771) (lf 1990771))) (node (node (lf 1417261) (lf 3359103) (lf 9076843009546522525732) (lf 1417261)) (node (lf 128107132035271) (lf 1117015865977405536) (lf 128107132035271) (lf 128107132035271)) (node (lf 778271) (lf 7896026213243641315372) (lf 778271) (lf 778271)) (node (lf 136905775538391) (lf 8559964864919107715080) (lf 136905775538391) (lf 136905775538391))))) (node (node (node (node (lf 1335429) (lf 66528440393833) (lf 9076680864566774104072) (lf 1335429)) (node (lf 61026049777679) (lf 107213926793232) (lf 8560172056890246201400) (lf 61026049777679)) (node (lf 8560262142083443753096) (lf 245776) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 942181) (lf 9372026949020989390894) (lf 942181) (lf 942181))) (node (node (lf 1006739467) (lf 3293443) (lf 135249326424076) (lf 1006739467)) (node (lf 135802102669491) (lf 14228676692) (lf 135254426697816) (lf 135802102669491)) (node (lf 62127843418185) (lf 105563585773596) (lf 62127843418185) (lf 62127843418185)) (node (lf 15503777959) (lf 698136016963354636) (lf 15503777959) (lf 15503777959))) (node (node (lf 46732801187861) (lf 3424567) (lf 8560226076996030562318) (lf 46732801187861)) (node (lf 4362575901) (lf 138551552344094) (lf 4362575901) (lf 4362575901)) (node (lf 65426915254343) (lf 138550679928886) (lf 65426915254343) (lf 65426915254343)) (node (lf 9298240007368015970476) (lf 1130522264866586662) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10773348927598900822020) (lf 3440993) (lf 107762206408726) (lf 10773348927598900822020)) (node (lf 8412670172896167502018) (lf 1144019869408149568) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1810643) (lf 9150503880653881835548) (lf 1810643) (lf 1810643)) (node (lf 68727329169461) (lf 1130533264412213352) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 4630585349) (lf 136905775325369) (lf 9076842994153359736840) (lf 4630585349)) (node (lf 12953444525) (lf 112163272884240) (lf 9076689904751377694788) (lf 12953444525)) (node (lf 51132458639373) (lf 864776894657298448) (lf 51132458639373) (lf 51132458639373)) (node (lf 1990891) (lf 9298276005921082507318) (lf 1990891) (lf 1990891))) (node (node (lf 42334217805837) (lf 3178765) (lf 8781325797102559870990) (lf 42334217805837)) (node (lf 9076653868811560468630) (lf 17046986878) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1080987069898653896) (lf 14362001438) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16712016103) (lf 1130484879860072462) (lf 16712016103) (lf 16712016103))) (node (node (lf 30238650327047) (lf 3178821) (lf 130851414065166) (lf 30238650327047)) (node (lf 16980091053) (lf 1144008871808360492) (lf 16980091053) (lf 16980091053)) (node (lf 135804116164759) (lf 136352864600136) (lf 135804116164759) (lf 135804116164759)) (node (lf 140203907735783) (lf 1130538758749208632) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 15503515783) (lf 3162479) (lf 134150485868566) (lf 15503515783)) (node (lf 1035945575395639430) (lf 1008918473160097859) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6510321741) (lf 963865983540641822) (lf 6510321741) (lf 6510321741)) (node (lf 136905641074869) (lf 1130538762775740532) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 1105927) (lf 2056435) (lf 9076464693983683182604) (lf 1105927)) (node (lf 16308920467) (lf 139646432993296) (lf 135253084520516) (lf 16308920467)) (node (lf 130306155323533) (lf 1135001672419213328) (lf 130306155323533) (lf 130306155323533)) (node (lf 6778560549) (lf 9298239993616737894484) (lf 6778560549) (lf 6778560549))) (node (node (lf 1140973575) (lf 3440925) (lf 7305658328797149446158) (lf 1140973575)) (node (lf 16711688377) (lf 963856087935901724) (lf 16711688377) (lf 16711688377)) (node (lf 51133264076869) (lf 136350985551916) (lf 51133264076869) (lf 51133264076869)) (node (lf 15906726059) (lf 9530466318) (lf 15906726059) (lf 15906726059))) (node (node (lf 221195) (lf 3457357) (lf 8560226080294565445652) (lf 221195)) (node (lf 17114325175) (lf 900827139937992756) (lf 17114325175) (lf 17114325175)) (node (lf 66526963769431) (lf 136353804124246) (lf 66526963769431) (lf 66526963769431)) (node (lf 1657386792662171728) (lf 1130517868967493702) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1908873) (lf 3342711) (lf 107763145932836) (lf 1908873)) (node (lf 48933166948361) (lf 1117009263874179139) (lf 48933166948361) (lf 48933166948361)) (node (lf 16980353229) (lf 1144030862041055262) (lf 16980353229) (lf 16980353229)) (node (lf 69827109511223) (lf 9002650693891923230728) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 11208417415) (lf 14093884496544902529086) (lf 8560181039900245147660) (lf 11208417415)) (node (lf 9002857885867424759972) (lf 12080144436) (lf 9076770976141740277840) (lf 9002857885867424759972)) (node (lf 12322920488879407054918) (lf 1144014369366392848) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 7047274535) (lf 891797947497889800) (lf 7047274535) (lf 7047274535))) (node (node (lf 1225023080250851340) (lf 3162407) (lf 101164599672846) (lf 1225023080250851340)) (node (lf 1548443) (lf 105557613084702) (lf 1548443) (lf 1548443)) (node (lf 134705007239381) (lf 105565196386356) (lf 134705007239381) (lf 134705007239381)) (node (lf 132507057873101) (lf 1130511268676403222) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10551960982613777399822) (lf 3408215) (lf 7305658333195195957270) (lf 10551960982613777399822)) (node (lf 614467) (lf 1135014320695902262) (lf 614467) (lf 614467)) (node (lf 136903762043081) (lf 7527046286976412385308) (lf 136903762043081) (lf 136903762043081)) (node (lf 16577896691) (lf 1130533262801600592) (lf 16577896691) (lf 16577896691))) (node (node (lf 11068316684945203691532) (lf 3473791) (lf 8707691956389057855526) (lf 11068316684945203691532)) (node (lf 128106595147913) (lf 1144037459110920259) (lf 128106595147913) (lf 128106595147913)) (node (lf 17114587351) (lf 9298113870836938735660) (lf 17114587351) (lf 17114587351)) (node (lf 140204444672183) (lf 7969732104954111623176) (lf 140204444672183) (lf 140204444672183)))))) (node (node (node (node (node (lf 548869) (lf 140204310421687) (lf 8707610875103090622472) (lf 548869)) (node (lf 15906218155) (lf 1335312) (lf 108862791794726) (lf 15906218155)) (node (lf 119310502109321) (lf 1135039060579942512) (lf 119310502109321) (lf 119310502109321)) (node (lf 1585320401457348688) (lf 7379517380278345973806) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 40133315338247) (lf 140204310388927) (lf 114358605185036) (lf 40133315338247)) (node (lf 1499191) (lf 12886237248) (lf 8781713142954398154832) (lf 1499191)) (node (lf 1712209) (lf 1117009263874179088) (lf 1712209) (lf 1712209)) (node (lf 7986798631) (lf 1130522262853320712) (lf 7986798631) (lf 7986798631))) (node (node (lf 82814444134824463330082835) (lf 3375405) (lf 8781532962685419290638) (lf 82814444134824463330082835)) (node (lf 2056383) (lf 112163272884254) (lf 2056383) (lf 2056383)) (node (lf 134705007206597) (lf 131953475846196) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507057823949) (lf 1130534358420930582) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 15033958556) (lf 3211609) (lf 8781397859094644441110) (lf 15033958556)) (node (lf 1728707) (lf 918839882200670272) (lf 1728707) (lf 1728707)) (node (lf 1008925627905638600) (lf 6641611578635998052380) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 16309182643) (lf 16846028880) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1597575) (lf 66528440164409) (lf 8707754990291166740488) (lf 1597575)) (node (lf 11142328850567594819598) (lf 107214463729680) (lf 9076734934150581715000) (lf 11142328850567594819598)) (node (lf 614411) (lf 12885426192) (lf 614411) (lf 614411)) (node (lf 942147) (lf 7896107282434980642868) (lf 942147) (lf 942147))) (node (node (lf 11476787339) (lf 3449251) (lf 8559955861018387841038) (lf 11476787339)) (node (lf 135802102669463) (lf 16107044899) (lf 135255500439656) (lf 135802102669463)) (node (lf 62127843385361) (lf 131951865233436) (lf 62127843385361) (lf 62127843385361)) (node (lf 66528037642341) (lf 882790748511567884) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 117108525670533) (lf 3359035) (lf 114358739402766) (lf 117108525670533)) (node (lf 4094009373) (lf 864785697394393132) (lf 4094009373) (lf 4094009373)) (node (lf 103367511432038939215151174) (lf 117660629778496) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7584211047) (lf 1130538757541249062) (lf 7584211047) (lf 7584211047))) (node (node (lf 99517413499013) (lf 3162467) (lf 9076689879462610255894) (lf 99517413499013)) (node (lf 1630279) (lf 1080973874818842696) (lf 1630279) (lf 1630279)) (node (lf 1827019) (lf 9298239962830412316700) (lf 1827019) (lf 1827019)) (node (lf 139104933028083) (lf 16846225512) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 4630683653) (lf 1121531563521933528) (lf 130851011411976) (lf 4630683653)) (node (lf 1581229) (lf 123156241842192) (lf 9076734940747651481668) (lf 1581229)) (node (lf 100344827939109294114947084) (lf 95660598870032) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8929278100447367282850) (lf 7896161336625625464904) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112710479093893) (lf 3457297) (lf 7231862345302922264590) (lf 112710479093893)) (node (lf 66524816023605) (lf 774708756574732316) (lf 66524816023605) (lf 66524816023605)) (node (lf 16309199059) (lf 17046683678) (lf 16309199059) (lf 16309199059)) (node (lf 16712016101) (lf 891797947900542990) (lf 16712016101) (lf 16712016101))) (node (node (lf 10256777044239291965446) (lf 3342661) (lf 6789140490831622602772) (lf 10256777044239291965446)) (node (lf 4362592287) (lf 900815593925050414) (lf 4362592287) (lf 4362592287)) (node (lf 9076798002144061571270) (lf 131955086458956) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144046262788374758) (lf 1130517868833275972) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1368201) (lf 3482023) (lf 91270471270436) (lf 1368201)) (node (lf 40136939708425) (lf 1117004870861127756) (lf 40136939708425) (lf 40136939708425)) (node (lf 6241820701) (lf 963869282075574302) (lf 6241820701) (lf 6241820701)) (node (lf 9298276040563618513108) (lf 6789032397843495747592) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 1543626759) (lf 14020088513050675216444) (lf 7969732107153134878732) (lf 1543626759)) (node (lf 31339638464533) (lf 1335326) (lf 8560262136579375169606) (lf 31339638464533)) (node (lf 8117504253868195217548) (lf 1008901980485435408) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16443613413) (lf 9372026971011221946454) (lf 16443613413) (lf 16443613413))) (node (node (lf 2080497675) (lf 3408159) (lf 8781397854696597929998) (lf 2080497675)) (node (lf 499739) (lf 1134992876326379548) (lf 499739) (lf 499739)) (node (lf 51132995510293) (lf 105564793733166) (lf 51132995510293) (lf 51132995510293)) (node (lf 1941613) (lf 1130512368053829652) (lf 1941613) (lf 1941613))) (node (node (lf 10478020865789331144716) (lf 3457359) (lf 8707908119275567382548) (lf 10478020865789331144716)) (node (lf 1441187619047702584) (lf 1080962877555081268) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 66526963769417) (lf 139653010145376) (lf 66526963769417) (lf 66526963769417)) (node (lf 132507192074449) (lf 1130533262130511942) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3154468875) (lf 3375485) (lf 108862657576996) (lf 3154468875)) (node (lf 57730333745161) (lf 1008923970718318659) (lf 57730333745161) (lf 57730333745161)) (node (lf 794719) (lf 1144046255204073502) (lf 794719) (lf 794719)) (node (lf 69826975031351) (lf 7674512142180183867400) (lf 69826975031351) (lf 69826975031351))))) (node (node (node (node (lf 155659) (lf 9372063017957968363734) (lf 8560117987306438590472) (lf 155659)) (node (lf 15906218125) (lf 85766403489808) (lf 118758396592166) (lf 15906218125)) (node (lf 128107132035209) (lf 1135043458626453624) (lf 128107132035209) (lf 128107132035209)) (node (lf 15101321425) (lf 7896125293534955274286) (lf 15101321425) (lf 15101321425))) (node (node (lf 9740205138888510980100) (lf 1148555359906676926) (lf 118756651761676) (lf 9740205138888510980100)) (node (lf 65424767508519) (lf 13422362691) (lf 134154378182736) (lf 65424767508519)) (node (lf 5436448785) (lf 1135043453861691408) (lf 5436448785) (lf 5436448785)) (node (lf 15638257863) (lf 1130534357481406472) (lf 15638257863) (lf 15638257863))) (node (node (lf 12013723795) (lf 3522861) (lf 7969885230639977381902) (lf 12013723795)) (node (lf 1400987) (lf 117660831105054) (lf 1400987) (lf 1400987)) (node (lf 8117540287063797563540) (lf 105565330604086) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104127590605) (lf 16845553686) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 303139) (lf 3440987) (lf 7305739397988488773654) (lf 303139)) (node (lf 97926681079912863791333380) (lf 1080969474624847936) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1117015867454554312) (lf 8855220867485170778140) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 66528306159669) (lf 1130534362850115672) (lf 66528306159669) (lf 66528306159669)))) (node (node (node (lf 1335443) (lf 66527500640313) (lf 8707800026287440527368) (lf 1335443)) (node (lf 11745419407) (lf 105557613084688) (lf 129754720993336) (lf 11745419407)) (node (lf 1679437) (lf 14362001424) (lf 1679437) (lf 1679437)) (node (lf 1990885) (lf 9298059833138968330294) (lf 1990885) (lf 1990885))) (node (node (lf 1155085) (lf 3383707) (lf 6789077437138304417806) (lf 1155085)) (node (lf 135802505322663) (lf 16644333688) (lf 135255903092846) (lf 135802505322663)) (node (lf 132505178579145) (lf 11677319198) (lf 132505178579145) (lf 132505178579145)) (node (lf 13282160193960349040712) (lf 1130517865075179532) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 954862087519248530) (lf 3350935) (lf 9076770939857856561166) (lf 954862087519248530)) (node (lf 12953559213) (lf 954870334929666092) (lf 12953559213) (lf 12953559213)) (node (lf 135804250415315) (lf 138551351017536) (lf 135804250415315) (lf 135804250415315)) (node (lf 8523735147) (lf 1130512370469748792) (lf 8523735147) (lf 8523735147))) (node (node (lf 10846928735012479320070) (lf 3178857) (lf 114359276273686) (lf 10846928735012479320070)) (node (lf 6912794631) (lf 1144024267454660680) (lf 6912794631) (lf 6912794631)) (node (lf 2056403) (lf 963864884028997662) (lf 2056403) (lf 2056403)) (node (lf 139104664576181) (lf 15838961772) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 13221568645) (lf 1121530463204868280) (lf 6051171644292049518604) (lf 13221568645)) (node (lf 131954281660588) (lf 131954482479120) (lf 118760409858116) (lf 131954281660588)) (node (lf 114912724082829) (lf 112155286552592) (lf 114912724082829) (lf 114912724082829)) (node (lf 7047258181) (lf 9298276015816687157320) (lf 7047258181) (lf 7047258181))) (node (node (lf 918820095354028164) (lf 3195157) (lf 8560027918612425900046) (lf 918820095354028164)) (node (lf 106115288719541) (lf 864780749122306076) (lf 106115288719541) (lf 106115288719541)) (node (lf 16309182611) (lf 105564659515436) (lf 16309182611) (lf 16309182611)) (node (lf 16175145161) (lf 1130522263255973902) (lf 16175145161) (lf 16175145161))) (node (node (lf 117659959222418) (lf 3293511) (lf 101165002326036) (lf 117659959222418)) (node (lf 8523341879) (lf 1008901984982138926) (lf 8523341879) (lf 8523341879)) (node (lf 9076798002144061472918) (lf 117661971955796) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1144045712696983726) (lf 1130534361507938372) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 15637733513) (lf 3195253) (lf 8560118002699601379364) (lf 15637733513)) (node (lf 57730333745223) (lf 1144026463994478659) (lf 57730333745223) (lf 57730333745223)) (node (lf 15101305045) (lf 1116992771199516702) (lf 15101305045) (lf 15101305045)) (node (lf 9298262528114529304756) (lf 76974940848136) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 4765048839) (lf 1139548161054703836) (lf 9076545758776975998988) (lf 4765048839)) (node (lf 93091568025198314593337364) (lf 11543273516) (lf 127556637229126) (lf 93091568025198314593337364)) (node (lf 8707854109071898083468) (lf 1144009971319816208) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443547813) (lf 698134917183275016) (lf 16443547813) (lf 16443547813))) (node (node (lf 95667109314694) (lf 3522847) (lf 7231952417295469838350) (lf 95667109314694)) (node (lf 516123) (lf 94568939094046) (lf 516123) (lf 516123)) (node (lf 102762974726248130400632852) (lf 117659421818926) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727060930637) (lf 1130533258775068692) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10537312397) (lf 3342673) (lf 6125057705276382412822) (lf 10537312397)) (node (lf 175926223011896) (lf 1144021519816441908) (lf 175926223011896) (lf 175926223011896)) (node (lf 12691900407449987498056) (lf 138555109113976) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16175177937) (lf 1130538759688732742) (lf 16175177937) (lf 16175177937))) (node (node (lf 11745452171) (lf 3473789) (lf 118758262374436) (lf 11745452171)) (node (lf 128106595147973) (lf 1135024762163740739) (lf 128106595147973) (lf 128106595147973)) (node (lf 8523604055) (lf 9371729710346070769708) (lf 8523604055) (lf 8523604055)) (node (lf 113038991888536552793096246) (lf 7231799291609604079624) (lf 113038991888536552793096246) (lf 113038991888536552793096246))))) (node (node (node (node (lf 1106053) (lf 9372063017957162926262) (lf 7969876220142187741192) (lf 1106053)) (node (lf 61026049810471) (lf 13086474256) (lf 134151559610406) (lf 61026049810471)) (node (lf 8560226109437932765320) (lf 1144052852273938499) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15101272273) (lf 9150548926545760272430) (lf 15101272273) (lf 15101272273))) (node (node (lf 13490004103) (lf 3195139) (lf 129751768203276) (lf 13490004103)) (node (lf 65424633159703) (lf 13691805772) (lf 129756868477016) (lf 65424633159703)) (node (lf 7584096337) (lf 94568469331996) (lf 7584096337) (lf 7584096337)) (node (lf 16040911015) (lf 10402988040) (lf 16040911015) (lf 16040911015))) (node (node (lf 46731190509587) (lf 3506479) (lf 9076689875064563744782) (lf 46731190509587)) (node (lf 1548349) (lf 136350381572126) (lf 1548349) (lf 1548349)) (node (lf 9003002018649834291348) (lf 117659958689846) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9298240007368016167116) (lf 1130511269750145062) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1400995) (lf 3318163) (lf 7305793441184017317910) (lf 1400995)) (node (lf 125907840344261) (lf 1135012670153392192) (lf 125907840344261) (lf 125907840344261)) (node (lf 778315) (lf 7896026204447548293148) (lf 778315) (lf 778315)) (node (lf 68727597867061) (lf 14496784472) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 872488965) (lf 136905775554745) (lf 8707836055084459556872) (lf 872488965)) (node (lf 131403384971431) (lf 109964249595920) (lf 7674737355146901635140) (lf 131403384971431)) (node (lf 59928820162629) (lf 16912449552) (lf 59928820162629) (lf 59928820162629)) (node (lf 1990887) (lf 9298122883533751631926) (lf 1990887) (lf 1990887))) (node (node (lf 24740957921293) (lf 3260681) (lf 7969669057857863204878) (lf 24740957921293)) (node (lf 9076653869361651925142) (lf 16912769148) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 131955422757064) (lf 13422362654) (lf 131955422757064) (lf 131955422757064)) (node (lf 132506789404873) (lf 10403020812) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1237015) (lf 3506497) (lf 127552879132686) (lf 1237015)) (node (lf 12685058205) (lf 1135001675037114412) (lf 12685058205) (lf 12685058205)) (node (lf 135804250415255) (lf 117661166649416) (lf 135804250415255) (lf 135804250415255)) (node (lf 110621361578709332567834670) (lf 1130533261190987832) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 12282355879) (lf 3342697) (lf 127553416003606) (lf 12282355879)) (node (lf 963880284776317062) (lf 954875284275494988) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9224371956932425629850) (lf 1144008871808172062) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 139104933028021) (lf 15972810779) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 11074183301) (lf 1007731) (lf 78074720927756) (lf 11074183301)) (node (lf 16308936883) (lf 138546787147792) (lf 129755526299716) (lf 16308936883)) (node (lf 121510062301381) (lf 783720896249823248) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315693605) (lf 9371909871923351961676) (lf 7315693605) (lf 7315693605))) (node (node (lf 918828892453707908) (lf 3326231) (lf 90169483231246) (lf 918828892453707908)) (node (lf 16711622839) (lf 918820090991370268) (lf 16711622839) (lf 16711622839)) (node (lf 64327135158341) (lf 117659287601196) (lf 64327135158341) (lf 64327135158341)) (node (lf 7449960523) (lf 1130534357884059662) (lf 7449960523) (lf 7449960523))) (node (node (lf 237595) (lf 3375437) (lf 7674737328758622568468) (lf 237595)) (node (lf 12953575607) (lf 1144009973803499566) (lf 12953575607) (lf 12953575607)) (node (lf 48934106603593) (lf 139652204838996) (lf 48934106603593) (lf 48934106603593)) (node (lf 62129856913489) (lf 13154345028) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 15637717129) (lf 3211639) (lf 7305793448880598712356) (lf 15637717129)) (node (lf 57729796874309) (lf 1008922877850550356) (lf 57729796874309) (lf 57729796874309)) (node (lf 14832804045) (lf 963886874261880862) (lf 14832804045) (lf 14832804045)) (node (lf 66528440377431) (lf 7969633025762309292040) (lf 66528440377431) (lf 66528440377431)))) (node (node (node (lf 13355786375) (lf 9335178535360133824700) (lf 7674728317161321299980) (lf 13355786375)) (node (lf 134702591025301) (lf 11677491246) (lf 135253218738246) (lf 134702591025301)) (node (lf 7449747471) (lf 900819985864507408) (lf 7449747471) (lf 7449747471)) (node (lf 7449944167) (lf 1130494775062216712) (lf 7449944167) (lf 7449944167))) (node (node (lf 44531361898509) (lf 3260709) (lf 8560117990604973473806) (lf 44531361898509)) (node (lf 1564861) (lf 98966985670686) (lf 1564861) (lf 1564861)) (node (lf 119311307530389) (lf 138550143057966) (lf 119311307530389) (lf 119311307530389)) (node (lf 110016382146554406048989228) (lf 16845537300) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10551816850382935736334) (lf 3473749) (lf 90170020102166) (lf 10551816850382935736334)) (node (lf 1597507) (lf 1080963977066709046) (lf 1597507) (lf 1597507)) (node (lf 136903762043093) (lf 963856087935860764) (lf 136903762043093) (lf 136903762043093)) (node (lf 7986913395) (lf 16845946950) (lf 7986913395) (lf 7986913395))) (node (node (lf 24741897609229) (lf 3383707) (lf 127554355527716) (lf 24741897609229)) (node (lf 114912455614601) (lf 1135030262339436640) (lf 114912455614601) (lf 114912455614601)) (node (lf 8523603999) (lf 7896071249239915102252) (lf 8523603999) (lf 8523603999)) (node (lf 136905775538359) (lf 8707538817509052563464) (lf 136905775538359) (lf 136905775538359))))) (node (node (node (node (lf 1597573) (lf 66528440393817) (lf 107761266884616) (lf 1597573)) (node (lf 11142112669538808283150) (lf 95668450738192) (lf 107764488110136) (lf 11142112669538808283150)) (node (lf 1663051) (lf 11543085072) (lf 1663051) (lf 1663051)) (node (lf 827459) (lf 9372062977818008420398) (lf 827459) (lf 827459))) (node (node (lf 2885787659) (lf 3318163) (lf 6051198666989325418510) (lf 2885787659)) (node (lf 105015777091735) (lf 14362001475) (lf 9003074085033454960744) (lf 105015777091735)) (node (lf 44535388905489) (lf 109961632350236) (lf 44535388905489) (lf 44535388905489)) (node (lf 9076870068535266164902) (lf 698139315498287116) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10182981059645083369476) (lf 3522871) (lf 8707800029585975410702) (lf 10182981059645083369476)) (node (lf 8389140541) (lf 139648916504606) (lf 8389140541) (lf 8389140541)) (node (lf 48934106488855) (lf 139650191573046) (lf 48934106488855) (lf 48934106488855)) (node (lf 9298226494919463764140) (lf 1130531060959739942) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 88255274414894044026257412) (lf 3473761) (lf 7674737329858134196246) (lf 88255274414894044026257412)) (node (lf 7822338331541218279556) (lf 918844288233209928) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1810635) (lf 9298077833243826683932) (lf 1810635) (lf 1810635)) (node (lf 112434676557187077582389300) (lf 1130534363923857512) (lf 112434676557187077582389300) (lf 112434676557187077582389300)))) (node (node (node (lf 1409392645) (lf 136905641238745) (lf 127552476479496) (lf 1409392645)) (node (lf 16174669997) (lf 116559171977232) (lf 108864805060676) (lf 16174669997)) (node (lf 59928551661581) (lf 900805692213133328) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925315) (lf 7896125303430559924288) (lf 1925315) (lf 1925315))) (node (node (lf 81000833945388945089052676) (lf 3195149) (lf 9076473702282449567758) (lf 81000833945388945089052676)) (node (lf 1515577) (lf 17046683715) (lf 1515577) (lf 1515577)) (node (lf 1728595) (lf 15033171998) (lf 1728595) (lf 1728595)) (node (lf 15638257865) (lf 747682759824424974) (lf 15638257865) (lf 15638257865))) (node (node (lf 47830836371463) (lf 3195205) (lf 134149948997646) (lf 47830836371463)) (node (lf 16980091037) (lf 819750800632234030) (lf 16980091037) (lf 16980091037)) (node (lf 135804653068487) (lf 138551887888456) (lf 135804653068487) (lf 135804653068487)) (node (lf 132507192058031) (lf 12349300792) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 127005875364007) (lf 3285391) (lf 135249997512726) (lf 127005875364007)) (node (lf 1646665) (lf 1008918479804039244) (lf 1646665) (lf 1646665)) (node (lf 8389402717) (lf 1080959575597105182) (lf 8389402717) (lf 8389402717)) (node (lf 139104664461525) (lf 16375832692) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1006706695) (lf 2056427) (lf 6789077436038792790028) (lf 1006706695)) (node (lf 8929043885775664726162) (lf 139651063988240) (lf 7969930297422576746566) (lf 8929043885775664726162)) (node (lf 130306960629957) (lf 1144008871808172048) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906709733) (lf 9372026969911710318676) (lf 15906709733) (lf 15906709733))) (node (node (lf 25840603766799) (lf 3473693) (lf 7674593210272011567118) (lf 25840603766799)) (node (lf 1116998273120780468) (lf 1080949679992627228) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 64327403610181) (lf 138550008840236) (lf 64327403610181) (lf 64327403610181)) (node (lf 16040943819) (lf 16845488142) (lf 16040943819) (lf 16040943819))) (node (node (lf 1286299) (lf 3490125) (lf 8707800032884510294036) (lf 1286299)) (node (lf 17114325167) (lf 918833290969448500) (lf 17114325167) (lf 17114325167)) (node (lf 66526426882121) (lf 138552827412566) (lf 66526426882121) (lf 66526426882121)) (node (lf 1657386792662138960) (lf 972886381565771846) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 15637880969) (lf 3424633) (lf 7969885242734605287460) (lf 15637880969)) (node (lf 57729259970569) (lf 1117009268907638868) (lf 57729259970569) (lf 57729259970569)) (node (lf 14832738461) (lf 1117010363385823262) (lf 14832738461) (lf 14832738461)) (node (lf 66528440148023) (lf 9076437670186895654920) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 13355901063) (lf 14093884496544902398014) (lf 108861046964236) (lf 13355901063)) (node (lf 9002857885867424759956) (lf 13087703092) (lf 118761215164496) (lf 9002857885867424759956)) (node (lf 12322848423588385046542) (lf 1144019866924613648) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 7986864231) (lf 1130512367248523272) (lf 7986864231) (lf 7986864231))) (node (node (lf 1225023080250851336) (lf 3211559) (lf 7305793436785970806798) (lf 1225023080250851336)) (node (lf 2056381) (lf 109962102112286) (lf 2056381) (lf 2056381)) (node (lf 121510599237781) (lf 109963242962996) (lf 121510599237781) (lf 121510599237781)) (node (lf 139104127639757) (lf 1130512368188047382) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 86441664369572064459407374) (lf 3424599) (lf 7674593214670058078230) (lf 86441664369572064459407374)) (node (lf 680003) (lf 1144014371850010678) (lf 680003) (lf 680003)) (node (lf 123709622493385) (lf 7895981168451274506268) (lf 123709622493385) (lf 123709622493385)) (node (lf 16443662547) (lf 1071971070926241872) (lf 16443662547) (lf 16443662547))) (node (node (lf 11068532857727317475340) (lf 3506559) (lf 101166210285606) (lf 11068532857727317475340)) (node (lf 119311039013061) (lf 1117024659922944112) (lf 119311039013061) (lf 119311039013061)) (node (lf 1843297) (lf 9150548925446248644652) (lf 1843297) (lf 1843297)) (node (lf 136905775440087) (lf 8707601867903835865096) (lf 136905775440087) (lf 136905775440087)))))) (node (node (node (node (node (lf 155655) (lf 140204310323415) (lf 91268592222216) (lf 155655)) (node (lf 11611185293) (lf 548880) (lf 8707800042780114944038) (lf 11611185293)) (node (lf 128106595131529) (lf 1144046257687216240) (lf 128106595131529) (lf 128106595131529)) (node (lf 1585320401457315920) (lf 7896026214343152943150) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 40133315338245) (lf 1148555360443678942) (lf 8560262104693537964044) (lf 40133315338245)) (node (lf 31339772796967) (lf 12885450816) (lf 9003074071839315427408) (lf 31339772796967)) (node (lf 5436448841) (lf 1135023662652096528) (lf 5436448841) (lf 5436448841)) (node (lf 6912794663) (lf 1044920334828765192) (lf 6912794663) (lf 6912794663))) (node (node (lf 10134659219) (lf 3391789) (lf 9076680867865308987406) (lf 10134659219)) (node (lf 1466539) (lf 116559171977246) (lf 1466539) (lf 1466539)) (node (lf 121510330671253) (lf 136351522422836) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104396091597) (lf 1130537656955863062) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 15033958556) (lf 3277145) (lf 9002758787979561713686) (lf 15033958556)) (node (lf 1613893) (lf 954868679756505152) (lf 1613893) (lf 1613893)) (node (lf 1117015867454570708) (lf 6715398554930970476572) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 9224480056519836713138) (lf 1044953871208480856) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1204363) (lf 66528306077785) (lf 108860778528776) (lf 1204363)) (node (lf 11745452199) (lf 100066497314832) (lf 114361557975096) (lf 11745452199)) (node (lf 15772262603) (lf 13422362640) (lf 15772262603) (lf 15772262603)) (node (lf 106994141370981130044981282) (lf 9150485879449511854132) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624270987) (lf 3482023) (lf 81373390077966) (lf 13624270987)) (node (lf 100617327796375) (lf 16107462768) (lf 130857722298476) (lf 100617327796375)) (node (lf 62128917192721) (lf 138548935098396) (lf 62128917192721) (lf 62128917192721)) (node (lf 66528037642313) (lf 1130511268005314572) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 117110136348821) (lf 3391803) (lf 8560262105793049591822) (lf 117110136348821)) (node (lf 8389107757) (lf 900827139401121836) (lf 8389107757) (lf 8389107757)) (node (lf 103366625961301253300994070) (lf 123158187999296) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8523751535) (lf 11141341222) (lf 8523751535) (lf 8523751535))) (node (node (lf 125906229502117) (lf 3195235) (lf 108861718052886) (lf 125906229502117)) (node (lf 5839069255) (lf 1117002671837872200) (lf 5839069255) (lf 5839069255)) (node (lf 2056415) (lf 9372026939125384740892) (lf 2056415) (lf 2056415)) (node (lf 136905641320661) (lf 1130534364192292972) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 4630814725) (lf 1121531563521933496) (lf 134149546344456) (lf 4630814725)) (node (lf 1974445) (lf 123158389325840) (lf 114362363281476) (lf 1974445)) (node (lf 100344827939109294114897932) (lf 100059182252048) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1876069) (lf 9150548940839411433544) (lf 1876069) (lf 1876069))) (node (node (lf 112711552835717) (lf 3490065) (lf 7305649321597894688782) (lf 112711552835717)) (node (lf 1405189058262908980) (lf 878296495806578716) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 14295916691) (lf 95669054717996) (lf 14295916691) (lf 14295916691)) (node (lf 15638241481) (lf 1130512367651176462) (lf 15638241481) (lf 15638241481))) (node (node (lf 118209782145159) (lf 3162439) (lf 7305649324896429572116) (lf 118209782145159)) (node (lf 8523358271) (lf 900827139535339566) (lf 8523358271) (lf 8523358271)) (node (lf 8191327264458147414166) (lf 136353133035596) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1080995317913796782) (lf 1130522266879852612) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1908903) (lf 3506545) (lf 7231952429390097743908) (lf 1908903)) (node (lf 48933703852103) (lf 1135019264605519939) (lf 48933703852103) (lf 48933703852103)) (node (lf 8389369933) (lf 900819985864507422) (lf 8389369933) (lf 8389369933)) (node (lf 9298276040563618513076) (lf 7969624018563054534664) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 2617368583) (lf 14020088513050138345532) (lf 8560027917512914272268) (lf 2617368583)) (node (lf 64325255864357) (lf 548894) (lf 8781623065464292442182) (lf 64325255864357)) (node (lf 8707800064226900869260) (lf 1080959575597105168) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676933) (lf 9372063014101892137072) (lf 15906676933) (lf 15906676933))) (node (node (lf 3154370575) (lf 3440927) (lf 9002758783581515202574) (lf 3154370575)) (node (lf 1007677) (lf 1135014318951071772) (lf 1007677) (lf 1007677)) (node (lf 64327135043605) (lf 109962840309806) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727060930667) (lf 1130517865612050452) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10478164998020038606868) (lf 3539279) (lf 127553281785876) (lf 10478164998020038606868)) (node (lf 1441187619047702584) (lf 1116991674574110772) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12691792317210438565960) (lf 136355548954736) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16175194345) (lf 1071965573368102982) (lf 16175194345) (lf 16175194345))) (node (node (lf 11745468587) (lf 3391869) (lf 114360215797796) (lf 11745468587)) (node (lf 99135754527527676485877828) (lf 1080981565829988419) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8523620447) (lf 1135043453861691422) (lf 8523620447) (lf 8523620447)) (node (lf 113039213253971786519593046) (lf 8707529810309797806088) (lf 113039213253971786519593046) (lf 113039213253971786519593046))))) (node (node (node (node (lf 286739) (lf 9372063017957968363702) (lf 101164197019656) (lf 286739)) (node (lf 8707709974640019669132) (lf 107212852920336) (lf 8707908129171172032550) (lf 8707709974640019669132)) (node (lf 128107668906121) (lf 1144050653250650179) (lf 128107668906121) (lf 128107668906121)) (node (lf 123709890961617) (lf 9298077843139431333934) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1188989884648439812) (lf 9408965512754617893054) (lf 8707908114877520871436) (lf 1188989884648439812)) (node (lf 65424767508503) (lf 13423370312) (lf 135253889826896) (lf 65424767508503)) (node (lf 6510223433) (lf 1144050653250650128) (lf 6510223433) (lf 6510223433)) (node (lf 15638257831) (lf 1130537656016338952) (lf 15638257831) (lf 15638257831))) (node (node (lf 7748434236364146507923) (lf 3359023) (lf 8560181040999756775438) (lf 7748434236364146507923)) (node (lf 2056363) (lf 123156241842206) (lf 2056363) (lf 2056363)) (node (lf 9003002018649834406036) (lf 109963377180726) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104127590573) (lf 11007123492) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 319523) (lf 3473755) (lf 8707691947592964833302) (lf 319523)) (node (lf 97926681115941660810297348) (lf 1080969471201927232) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 778333) (lf 9297942725255005323292) (lf 778333) (lf 778333)) (node (lf 68727329415253) (lf 1130537661385048152) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 1597587) (lf 13872496543863466033208) (lf 9076734907762302648328) (lf 1597587)) (node (lf 16040452263) (lf 107215269134352) (lf 130854232637496) (lf 16040452263)) (node (lf 59928551710789) (lf 15033171984) (lf 59928551710789) (lf 59928551710789)) (node (lf 1876163) (lf 9371846809433940754486) (lf 1876163) (lf 1876163))) (node (node (lf 15944059559947) (lf 3178761) (lf 7231799294908138962958) (lf 15944059559947)) (node (lf 135801968320663) (lf 16643981379) (lf 135256305746036) (lf 135801968320663)) (node (lf 132506252353741) (lf 12080021534) (lf 132506252353741) (lf 132506252353741)) (node (lf 13282196222757368004680) (lf 1130533258238197772) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 954862087049461892) (lf 3375425) (lf 118756785979406) (lf 954862087049461892)) (node (lf 12953559197) (lf 963864884029186092) (lf 12953559197) (lf 12953559197)) (node (lf 122610110881991) (lf 139650862661696) (lf 122610110881991) (lf 122610110881991)) (node (lf 7449960495) (lf 1130517868027969592) (lf 7449960495) (lf 7449960495))) (node (node (lf 10847144907794593103878) (lf 3211625) (lf 8707836062781040951318) (lf 10847144907794593103878)) (node (lf 98531217821732469624815622) (lf 1144024264971190339) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1728667) (lf 1080958476085461022) (lf 1728667) (lf 1728667)) (node (lf 134706483601589) (lf 16846258284) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 10000375941) (lf 2056315) (lf 6789041407241773760524) (lf 10000375941)) (node (lf 3691421747) (lf 136350381572112) (lf 8707908145663846449220) (lf 3691421747)) (node (lf 130305886871749) (lf 136347495153680) (lf 130305886871749) (lf 130305886871749)) (node (lf 7047258149) (lf 9372062992111659581512) (lf 7047258149) (lf 7047258149))) (node (node (lf 918828891447050372) (lf 3277077) (lf 8781388847497343172622) (lf 918828891447050372)) (node (lf 12416639157) (lf 864776894858919964) (lf 12416639157) (lf 12416639157)) (node (lf 8929188018558074372242) (lf 109962706092076) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712016073) (lf 1130531059349127182) (lf 16712016073) (lf 16712016073))) (node (node (lf 963870385950048390) (lf 3342663) (lf 7305793440084505690132) (lf 963870385950048390)) (node (lf 4228243487) (lf 1135002774548742190) (lf 4228243487) (lf 4228243487)) (node (lf 9076798001593970114710) (lf 131955623329876) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1974385) (lf 1130538759554515012) (lf 1974385) (lf 1974385))) (node (node (lf 1515685) (lf 3277173) (lf 9002839860469435924516) (lf 1515685)) (node (lf 48933166964745) (lf 1144026468625399884) (lf 48933166964745) (lf 48933166964745)) (node (lf 15101305037) (lf 1135007169977434142) (lf 15101305037) (lf 15101305037)) (node (lf 9298276040562678857908) (lf 5460875831733246869512) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 9597689991) (lf 1139548161054703804) (lf 91268860657676) (lf 9597689991)) (node (lf 101716973740181) (lf 13087637548) (lf 129755660517446) (lf 101716973740181)) (node (lf 5436432399) (lf 954862082686615568) (lf 5436432399) (lf 5436432399)) (node (lf 15369543845) (lf 698136016694919176) (lf 15369543845) (lf 15369543845))) (node (node (lf 11678113930) (lf 3178789) (lf 7305739393590442262542) (lf 11678113930)) (node (lf 1007679) (lf 95668450738206) (lf 1007679) (lf 1007679)) (node (lf 102762974726248130400518164) (lf 123156980039726) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727060930605) (lf 1130534358286712852) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12684861589) (lf 3375445) (lf 6789140491931134230550) (lf 12684861589)) (node (lf 1581247) (lf 864791194952532022) (lf 1581247) (lf 1581247)) (node (lf 12691900407449987481672) (lf 139654620758136) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 16175145169) (lf 13288128539) (lf 16175145169) (lf 16175145169))) (node (node (lf 15772016811) (lf 3506557) (lf 8707908128071660404772) (lf 15772016811)) (node (lf 110514274869385) (lf 1135024766928781398) (lf 110514274869385) (lf 110514274869385)) (node (lf 6376054815) (lf 7896017206044386557996) (lf 6376054815) (lf 6376054815)) (node (lf 113039213253971785714155574) (lf 7305586267904576503816) (lf 113039213253971785714155574) (lf 113039213253971785714155574))))) (node (node (node (node (lf 1138821) (lf 9372058511608756486326) (lf 8560172030501967134728) (lf 1138821)) (node (lf 61026049810447) (lf 94568939094032) (lf 7305793459875714990136) (lf 61026049810447)) (node (lf 8560262138234951729288) (lf 1144052856904466556) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1013431976714764496) (lf 9371909855430677545006) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 13490004101) (lf 3219847) (lf 130851279847436) (lf 13490004101)) (node (lf 93696104730989123407855638) (lf 14228414548) (lf 130856380121176) (lf 93696104730989123407855638)) (node (lf 6510223377) (lf 95667980976156) (lf 6510223377) (lf 6510223377)) (node (lf 16577781959) (lf 9127813128) (lf 16577781959) (lf 16577781959))) (node (node (lf 29139004465157) (lf 3522863) (lf 108861181181966) (lf 29139004465157)) (node (lf 4362575925) (lf 138549404860446) (lf 4362575925) (lf 4362575925)) (node (lf 1761367) (lf 131953610063926) (lf 1761367) (lf 1761367)) (node (lf 9298240007368016167084) (lf 1130512369261789222) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1466531) (lf 3375457) (lf 7674728322658879438870) (lf 1466531)) (node (lf 112713432342661) (lf 1135012667535679552) (lf 112713432342661) (lf 112713432342661)) (node (lf 104576584825608356753915930) (lf 7527172387765978988572) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 66528306044981) (lf 14496522328) (lf 66528306044981) (lf 66528306044981)))) (node (node (node (lf 1409359877) (lf 136905775456473) (lf 118756383326216) (lf 1409359877)) (node (lf 8781505959233624260750) (lf 112161125400592) (lf 7969885260326791331908) (lf 8781505959233624260750)) (node (lf 44535388872717) (lf 17046683664) (lf 44535388872717) (lf 44535388872717)) (node (lf 1892547) (lf 9150666024534118629430) (lf 1892547) (lf 1892547))) (node (node (lf 42333143965709) (lf 3293449) (lf 8559964868217642598414) (lf 42333143965709)) (node (lf 9076626847213796245654) (lf 16912449603) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 131956429430988) (lf 13690830878) (lf 131956429430988) (lf 131956429430988)) (node (lf 16175145191) (lf 16845471756) (lf 16175145191) (lf 16175145191))) (node (node (lf 30238650327059) (lf 3522881) (lf 129751902421006) (lf 30238650327059)) (node (lf 16980091061) (lf 1135014320024813612) (lf 16980091061) (lf 16980091061)) (node (lf 135804116164807) (lf 123158724870216) (lf 135804116164807) (lf 135804116164807)) (node (lf 140203907735787) (lf 1130534360702631992) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12282290311) (lf 3195245) (lf 129752439291926) (lf 12282290311)) (node (lf 1035937878814244998) (lf 963882476215304259) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1810525) (lf 819750793317302302) (lf 1810525) (lf 1810525)) (node (lf 136905641205973) (lf 15972917358) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 13221666949) (lf 2072827) (lf 6051198665889813790732) (lf 13221666949)) (node (lf 12282388627) (lf 138551552344080) (lf 130855037943876) (lf 12282388627)) (node (lf 130306155323589) (lf 900814488306286608) (lf 130306155323589) (lf 130306155323589)) (node (lf 7852564549) (lf 9150666036628746534988) (lf 7852564549) (lf 7852564549))) (node (node (lf 1171471) (lf 3375389) (lf 6789149494732342476814) (lf 1171471)) (node (lf 136902151184565) (lf 918841536836894748) (lf 136902151184565) (lf 136902151184565)) (node (lf 46734814781461) (lf 123156845821996) (lf 46734814781461) (lf 46734814781461)) (node (lf 16040960235) (lf 1130538755930636302) (lf 16040960235) (lf 16040960235))) (node (node (lf 253979) (lf 3391821) (lf 8560181044298291658772) (lf 253979)) (node (lf 17114341567) (lf 819754099167117364) (lf 17114341567) (lf 17114341567)) (node (lf 66526426882133) (lf 123159664394326) (lf 66526426882133) (lf 66526426882133)) (node (lf 62129722695761) (lf 16845930564) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1515657) (lf 3252619) (lf 7969876235535350530084) (lf 1515657)) (node (lf 44535120437257) (lf 1080980466318344259) (lf 44535120437257) (lf 44535120437257)) (node (lf 16980353237) (lf 1080980466318344222) (lf 16980353237) (lf 16980353237)) (node (lf 66528440377399) (lf 8707502788712033533960) (lf 66528440377399) (lf 66528440377399)))) (node (node (node (lf 10134610055) (lf 2089087) (lf 8560172032700990390284) (lf 10134610055)) (node (lf 134702322458773) (lf 13087653934) (lf 8560262142076933308496) (lf 134702322458773)) (node (lf 7449698319) (lf 954863182198259728) (lf 7449698319) (lf 7449698319)) (node (lf 7986815079) (lf 1130504670667014152) (lf 7986815079) (lf 7986815079))) (node (node (lf 44531361898505) (lf 3309861) (lf 9002839848374808018958) (lf 44531361898505)) (node (lf 1548467) (lf 100066497314846) (lf 1548467) (lf 1548467)) (node (lf 134704470319301) (lf 139649654702126) (lf 134704470319301) (lf 134704470319301)) (node (lf 110016824868412175078228012) (lf 1130494776001740822) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10551960965571011592206) (lf 3539285) (lf 6789149499130388987926) (lf 10551960965571011592206)) (node (lf 565315) (lf 1135007172595253302) (lf 565315) (lf 565315)) (node (lf 123709622509769) (lf 6420241642551826022428) (lf 123709622509769) (lf 123709622509769)) (node (lf 7852679251) (lf 972891879123910736) (lf 7852679251) (lf 7852679251))) (node (node (lf 59926403964965) (lf 3408255) (lf 130852890460196) (lf 59926403964965)) (node (lf 128107668906183) (lf 1135030259721961539) (lf 128107668906183) (lf 128107668906183)) (node (lf 15101321431) (lf 7527172396562072010796) (lf 15101321431) (lf 15101321431)) (node (lf 140204444672231) (lf 82472499068936) (lf 140204444672231) (lf 140204444672231))))) (node (node (node (node (lf 1138823) (lf 66528440393785) (lf 7674737322161552801800) (lf 1138823)) (node (lf 11142328850567594852390) (lf 95662008287248) (lf 108863999754296) (lf 11142328850567594852390)) (node (lf 630859) (lf 11677319184) (lf 630859) (lf 630859)) (node (lf 827427) (lf 9372080992216517935150) (lf 827427) (lf 827427))) (node (node (lf 9597722763) (lf 3326211) (lf 7305577264003856629774) (lf 9597722763)) (node (lf 135802505339063) (lf 14362894422) (lf 129757942218856) (lf 135802505339063)) (node (lf 62128917192781) (lf 112160655638556) (lf 62128917192781) (lf 62128917192781)) (node (lf 1908841) (lf 1130484879725854732) (lf 1908841) (lf 1908841))) (node (node (lf 99516339626131) (lf 3178809) (lf 8781587005880947834894) (lf 99516339626131)) (node (lf 4094074925) (lf 139646432993310) (lf 4094074925) (lf 4094074925)) (node (lf 65426915254295) (lf 109964048269376) (lf 65426915254295) (lf 65426915254295)) (node (lf 9298240007367613317292) (lf 1130533259983028262) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12148121765) (lf 3490145) (lf 8560181045397803286550) (lf 12148121765)) (node (lf 8412634141899923931268) (lf 954873077803057219) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2056413) (lf 9371864809538799108124) (lf 2056413) (lf 2056413)) (node (lf 112434676557187077582258228) (lf 1130537662458789992) (lf 112434676557187077582258228) (lf 112434676557187077582258228)))) (node (node (node (lf 2483134469) (lf 136905641238713) (lf 8781713103371979554824) (lf 2483134469)) (node (lf 1581231) (lf 116553870237712) (lf 7969930296323065118788) (lf 1581231)) (node (lf 100344827939109294114947140) (lf 1116978477548142608) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1925283) (lf 9371909865326282195008) (lf 1925283) (lf 1925283))) (node (node (lf 81000834017446539126980612) (lf 3244301) (lf 82472901722126) (lf 81000834017446539126980612)) (node (lf 35737953558581) (lf 17047249022) (lf 35737953558581) (lf 35737953558581)) (node (lf 5839167571) (lf 16107044894) (lf 5839167571) (lf 5839167571)) (node (lf 136905372803301) (lf 1130494775464869902) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 47832447049751) (lf 3227973) (lf 135249460641806) (lf 47832447049751)) (node (lf 1564735) (lf 819750794189783086) (lf 1564735) (lf 1564735)) (node (lf 122609976533143) (lf 139651399532616) (lf 122609976533143) (lf 122609976533143)) (node (lf 140203907735727) (lf 16845832248) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 8486322024707295297670) (lf 3375473) (lf 6789149506826970382372) (lf 8486322024707295297670)) (node (lf 44535120453701) (lf 1080976068271767619) (lf 44535120453701) (lf 44535120453701)) (node (lf 6510321693) (lf 1116988373152940062) (lf 6510321693) (lf 6510321693)) (node (lf 139104664461493) (lf 16846323828) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1543577607) (lf 2072701) (lf 82472767504396) (lf 1543577607)) (node (lf 1482805) (lf 10940022812) (lf 8560226107782356140102) (lf 1482805)) (node (lf 121509793800333) (lf 900815587817930768) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443580645) (lf 9372081013107238862932) (lf 16443580645) (lf 16443580645))) (node (node (lf 2080514063) (lf 3490077) (lf 7969741115451901263886) (lf 2080514063)) (node (lf 516157) (lf 1080971123422527516) (lf 516157) (lf 516157)) (node (lf 48933972254741) (lf 139649520484396) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040943787) (lf 1130485979774369812) (lf 16040943787) (lf 16040943787))) (node (node (lf 1269907) (lf 3539277) (lf 114359142055956) (lf 1269907)) (node (lf 1144019871287656622) (lf 954870335466537012) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 53332287332425) (lf 139652339056726) (lf 53332287332425) (lf 53332287332425)) (node (lf 1657386792527921232) (lf 1130522267014070342) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1044936279761125512) (lf 3449251) (lf 8560181053094384680996) (lf 1044936279761125512)) (node (lf 57730333810761) (lf 1135023662652096579) (lf 57730333810761) (lf 57730333810761)) (node (lf 16980353181) (lf 1144031961552699422) (lf 16980353181) (lf 16980353181)) (node (lf 69826975260759) (lf 78074452492296) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 13356032135) (lf 14093884496544365527102) (lf 7969930265536739541004) (lf 13356032135)) (node (lf 9002839869819446395028) (lf 12215148598) (lf 8707908152260916215888) (lf 9002839869819446395028)) (node (lf 12322920488879407054862) (lf 918844280247222288) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 7449927751) (lf 936833943771676680) (lf 7449927751) (lf 7449927751))) (node (node (lf 1225023080250834952) (lf 3260711) (lf 7674728318260832927758) (lf 1225023080250834952)) (node (lf 1564851) (lf 109955995164702) (lf 1564851) (lf 1564851)) (node (lf 134704738771141) (lf 112162266251316) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104127639725) (lf 1130522263792844822) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 15101075613) (lf 3490135) (lf 7969741119849947774998) (lf 15101075613)) (node (lf 1614019) (lf 900825489529700416) (lf 1614019) (lf 1614019)) (node (lf 136904298930389) (lf 8855211860285916020764) (lf 136904298930389) (lf 136904298930389)) (node (lf 16443662515) (lf 1130534362313244752) (lf 16443662515) (lf 16443662515))) (node (node (lf 11068532865973856059404) (lf 3539327) (lf 7305793449980110340134) (lf 11068532865973856059404)) (node (lf 128107132035269) (lf 1117024662070427760) (lf 128107132035269) (lf 128107132035269)) (node (lf 12986944728738600517712) (lf 9371909854331165917228) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 136905775440055) (lf 9002749773083725561864) (lf 136905775440055) (lf 136905775440055)))))))
set_option maxRecDepth 524288 in
private def p34460 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25049c883bb07d2145c29f85432202441476190ed218a223c41686750c9e1abc4d789b1112e22644788987033615b415f8d2f270a34a2466c9e31199274644e89d09da73b5476985b4a2ef184c22a84baa2831abc0cd89bba2da26ba4d2c3e92721224e3378059073d1cd633e800b001219243a886d30d5e26b444989a51376189c3f08734919f0a14042805f00c2018c02d88cf228245dc02d935d230d4be64ca8942a30f017c030805d01de42aa8a0c8cf050a0214030806300ba016c8d1918721b6064c0df86990d2a1a3c0e081c3222a444c88790c7228243ba8d1c149004e03a28c3c285119e016c9c3935d25f145de8bd8193037e1a6434a868f0382070c8d291a3233e45c48a0918ca2db278c478514190464e7a851c0f9010a0174117822d223e44640e381c10386446c86493ab21e1233e142823f01f2021402f806100c6017402d90a327264dd49d18941119e42ac85b90b5045e42ec0e081c321524eac85648cf80be0184119822d230a4604467917e928318541f8938e919f021402f8061119e45044a09177230e4e7c0e7916ca30f206441382dd04ea461a4a0c08500be0184416938326aa4e7c26e843d22da461c8c1819100aa19a410482770351233e33a864d010a017c030800b000e000426f9383071e45dc49e8941112e22644d788cf0d5e047440c825f05b9428e142838701f20184031805d0106016c9c390a3221643741c0869b27220eec0e3853308354eb60e190eea147018c02e805b050a4e1c851823f00c2436c1179113275a18540c453ad80c2018c02e90db010a44340e381c10386443c86390ef275720b49cf50a380b60e0485193a98a660fc41da50a380b60a149c3823f010a017485192f8a74f10b421e86af21c626c43b68899096e261c2fe856ca147016c142937721454e9615f8d2f0e4e34a29d1c3f327431a349c852f980c2017487550a38702016c9c380ad0d364e441dd83f3048208e40e18543214610b405b80b9096e325466685d302ba05cc655831525f14e7e33a864d001200049aa939d8d5e23e605c89b50332228645088f8a71b05840555383801600043268675105a1abc999838ea6eb42c4116917aa1470704117938d270643cc851937521954e369c690f526ea42929c1d37d22724e0c87c539b937a261a9ccc0a701d54e5e2da82fd02e54e561c083b4a72742cc116917ca7230e041db537987024de29c7c24109714e3611681c1038e43329bac2652679054e013815291c74dd4471538b88fa4e2645388e8915b22b4471486190a221829c3c0eb004e05229c2c5e710a61c9c240887f25bf4b7c4b25383905a4d529c0c22d217d4dfe36b8744a6fb208433b9334a6f708b485753798d360eda9b5c37f10b20fa486e869b045e4daa9bbc107029125864b0937593ea265a9afd35f06960d046595373824a048401853718c761f1a9b7c245198d4db62ea850ca6d70eec2a1888ea6d31a5c9b3c38107754d7e1a5834926bd4d960bf8c92a6c74d04302536187021a6c1dd535f847e32b29aec1930d3606fa9adc5cf095611929acc7210eb54d5e2618512917f275c45f53558cea4cd29a9c9f512c14d464de88ce9373275c4dc534f8ef61f129a6c5cf08c94d2e2e89349866e4d1e42b8872a68b278c49e497993ea25e29a1c8d91331229e4538964920f27a448348ad915a265c3025341a5a626624bfc9a112fd4cfe452897ca67b002c00480010cb60e340cd933b9286265447b5339927a278c4c249199232277c46d533785b61b3c425488990b2222299ac00b000219341c686af266724f44f189aea6630584075532f8f2a0c8c432532d8dae1c5a995c9f30eb54ca648c89df13d54c9e34586d0a64b18a440753238c6a18ec3a253218c5218ac3a2531f91be27ba98ec691101d21e6393887926371d744f9c9f313ea26fa98cd2ff0dde27b498bc75b1387229c4e152ff864a4bfa98ad2c713c921e642985f10e4e21e2989c79519f94c4615d930f860e08da986c195032e0c4a455c593119211fc4558966a587214c39392c2a5db2144976530b914e231407d5309926223664f488d8a60f4b141b248c7926a03ec454c8a9118d4c161c183850b69031e06381a5041d4c0e1c0869300fa0eda980c6ef03fd4bfe2e586ef10cd4bf612892f6a5f7037c97cc5f325a14bde0f3833306254bd60aa85cb02cd4bce42882c50f2a0d9443192c5a5a624c2451c851064e1bbc3ad89bf138222b4451896113ce219c2c792c49897039c62552f18666067c10752ef849e0a5a976c5cb10c94bae33583a0a5d323bc973c9e111f51d263a486330e954b9606f92ca81df03bc00f80f0a5c727fc1b28937915624da48bc8ab122d4b8644989a50c4d4b6e96d887ea5bf27144fd52dd84464b6e4fd8913938a244a96cc223137e243e4fa890ea5af130c28752d58eb6219c4e092d393d2279a965c85325954b460ab834506d205ec967c92f259b27d447152cb8be6055c393835310fe05ec964c9fd11d7268447552c793ea27ca962c59308fd4b0e1a385f110fe4b061b492bf93e627d449748df9152237a95ec155016a05a495dc0fb257323644f488c298b34ae46fc80b718b14ae605a80bb19054ade24a836d8bca18121b5c36d05be0daa95ac1570bd20d140bc52b38e561d72304c42708c5181e304858f0c0d4ac6371830d0b69) (ReplayFast.packedGroup 6 0xed6054805f00ba4e020dfc531077102a607c806100c6017402d80a9037e442c1da920289ef13dc28285b4837f02a40df8d30830f17f40c34d3180c2018c90241bf8152018c02e805b032634c46c09113045e1a540e381bf221e0a8415790ef222a19dc4118ebc9b0302a4031805d1a62016c6c090c9038e443c86f82a1055e436286fc1c7221e064c0df86990386436688a882321dd43260da8d810152018c02e8d310e6a02140e381c1038608fc11c910f218e43bc6868ccb105a0b1405c910d267a450487e4d818152018c02e8d311b02071c88786751d7b018c02e81c7221e1cd40428009000207040e190c721de193c35789af1362225c44c88f11246066416481f303f20d84126876d222136060da80a900c601746988735010a346468786cf0382090411c910f218e345c665939f0ea202e487e911108ae3442698c05b076b08b407840a981f2018405483b52411233e01380ea8dc306242e98180876b02a4030805d00b634c41da8819119e1b848708d8121be18541f8858a9b032064410882d104e43a486b90e70d2e1dec1528812919f14cc2a190df21d2209441090d703b243821dac0a900ba0184698805b1b021b848708ebd1d7e0e0404283b50776436431486330ce61a4c99a90e5085a10f49cf90e3119e43026c0cd3100c20174054854321d214cc86f85171d7a3afc042805b27460ed487090d90cee19349d3937c9a6302a4030805b01de4cc40759399004e052c29f85391e5216d4309823f0311269612c831291f3175423446e187020fcc34683b88157094415940a9870203e4042805d00b60024000869b015202ac15082af1a62071c0e088f90a660ee41f586e121e2448c88d90c921fe208c6c046e18dc203a247ccd310382071c05582af054202a407c808500ba002400088f901de43c4891911b219219dc32786af135e225c478819b0332097c1338265017244848509335020e269487f50ed80ae04ba851c31d06d134c60da80aa934b015c284812e91f323e491092231042489247cc8f924ee209494048f9905a208c93d488fa2da2482055c0a903260e0439a80f9010a02b402e805b26ba08b41178227038e07040e1824104723b24878911f223643246878d1719961d4405c911d1a22223c87f83eb089e0e5c88c80ab1a6200c408390a0911f02a402d935d0d360e04851853307751b86013814a845727844d640a9810a0174370822b0d36269402d935d0542064c0e381c1054e0aac1578381001200044a0939107760fa429f853921da3b0c8819101220e431441680a90cee193c42586af11f2351a115c1b5045608bc37089a50d360e0439a808500ba016c1208d0f1a2e0fa41dd91051d8614fc2a18727111e347287ac15d272d1b8634d838100b61b841dd4d818c9a19dc9ce933492cb31646cd80b91b011d2e083814e8dc3150c299853f134a1a6c07c808500be018c02e805b274645dc9ae82a105560704425874b0dc233cc66081570be605dc47489c512ca12043908733213e35ba370c6e1224e208c87946e1904a208487a40a9895606240c18371048a05742ee83130b6a1b8405481f08e9744cc76b912d21a643e4445882d273e44e43b4874aa2ef1cd4117822b213e06d411f82410472345c6868ccb1a3a437618c92c2a13f216444749a5845a03ba4c3c9bd124525061c093a8919f1db410487188e6b0a1407c808500be0184031805d00b6002400088cf130e1cd48ce90b1232a45ec1168193037e18a431986730d321a3c0e081c3234a467c8b8918d0c9e208c35789af112e23c40cc81f303f245dc8d04735850a017c030805d00b61cd48be939326b91cd6142805f00c2017402d89a522f242ac1f493910d261a5c8c29189230e460c078806100be016c9d19181010a084439a8821128245fa4d2c05f00ba016c34d935d134a4dea4c3c28501f20184031805d00b6261c84f910b240608b48d1509f930e427c030806300ba437486d538588ae4e0e3b684b6a6eb130c2da509f930e233c142808500c6017402d80090002064c84f81bf0c5218cc33986990d1e03bc87e9115221e07040e190c721de193c41186af135e225c478819903e607e4888917788ae1db438c509f930e233c031805d21ba43f402e806322820a1484f93aca2830ff430a938ea13f0174031910d00b608bc889914126ee427a8a0c08500c601740e381c1221e431c698c2651a614376142805b270d34c600480010cea20b43279140930f233c14280f900c2017402d898726ba34c407790dc9a630a149ae80ef21b23afc75e83b587d20e049c883b50c5218cc29f85391a6216d4224842b002e0e7a698c61308aa12ca4c3c8cf050a03e4042806100ba016c4c38d31270e4372698c0ad270e436475f8ebd07d22a2c120823922ee34e466780b501723274698845721c61bbc0fc8d3d21820cf43378059035205cc13b8874a6d7199c22e839aa6bf0fb49d0518788ae1db425a4987919e03e4042805d0d36261c115822f045a071c0e081c3223e43fc878911b230e43229aac9bb0d5d461e3278675048208fc1c0806100ba016c004800127220eec1f5853f22324dac41686af135e225c47893a50335261e142805b0d36233c02e9387038e4e444c383e92205261e142805b0d36017404288cf270e070c0e08241047e08bc115838126be03e403180090002)) (q (ReplayFast.packedGroup 6 0x12c04c43b787021a341fd83b6a2f31fb48bc89028a2b200415b45118a22166c28a544d84d23082a23c06d288d0e861bf83a0a89718ac3a35449809202620a9c15301d1187e30f8619286f0a2c0d8427386fe014ca1b426f84e609bc1895447a8265014049498589c21e82049c18f012515be49e84df13c626142b754458a2e2042a21c103028551060b68180a7bb1a341c083f727b950fe1bc829527ca5064a02d405129950f6031808ea87701840475439927a278c458808ea86f11841cf445f88be11442da54298cc250a229bc5370b6950d610880ec837f0e0434583f7037d50ce0b6804f019950c63f88644a85f018ca0942ad8efe0c4a154c2a9055a0c4a8bcc92d13b527464f189a70c4d21ae38a871910d645e24a1c9d1128550b604f80eca85705b4095538f831e0184049c685271d024636b8718800302440008092a8530fb4368542786ee00ec1c754258dae1d1aa11c7610d121d1aa10c517283f0a140a7537f8ec24dfaa0bc37f282d4b5646c88e48fdf4b5449e47eb8fde18843f5541d80764fdaa0dc18f0d0a0a540d8541780ae505aa0cc18f0d0e06c2a0bc403074150560c7828b036223ec4f088af0121504e1bc86830a360eba4dac9b512055046145882904d244b49f0540f802a009433584ff074150360b6940b802a0084280812aa813140c13a812ea80f20444098691088d50164ca8900a80716942315401841a118406753ff8c921aba9fec691102e4fee31d874ca7f346344d653f786ee195c26e838ea7eb203c3a086448a9b32243938c8e8a97152c2d1854ca6f301fc9bc53f3898615229f8c77b0cd619129f7c4df071d4fb633584ff23494bae1bf92eaa7d7017c0a18003011d4e66027816d27314fa614a93e0936b24b44da86aaa7cf0dcc0c053e58d06148c1d753e3a78a018c4d9808f116f265445b42b98d2e01d41dc42b7856e0bfc15c5141831a45029f0c18f27a94f7e0c7828d036249ec35853dd8a660ee29edc019002a05229ecc01502954f5e0c781af266a023a9eac67b00d206c21d9c38107654f4e0c78103051606c49e8c143279f23fc469c9bd11a54f3603c83b685071fe43fd814c84ff0a0c17b827e9be314c41d947cf863a0c5c18c8df082a3167c2cc835b111505360a8802102991f263fd83b48e3f1f3c31687c88e371c7c315871aa79712ac2e7846ca79321442e380b921ce1bcc0ff89ed1213271448453c7893212346a2490d927224329e2c6790d5d4f0e0f18222a78319bc0d453bf89f216d24f3c4991145244611189e713d224429dec77b0f8d0a7e33587c685370a7c14d8312a10302e484053bb86fe19bc0d4811f024e00c406183a2a7730d6415853b7820e052a9d9c49927654ed633384610e3d4ece070872b223d4b6e111885325b54ec649689b48333063401f81f903314ebe083812ea75b049c13e4815813e033a408c8110c6a20529d5c37f0b9a173c1d153a98dda4a229d3c9ff12570bcc49c892a9237277c48d53a58fba1f6468e539f90b24c329cec80f101a0abc2a35399813e03329cbc16102ba0332262c4c50f0d27364f189cca727027c075538f851a06c29c3c0230c894e061bc806d075d4df647a89cf937a273a9bdc25106254cf60c986950c894cd697388ae98e70bec2da4c6fa66a31cc3c98c6ea66b1e543cc8c8691e323c496ac9e3116149ee97389ac92d726544b55225928e278445748cf8042233a910c4e913d625ce4ef8972a407214496a51a586fe101402683a0a347191442d87810b69468620186d093bb0b0c68d48a586860d92417c9eb105e22944ee519f863a218a8cec37707194656477918d93c2251a8c4c5a10b6611928c3c18d0331218e4288862a30b01c404c5183985a308c09f8c1aa30321441918862a2ff1a24368517790b645da8bec3770c9a0f541c65179840a0c4a8bbc77d0b694506132864f0086066a89cc64d07b21aba896c2c711f6278448f51158f8221c206ac41f0b761102068c0d1002e0352871d0e30c0544462ea839308c9441e42c85fb1016222a881c157069e039c0bd50ff86ae21643f8888aa1470d0c85150fd8f7a1eac32250e7864e1bcc43350e58c0a438e1b490e1933e268449a487390b20d5c2fc888b0d220cc42e888730dae04ca223c5f921b1110e2218593088d437e2e386ed25a9436642c83571119432629490b9a67e239a85ac1550c0613840b350af8bb621ca75ec4951b031c9c945413390ae21c4439877b0cca1912096c12d003204ca698c0570739225e45888958026225c44a49238dba10aa1ddc07d0775234642c87f11116168c3c3489d8c0a21fc44cd2c7132d0eee1c085430d2e0eea39ac35d213d0fc6330839a8153193c0cc40098152017c0048063234d0ed61ad8888801302a407c805f001246b2078c5030b0d021644e88d08013018400480a900be462a004c0090d360e04054808500be017402d83b526ba071c07890bb216e1da428283bb27221d1c40583f107d21b5c85e90b5215e42e421e937c81e3016c02e805f015200241da80f08a0b1da43a443b5845a08bc85d40098d3602a402f805b038e070c004939107e246d48c9882d236100261da81c30382071c0548735010a017c02e80090002141485b90a9215a19d432786af135e26c444b889911e2248c0cc82c903e607e41b0824d0eda42e2282c05b01e2) (ReplayFast.packedGroup 6 0xf248e14895a3ce47cc8a491d527da01349eb8099112a419c24993f522e64754a06827f289a451a8b9d1f10792478a44ad3f522e60a2c03291d501ea026c44a91dd184522560c793f504fe451c081803d140e308444a826911fa26ac8f151dd80421404a05812f02de094413d5067a0ce0f248315149a3ce45240ed91dca2934524a44c04d29115156343806b286e504447e92e721a24d144d693ed218a0114a1f848b22f947468e39145239a472c8e8838ea73b1a2c4189454a3d314342d58464a2e311cc8b851d992d224fa8a4d14900ea4e748ec91d707aa47a2359c8ed0b2d1ac635986190d61523e4d686a8a90b142497551f380ea4e528e8d1f323a220848e6531990464c62a3fc075273951d6214938ca2e745cc1e49170a6230d6498853d783b64f5aa32d0c7077e43129ebd18500920134019801900e2479c0a7828528ca4f5c86690c7209a43149f1893b25ce50640e290c0a7af51948f38071230a013402493d708e6418c07a8c26a8cb01c49ca53d7a72a47569eb91df07aa47528ecc3df07a647628f0c6ad287e19248ea827323c15146966817892d725ac4d9543f8c9a1ab2a02c69307714fd68e683c923914fc686683c9218d4fbe86683d521894f96a029418a7c710dc8be53df909a1dec42553d787920efc8ec51f3904a20b48f953c98d8a20dc41e87870c894c8e991880ca2ff4c848bf51dda79247741e491e8a29345248ee83bf23ad45261e983c723a9451e8a483c9228d4f261ef83c723bd4eee34d83b8a73b1a341dc486b8cca21aa85ac5bf21694d9634893f4a65f1a649ce53198cf64f7a980c06127ad4bfe1e893e2a57b06449dd50df90a2437a958c8512631468619292bca22b013ca4250e78cf651fa4fac06128c127a619393c893c7217495849e1864e4c024efc37f291d27661e6947493af0184a32461f80d2187a4e5c37f27e12716036943e937b0de49f249ab80da5142054c18d015126a642890e69343215c88a487390e6111a06ac48901a9267e33091a0932b4d94659416782aa059a0bac15702e905ee0ab817a90d32144434419d831a06720cdc18d033505a60aa816882d705540b5416582aa05921c8c377072105f60ab817c82f3055c0bc417782ae05da0d9c18f036506b60c781ac875f0de41d741af831e06ba43dc85310f52206429888090fb214c43e499390a24bfa4c8c851265d2196428886490cf2144433487f90a621fa49cc3d927dd247649c891c91db24e447648e192722382464c9391191249e4d0892692bb26844cf492d9342257244fc92d113d22e649688b89137265444d494d932a25324adc9c512b5254e4e28952918b2714462495193be2542465c9e9119522464f4889092af27a44ab477993ea1de2494c9f5125104164fa8104931f26f44ec496993ae25a245ec9e31179004e4f080128ef3272c3bc46279356189a4c6c9a90c4d165e4c98596931726342cb4989931e165a494c9890b2d249e4c885969197262c2cb42f392520bca448c92705e50416465810480272244009489b9136004a44fc89f0025524e31d8716a9231a4c1d9541980da506215cc381057150be1e7942ea79b0e049e653c183224f02262c85b0989066632a819892470e0c49150af90ae42ba881c5f3220534c61bf8d30928301f44a0536b86fe4daa1f8c37f07e1043e0af810e8f0f216c3c341f1832a07c2443c859110d222e42c888a911b2164446442b870610aa0b9c15d02e506a60c881a8873b0dfc1ce43a386fe0e8a371c85d0dc521c642b887090df215c437486d90ae21b21dcc381077109760cb825c899f0e14267487590ae21d2976c32925d90e7e1bf839e87370dfc1cd53d38d2e4f4a883c35b220d4d7603f935c91270dfc449548f88b20e7aa46c30706020acaa3ec4c30a890e3e1ec838ea7ab1dec40b41b18cf6063ca3e81b0a79f01a40c79443279e4f52a45c6972721522603a8098a90f01d49c853ef808a4fbaa42c16d0252009c065548380ea52063499390a84319dca3e93e891f70fe41c08531057108ae33c88fb04564f12139c66704e54bf61ac92fc928f097c0974903925a240a47dc18f06f223ec4a381b128420eba4bec04b2309253e2148468927b49ec35645298bf61cd2272c3610595135e34886d70c890e3e022913926664fba1c6c04506f223f448189e3125a24f44a7838d071e0ebc27284d70bd6107c2cb897d0a5151fe411809328fb49ec3574df18d2e37c24b8c9e912e14fbe1bb864d27dd51c601d808ea77f0de4a3853b5841a4ed2283c507277d51ee0c7821b035d51e61bb838ea8bf2104a2f5477831e06c2a1bc18f0cf650daa3ac64b104e4f12a39c037011d51c628e83aea8df14042c4546d8a4a165c4bec97d13be2632a35c07926cd4d8603f9360a76322e49d886aca8d34ec445c45378a7a14da9eec07d27b913d627a85b4a7a70e0403e85430771269e03493d291ab1754287489d8bce2272007c67d0da61fb44ea89db13c624b44d388d50c4e003c0a1546786c20602a32c269103e51824dbc9e3136d518e32b84e70f415186146912d01254f460318103052a148c9e89418a8bf13fc2c454178cc2505aa2ec9030f4224b44e9545b809a0262a0bc501282d24964fa892505e550a63469428a8b3137c022811ca8af0ccc14054558ef62032a29c63b0e8d51461459418a89f))) (q (q (ReplayFast.packedGroup 6 0x55de25f8928aaeb06d415b55738e7e55b2ab8c48b2a8155be2fc956d86ba2232ab5d2d329c955a63998222a57f4afc43e55678ba24d1a96ec73325ba2202ab2c1e313d1558e05c9094aac30cc49a3555f8b361522aaec7292ab70d4c2fa887e922f088c48b847eaa0b0444a8255598b8e219a3c0c781099d555e41792ec82fb4b240be5555922a088aaa9c7fb1115245647589148bff11142ca85feaaa316e42b085feaa9f19b43348874aa9b044427654db8bce536aaa5c1e303fd552619e93469353171c4d45547822213aaaa2c41f0889550e3da8870812319940485541868e1c9c995c5f1265554fe1a3950d8bda5432a9ec34710f954ee399913aaa1f17c4a87553993e25392a9bc3230f362192a8ac5d1067617e41ad93471116223437f9514a9ff0ceca7f55358be60d4ca8755338e5221faa98c25104f954be2d28468aa5b25cc20e84e9070e1192a95c667074154a649389eeaa4f1f4409a82b686cb0d94a92d2c510cd548e28795218b5611a2a8fd4d3087d547620f843eaa370c8c994886492370d2c2f7813f0fba05f414b88e79236239aa7fc5d129fd5466335839eaa2f122c95955158d2204caa89d2c710fd54464708976aa1f1c9c43f550d8fb221f2a85c19f04f554264e1875caa0f130c2a355058f1209f2a81c41f08fd5406394932aa9ff1c249a354fd84ea1c7aa7dc07d26ed4cae995887ea9f34e2423f54f78ab6181aa7ac35310fa53ce964817aa9e31a5c1d954ef8e6621faa76c7db0fca398a994d32904d953ae43f92df08fd53a62e1879310c9539e2ca8444a9cb1e4c9764da58de63692a71d31510c9538649389fca9bf25cc27444f389e616d2a6ec7e510f9536e3ed887ca933526421f54d9a9ae110248bc91712cd535e4ad88dc92ff25fc4fe54d58d2e521aa69c92d13dd534621585b4a99f27b4a66c95b0889532e281871ea99304d43e882b4a2f7229c23e500380fa4e527f7c8c511d13fae8bd8fef00da01ac7f54fefa2f6400c0348feea2f7017c030806322f5489603083cf0d0e023c91283aea98f307c0738c1aa8ff0feca3f488fa8ca099c44754c58d0e06baa55d4ab0625054e03b8152a98701dc0a554a7a94e023aa60c5f9111522562738894871b0a141c69476a97f19bc1fe89dea97b097c0cd54538c6a514aa5dc925294b24bc1b449478cde52923bfc65b128d09763bf825ca97312246b054b792f61492a5ac0530739433e1f590cea967192c414803725fd14fe29f9366a96319bc02c83a29247028c49154af92620d9a9d8c67907a200e432793b0a95b07c418954ab8dbe07c2a54c63b0c561f2aa53c0090001529602c83a0a94700d433a80f90eaa4ec69d8808c8a5f14bc29585b4a94311242da5323a646066aa4fc37303154af695e80caa93b0fa44ef43ff8cc20ffc4ef548580ae52124efc05313bd526e222949992b62622a1ac66128694d7e03f935ea8cb099ca32549780fa4e82a4ac65b23390fce34683f2a8cb19640cd5455884e1b8aa26c2510569223e44782c6a6474c8c08e54378c2a12e21f9c3f3279950d61f6839e9177004c45d80be8b17145c30a858aa85b467499986aca8430114132819aa83f01a41459476a81716642a454058c524e429fac9451142066a9f8d31510fd4fbe32d9187267651e29d3d3a710f50ede03a83b6a7c701d49d053d7a2da066a9dfc06f01314c8e9a888f4a3e3009c09751eb846603b28f1c2332859251e0239479033613444a351e18cf606ba236c06128e5119e233859d08d9477e97391df2832009ca0f51df8d0e01b49739435035d13f64d79345091a45f227ac4fd09e9477603593bea3af1e9432242f392120bca8eac603119626628e8c25104f10ae60e282b8a39f07bc32251cd8a3e1fb28e5c5090745472636f80a103e1471e6b3855b1ab1470e3489322a38306043708172a2e7173c30b517186b60c4a8a5c163229317f40c151478ba221b28a2c6670e29434e3499366a1a301a4a1b50cd9252235a2b7c56f1271431e32694208573076c15c50c58b9a1432861c55b18590ae68fa90d5218a0ae48f391c503ae430c8e9867b00ca0ef4a1b92e7135a11cc86391ed07f24792863c82d218d430e1f790c2a18b43548629174a18f1abc32691daa18b431486191e6a18b075c15c8095077a0fe41f790c5237e019c9db91cd0cf6472c8e3914523a224e41c786971276206441392e7239e51dc3bd8285102543168fa91c500ce43148eb864d21ce0eec8f550c58cf6019c41691db0c9a42a41c790e7050a053c08383bb2295430e23991e4a18326bc35750a98c9a20b40d842b9838a0ae284ec64b10521aba831c04127c5225632b94788573076c83190cd27ae22548f390a921820ae4863867b00d2075c8619437120225341d7851d21964b9c4d69455213a012c6138499287e1ab48628647219f14041d042b980d201d415c940521a6433c3aa931903ae430a831d1f3112a4f5c8f381d721a2019423991df2382472433d943725ce26b461380f50932478483150d1a2e2479a44ad1e7112a43448608073277607349f850d1a7ae225485491e722924344a3f9465282e4274863868703ba430c1d389a6a1a34fc486693ef00ea0ae4a02867b27da434c86790d1052a206c3aa864b136a4f8244ac1c503b62252833c661073d22568f991e720ce075c44a5067a382) (ReplayFast.packedGroup 6 0xbe413d568d8b86219ab45c2550f0d250e4a18044ad1309543d488d08a531fe4294568784a600c2a84d5091265594e3dc8846aaab17541c996530a150a46881834f2aa9087610e829102e9575e19385cb2bae593ab42c5dd02e55a0e46c964eaccf2024b335681acde00540269367083159fe4548934acfb109c21481f0a39f4c348e78312acf701e420b5679a70e191401580ecacef0954189567581ba05eab39c13f02e95916b228280ace3014c1d1566f8836104403a9366acdb037c2f9817aacd7049c0b956698e861912b33c8050c89599605c9545891a5512b31c341260d598697681110f121442b2fc5ef02f5597606f92d0acb71d04a2a49e9863a26a44f489f105d6596649b8368acaf04fcb2ac5ef02f1594e2d58462aca30ccc09380c902e555663769558ac9f172cac3564d9326172c98f9586837b1914b0681bd05654fbe12893eeac8b0c1c107560d8fea1ffc322473d921e24ba39cc7390e7a1912a80c3512a01528e1f194a2a57b016495e489d90a62272639c5db18e5581e021960cabb319ecaec4365863a0d92ac7c5e52b1d535e19294d6a87b0f3ca1e456f87b215ba854c3d9215150560309414ab9b1eecae6558d8cd65632a99c3512a6558163259606ab3f1964b024e6f890a39baacbc4892b3d56562f89596aa1700dcad854f58bb65652a00c5f529e94fbe199950a88db0f942364855808e4fba0acc053280104160ac81048ef321543bc5629864a56a2b12c5f52c8953761a694dcaa6f0cdcb1454c586525892a4ac0472929507603694c4a19f170ca9b489587b65072022c045112914fe349853e9be3015c86749bd870237c2035c06b13794bce18e92f2a39719ac8e555678662559aac0c5df2b014eee03f93baa78301649e044d786ae436426b888a98e7215c22b844918e64d1ab25d53511324adab24c5bb093e1812ad4c5c92b51591e2e48367261256a2ae6c251024e5732b22c35310f9541619485cb11b24b4c0b3950525d9590e0da93b8a9bb17b4a6e56418fea1ffc37d563f8bf20d6c445563d8b9e12bc30b563b86320d8aac6c39b0bba5632b1cc5c52b0d58de2fa92cd258e05e4147887cac371724b0d56358bc616fc30150c9a19205e2b19c17b1fde03f2b18c6032c5f226443e562d868e5402b15d0e10c0958a63da886eac4f0c74a7456258b9605a2b11c3571a3d588625180faac3f1c4c857561d8bfa0622b0dc0b702d11cfe1ae873f111158662f9888b110e0cfc39094f902f550c63fb9430ac2f0bc41a083632c2b0a1c10e445d889e11742da55c18cca5702b09c35d01dd584617382e51311583e01c864f25fd5836270826b0239478603091e08eff4d148b6877ea397015c8e553e3880e4f8aaeac7632ba9582e36b96098d261d12b03c67710361abab02c26b0335580e2bd884aac0300549c855ffa81e4e42afec1cf04f924f649e81aeabf71d143fc94f0abf30a2c0d855f78f6621c20b0cfad009e058299dc65b008e4ceaafac0470cb6461a7acc4791eb14e1e0129386a677467499d9186abe716a4181888ca843196ca1055f1842206baadfc3e92b7d57be1f495eca6c74d8c43355ed88ae224aaf5c7632bd9518e106845b01a105860ae81612bd5250e4a19462abdb1a541179424abd7083406555e98ed6197438c53e782ba4f9aaf3c6910e8d5796025812aa64719641359322ab8f19acae355e3a5d2461aaf0c4ff0f95012602480ccabbf08cc07755dd8b6605742d0816101a2032c0298462abb717d40bd55d98c921ab27b3c06f26613b262e5832910cd3a6e96783669cdf3b1423a84731ecd31661b18909126530fe62c8c3e9cdb39bc73680f301ea39fa736ce6d01ee3aaa737ce6f1d3603e47644ec58b6616a42d085af1d923b4c2388ec4abaf23844f88866abab1a4ca1252258a3a4892adcc687134d317e62f80e11b75317e06e8cec9897312c62f44018cce013420095b8a847037c74d4c578dae508a61ecc7f187a02ec62b55d38f4a1e1aae3c3fd2b8d57463938ed2ab9f05740c15371a6e21c5aae6c2d104f955f602a957cab971a243a255c981763152ae3c4ff0735571631d871ca763018c9d854a7806a529aae1c063075d570636b933cab7f199cadc55bd8cee208435755bb8cce0ff4adcc457073d56de319871cab6b146c91255b381f2022a6bccc571af202dc6fb55b180be0222ad7c65f107a1b42ad6c43d07ba4672ad5d19d0fde0232ac4c5e92b11510e02f94429e870d141b34ea59e8610e421a8ea49e873aac21e8f429343175c19b89a0ab5302ec0b446fb8df61c1432254d7891216ec05d816929ae567a1b2c5bd06c9569e19e85df2b024d1c3d2959cab4b217436e85b4876312b438385db098615cc1c983b10a16182487e55a38bce214c0aa85bf119555f613b957cab430dfc1c18462ab3f16ecaa2559d8e061be4322559b8f5a1efc322559783c60384acb55998c6a18a43e5559786a21ccc96d55958e0e11aaa6dc34d29b5564e24b85e52b2316fcac393430c09563e06f849702f6238c30346b58c0e03ec46489a287631ad41d88410ab1b19aca4283a12b1703140b9558982f60806471860283fb080417181fcab0f0c9405a8168ab0b490481583c524bd560e2ec87b32b030cf4438417d86a605f2aa4c5df2a9155fe18c954aaafb19b40d4557b86ba55e63fc85fb1115)) (q (ReplayFast.packedGroup 6 0x18d49fd564385aa590a485c90b03fd47c600b91f0ad630d640da83530bea590cb5882b2ac3f0cecb0f57a786761e944384e9b857e3a6abd2d2cf2eed5e8e33587ca84db0c841369778af434b54b50579f8052008c074579d8d421d72bcdc027004203b2bc5c7f92f155e662ea85b508a2144abbac3292ee95d3e1a3974ea7ab212c9ea884caf2f009c0664881862e5e220a2c31b06d105062f68880800f05140038140a6130c6c984579586465562bc9d779263e433abc8c801109557de2eb95f6af1f107c246847e84db046c136578d8cf651dabc5c57527e559ae1a8966aaf130d1cbc3c2c506cd5e16383886caf0724bc963950caf034b3496395db2ab6035cbc048c7918e0daa178c92f057e0bc2a7ac37f07065d94a7a56cd8bb65b32bc0c721046d5b1648396c4ad9b1c343d8886ca3af0d6cb6647978bb642bc43886fd0e1a475a3c6c78d0f2e189abbfc68d0c890bce395847e84c71ecc43641fb84ca098c17981fa822f0c7c08b561581c25852ad4d54b2d3656a244fc2eb13c10bc61a0963a822f235c46e892512120bc413081fa8227044c08b889e925724ac4f88862a6e319949b8548d84b21e9c2624227844e5232112d30b2cd9088611282eb04415df6baa85ab222153be1a894ee8f6f1edc3d39668aef71edc42657798642171408d8166aeef0d041b35775adfe4c7caac56578696595abb9c6290f8d239e46c8166852f04fc2f7829711ce05e248cc65f0f8d09b648c826caee31edc32248698b960ca443494c4aedf00a400d80cca1e30e141bf850a8f47014402782788f3f1e8c30d879ea0e341c480580f321e157f61a3950e850357f414056698e8259a2bb6c64f03355dae48381feaed34e4c03c806f08295d9e00a812aaecb00ac00e80caaec717d41a98178aec30cdc3e085d710e958de1a99636abb70d4caed575f8baa11ac2d58512aebb0ef4a4a4cd799ae0622badc1ed018651d266bc23f19ad5d6618e92c2ae0b17cc06f84992e095d5e2b984c32eab0e4c9b6441d883a11aaba9c6650e2d5d4634c8812ae9f4b8c43f475993861d62a79d55b06a617d4a79574d8cd21c5a440c7e511015d2e12887b90f5206f2995c72709324caaba4c4c30ae617541c9850aae8f037c24c930b2e855d163198716ae870d2cb3657418baa5c72149c34d0bea58941498178acef216cb3b573f809e014413f573d866e550a9bac5d526e9562e2ee83352b155cee3bd93250f895ce64bf8524ae6f132c2da573586320da29d6c7c127595cce0c8819704f52ee65dc8bbd00615ca63dd85d92e5153262fa8353259a4b1ca64555386b6554ab98c2790cda09f2b97c07d029d5cb61a880e10e6617c4246841f122d5cae12893ac99af335c0c44cef83c65c4266bccef19ae092c0f18cbd1ac20374b885729824e5c7296ec5f125b95c9e19394e8ae4b27f4440567dacfa0c4ab91d69b03fd5a66b4c88dcae4319a4996571f868e0da2b8ec57525ad5c6e3fd82b4ae3320a489a57178d922132ab4c35101c255a2b6cc5d508c5335eb6c8cd6ae2b1a9c3af57138d2e203ab88c72b05215b861a792cd121e05ec11185e12dc1585624691a0912f225c047489191ca23a444889132c2921a64708868ae1f16b42cf850c9fa703e47e9570d86a24b34b3a56f58d125bd2b85c48d01c203eab84c7dd219312fc2f790c8ae0f0184a3b54eb8be253aab82c34b2c655c0e13a8172ae0318dc31e8744ad631f4409a96b0adff0ca4b0d52f58fb2500286bc32925e942ae86b828f21555bf626487f30f525a2ab57c3530bea5abcaad53178dca4c5ab7dc3c3203d5be612882b0834b02b40d256ab8652172cb55486993e221a2b7bc13f0fba42f2b7ac68b213d4e9e14393a6ade72364a6256f18f264a62b28c5d92ca15bbe76c8e9501e63ad2b64d6c920e55bb6345880eaa730ca497a88e12a715bae26785b4add317bc1a994dd027e5abab73c34f2db55b961a8950ca74f0d241468213274d069646f94c482470ccc0d2812304f15b8e12887fb05655b86390888cadb35b641228d26adbf0ef435756dd809609fab6dc7292cea4b24aad56d986c20622b6bd65913e15b562f69532a5e35a3c97856d386d224bcb35d2c729dd523e2ec966a8fc7171c21c88668fc31f843f192e1291d548e2ea9522ada34df43d056cf863a2192b66c80b213d5b2e3da9580ad9303cc80756c78e861cd20a8c7fb02a221c2b62c6e503fd5a9eabf8319120e5a9ab61c4992d8359b406f930aa6134c24b0d56bfa60a04cab5ec0b725755aee24c80faad731c1c85756b78636586aa77c5f129dd5ad61a2966cad671ee442656b1ac4a5abe9648178a9935894a648178ad5b065cb4356ab90ce4c7ca6256a98b3254ba0f5c85d03d60c4a10ec157259a243c10e8924aceb17d4b3a567facfe03f2b42c0c92d095a9e4988368a6174c2c474490b9152242ab52c3a708f95a8e1a7817aad3f172c194969f02cd5a4e90491ad0516489aa69c9a929a65a4aac5c1232b155a8606e834f2cbd5a7e98f92ecad3b55fcb4dc90911b95a263e2827c823f047c0918030aca70d6c12886c92d121f243fd9653220e1cdc39d82b3056a4e1c99e802f02955a664ad9544a6134c241b45697a59e0da29d6c33527595a56967817aad27171c3799664a89718a4a255691872a59ba186c30705f20c348e7568f860e) (q (ReplayFast.packedGroup 6 0xf6c9345435a86a407481b83d3206150d6a1a83e107b6491aa1ad24d07ae49f24a5c94b206e0f14926494b87820f3c80e456b8ad649341df927c8ad70e941e3986e89f3614c8f6408b81160ef4c338839106248c441b92290d8a15ac02b805900a601348a691d3201e567c1e788f7243e22dc9e984f92a16464a2b5c1db201e0f841e79227243e5274adf83f320e613e491690fb006a017404488b122da0664c3c408b9072022c0ed900e811720e4c338837245256cc8c9808b243e147441892310d8a20640e391fd2702252c9cd856b0d9e61c2045c83930ce1a2c1f6808b09f20ffc91380f7279a43ea27cc08320e65b2407c83f3244d022e41c9867106256cc8c983ed30ea50d4216805f0d8a13e4913949d2b7e0fcc839922d21f600d404d808b116222f405f81f930f3074c8e944f98d1620c441c86c530ce0fb4c3a9435090a61e41d08f3d1e7e13e4228987d0a0d13e6c3386c507da20c441c987507421a2ca1a987909f2175479e8f3f30f61174c3ec53d076561ee362868b08d253c49d084270fe64e1ac3cd87507421754c3bd71d076561d6918805700b209fc8a691d304d633f2c38c4d109c20e8402b914cab67619c41c95b3243e0fb49e955b39072071c8fe9867107256cc45888af22da4b9c8c6987120e60ffc913847308e243ec917987380ee478ac38c8392702145ca0c941d050a08440a990fb08f248bc62b81d3245a06648e955b380c656cc91383ff20e600d404755b380c611cc87d8077272641cc01a95b2b0cf20e490e8837245220c491881db201e22544a288b90076619c0e3943b23f94e063439380b0cf20e490e883724521a2c1de9866b0df491c1e09262b0db1e84310941ea6fb4df40cd467f8cfe4b82c35c07527454afe1a385ed257e600ac34c8d921ad5f762f397dd2a79619e1e083db201e521c90f58658b9a142ac31d20507824802c30c3532cd9617e2d5859d0a1561762fb9506b0b7168c30b58599a8a336405d8ca4ac5f179cb1758578baa142ac2ad1e7251a099c913576780425d9aa01c5cf2806185ac29d1e50782476ac28c5d302e54b5e2e6857125ad5916199819f2c895546b67881f06cd20be41796ce885f15843c985c710a212fc2f19551132e26644b892d309d2219443082e5085e24a2c27c31d0dde5494b9a584d8f6a607ac25c75b13862672c24c3312d71611e1ae8888b08b1a341d95843a9de610644c8606b07f1bf4a2a583d8e1a1ef443a583b86a65432bc3c3172f0d53e607394f8b073178c2ad8602ae23039cb8856e385a25b8ab29c2d12ca550f601c943c90df0cec4375673869659cab2dc1ef2cb5573619a95ccab3f010cacf453f80fa14fac1bc03923cd08ae036822aa3bf01dc8ef53c98d764f229b1c5bd26c5544e2f395130c0560a62999828b06b6014bf49833a02a0f548195831864e2192c17c33f062560263309808b05b19ac1d1582b89fe09f2beac0dd2fa94c7e98f89a8ad470374b51582980fa0ee2c13c01f002a032ac12d7e50c09608e34d8644ace31184b385801b002309ac03d805202a601c81958218b561674287581f866e21d2beed7dd13f958beb178604aa27544c4cb581d8bce54f2c0dc2ff05ea09eac0cc5e7068e4392c0bc0270032033ac0ac10b0255604e2ef8874b02310541bf83950c89603e1a3889ca91f0cd4a4757f1afe2309ac06c3dd247d602e4a3820708cd602602983a0b00b601492483c524c9601e1e19020b00b0f441ee9236b0070c74b8f58018abe30aab9fd73f10295ffe33083a0affb0c7418c8db2aff70d1c87157f9868e5b5abfbcd530aa63572b23c3252c8d5bae19b959b10e958c62f3963084a7094cb7555c58c5a5712b75c30b04aa5baabfac3352d5a09f413d8191023d080609a8200afe706440c981deafe3159461957ef873e006c32255b78c5256da087c14d021d5fb61a28368a18716f42df85bb1b3903a600b801501d113ee8618c3289e713ec27957eb91b258a2bf4d25d24ee0f448144ea59d4a3eb2bf3c667073559c633396709bef10f46fb57e591c605e2100c5e9040205e2b4ac3452d2935466a8855b0ac235328b8c85904a245c2bf1c5e30c055f8633587c49aa3356c2a98d50afbf0c6418e8b34ad0f0cd40ae930d2d0e0c4abeec95d0c095f6e660856119715b5e18e96d72d9d4c1eb13831d260d5f662f483452faf1814471817aafab0d3cac457d399b6156c66a568984fa1decb989688afa330cc1618c2298b70c6418e8c5aaee3178c29247a78f4e5dc2b8ac49b2e294b8e1a392e32a19098e2eb8262ab5302ec37895a88eb31d644fd4091ab020244aa457cf8cca1c62be6c5d721fa21c2136c79904d95f2e98a8866ad7f05742ef96beaf930c7496857c7a3c24cd423657c58cda1f1abe1d12f21f620ac89e57c1a25e44d441690faacf35e7cb3c57bf8c8a00740d457bd8d76212aa55c02704ae52aab64d6c921f55eee00b801501d55ee62fd888c90df1c3c3d8886eaf6f17ecab6429786960a5abd4c5f101c25ea2bdac5d70a1507ee33287cc82d71264958411782aa045c0fd816aad0b0ce4b42434d81de44ea0a0c34d028159d606e963292570d44b3a4261a7125e3a0fac31f03ea099c130892aaf670cc4afb57ab8dde5eaabd8c6ef25e55ebe106824caf5b0c7443351a38d2e468abd5c79510c55ea6399978ea7f7) (ReplayFast.packedGroup 6 0x4e042f582191c12382c3938fb884330ef440c88591a3a1ccc7468f9d282a1ac49ff82c9093258b210ac8591022206442b8e05042a3a347ce83d127d60b2471692bf1c5d085642c821b042a086496e95b31c5d3816ad98e04ab7f3e241e88e84ab673e941e88e98aa873d5c1e28e98a9773a447b683c51e9d517673a8f17078a3c52a1acf131df23cb44e28f3a9de33bc47428f5f078a3d1a778cef11cf20f3c7a04ef187820f6c73e4edf8a061f1271acef328223eea710ce931c6a3bdc78b8ee11e460a3c29182691c4138d6411828d1c6a3c1c76f8efd0c9609a43ba945d283138d641190d111fe263c71a85231ed650447724e35851a215c4d38e351c421fb43c88ef0a7c719bc6f853639e7e208c7e053518a66400a8e2c821105a3cea84cc85d10b21a4c3a6506f8d221d3274bc85d10b606441bf866f0c893a4e33c867b1e2d33be7b18f49078a3a225abc947095652c24e9c33110e1183e307852e939f19ac96b498592be2384b14494b8c9a0f0c9e247a189ba195c3d0493d8cf61aba490c2691285247e33d893c91eb17d41a891030e6623acb92479f8e5222723bbc4a701ba14f230fc3450bd2439230cc0e719dd150619386ef26c514f62f485bd2fad12ee06f84972fb10a1e19b85d12a85056e1619776817f0d5c445400d811620c441b8819077a1b2c00680bf02b60a1c0ea81cd2412480490a920d238a195c26e9863008e5194a3f88f511ee145c9cd92f90ad20e442fe842d09750a1e41b800d02b60a1c0e3920d07b6401a27cc94b2b66409a165d379200d0a1e0e3920082b7206441b8831011600341de815b24b2076c0e9894b203a476c91e803927a6223c145919a82b7206441b8831011600340ad83bd07b60f0414393d303b6409a143c2cb03a60a1a165c819106e20c4045800d017e056c1e083db24e64a34c359046850f206441b8831011600340ad83c109ba0a1c27c91a70513099c0d64287903220dc418808b001a056c26e83db050e099c0d681db1fed0a1e1de868b290e40020adc3bd249a4a640ed894b206e49a401d93d323620416145888f01d3074c8f640bf890a076ca1a400d906e003405f810501d24832082c105078e056cb6481cd2409056e9f183e126be401a082d20901d307349af96c8817f003441b80bf03b65b2205fc00d106220dc14380e9017e3e0c7ca8f0f07c2075474a40bf906e20c400680bf050e03a41de93d302b6022c362868b10320a248f68191128e224c26881ad04d204148b14289906e20c400680bf050e03a41de93d302b6022c362868b10320a241f091e70322251c44984d1035a09a48af810587660dfc0824289817e4f8c41b8831001a0a1c07483bd27a6056c1bf808b0d8a1a2c40c90010322251c44984d1035a09a47f483b3020b1fcc29e81050c8906b614582c7123e06b4973861e850f4a6494683e127c6411a074c08b106e00341de93d302b60a2c362881904ce196407483a109a20b1c0d6c921123e2734973986c82b746b48d883e127c63fda082c4270a0d03a6019888e817f00341bf83bd01161b1441c88310d1620dc17e885b10ba3e647df8f850c8a0f841e3819103265ccc74c8f751e223ca4a3f93d304ce2004786828b16ad00361bf86cb077a1b1434583ff001a0fcc07480bf060a0bf442d830f10ba3b74afd86452fde3ee40c8819308ae083c7888f29046e3ebc0fc821b164102fe074800d077a4f4c0458831103202fc7de8f0b26be3c9c08281db1d2904161458035111e074c78740bf877a003405f800d077a1a2cb0040e9801a0ffc074935f20dd03a61ff808b077a00349e9905f1d6a20c484c8eb710320a2c05f803300b2223c83540bf813a1b14418868b07420e7c22a84490a0e61da04ec53d29e100360ed88371062022c1ff9853001a150401a809d26a223f204ec00d106e0ffc2a0881910621b1404586cb038e02fc03080e9013a0a143fd941928ee06b434082110e9249c2074c035017e0184c2983bd0742251c02b95bf1d26099c32c946511ea23dc4e788b7011203cc0748211035e5074310898524d103a608283cf01d2445a082c0e9225d0276006883707fe150440c883101161b2c0e380bf04261154c2984d10c32044401a8061031e074cadf82670cb2519444788ef11ea0a1c144828b130e273c165879f0f42214418e86250eee0da449781050026056c04e89248c33134401a88371062614c04588192e3a3a4c13494bb0c3218843d089d311423a5aa5dc03500c2507c0d782112c0e0f3c8d394bb011203cc0a99116ac0f00d48d894bb011203cc0a9912ea97700d44589351a2da3a5ea3281d32b7d3a4e8b183cf22b1150684683cf20f9084e1de84b4817f48341e79204801b20dc418985310321b1404586cb038e0ffc1de90371f9a401c81381d32b7e099c32c803f225a066c142828705120a2c47788f311ea3fdc97388bf26a2261c4e7941d059612d401f8e971d2610b422b904303f2003404d821301820c6ca5d400d88ae410c0fc8449085a084474a8e99090a3f7c0068fe900ae0e84283854102a5003601f84e12c0e1e7c00690a32cfe02fa896d12d2831619e1429418b0a74a6482383cf24e55b26b64985324d20f2c93e5853879e0f8493156c9a06e40c41e39026ab7f40048f683cf23c915ae2b59263247a0f4c934516984ca099c8b455b3a47a))))) (q (q (q (ReplayFast.packedGroup 6 0x1abc3a788190cd24c741638f349c4326cc45b8eea9c17074473b81d31e66381433d885d0b620c442d3859f03220dfc3378e9723461a447968f371c1626b44d9918d116e47747988471294e3cbca5f8ea29c173a5c3488f370b4e06441bf859f10ba16c4188866f23463cb402c81d11cee074c7998e050cf6216c42b8e211e72382c0cf82092f8a3cd440c93fe9c4319ec32589d908e21ab47988f2f0ea256ec79a4e0ba782169c0c8837f0b3e21742d883110cde468c79682fd10ae0c2cabe8ee3006e4894798883309fe5a22702c3dd07a23cac79686971d2d252e0e880331cee3c4c0308ef903a63ccc17e830b27d2240497388b7135a252c70283bd07ca0f741e88f311e563cb49f193c13056251a702d6051e7255f4a398ee29297074c0198f331e263be49f492e7135a23f49a2867b03a239dc1238209040e3cd475182191e5638141de83e507a2251c7988f2d09fe252c79c8f3710363472702c6491e263be49f492e7135a1f4433d94350d5a252c163c7511e6d086601a86492b59085621e919c8067074c7d2821506160c141588033058e19a410c8ef71e3e0a3c3a88d1684330b1c33488230cee0864030938f12024b9c45b89ad1a3a27d412f8e051dd63d2a702c6692782081c75794a7077a0f8c1f28f7b286e3e2a163c8230cee08643a78247058e1ac435583e307ba0f4432487ed1eae26c670593c08fdb3c6478a8f172bde3c7a163c823135a26c44d992e7130e22dc9c78ef700be0a3c1638eeb04be4f0478a4033842a08641858305056200cc1238f291c0a208c33b8061271e4c6497383bd07ca0f741e889ad0c361aac32387ed1c17097c4fa47ed90ba216c0c887ed27825efc3498f4c806738143348e0b0c923c0c0198f1e9c17208c33b86ab135a4b9c705938f1c423c82705ce0b00c2439a705cef7051e345a702c8230cee1d3c3348e051e3e3bdc79086491c421abc4d6918d00d6382a710c3d11c17252c78b4e058e9e19a4411867700c2024c97389ad00663c1478193ff07a2252c77e466990ba215c334403380c2024c97389ad120222dc411867713ea097c70290e7011e529c9ff8647006606a410482071d5d381641189f504be01840498901116e3bac1de83e507a2186c3f6894b1e9a251c9f184ff1dde50447d8494b90ba2164b0447ed8fa2169c2d6854f1e82251c268850109fe388230dcf5f1e8e3e343498e968433074c0e88e891cea39cc33d88230432186c4a58e8d0d2639f44e285231c0a0f34742461ba7d24b9c4d688ff131e01a414688230cf6074498c86ab077a186c326864b0fda39e4747851f128e13fc742494b90ba215c3a787511d1619a6104974c84334fa497389ad0cf6074442e885b10b2064474b8e790c9a252c3558e7d0e9e0e0432286691d161d443a28e8c842b074c18583050562074442d8859042a08647448e751ce63a4433d90d10d2e4b9c74b8817101e26b473c8531103244e47424219870221742d8885b0622169c2cf88590322086478e8ef71e4a017c34b91a31d2e205c3368f150a623c8c7758f1b1d0222c210cc0611c1619cc34b8fa11e12434448092e7116e26b47758f4f04320ef41f289471f22140427f8e349dd70f74a384e0b80c20e0442e885b10b2064474b86450c8e19b47058eeb1df6205c2988ef09df73c247dd88292bf13bc633d806110b6169c42c85ad0a92203c40c95f90d5e3bec7838eff1d0226ba775ce0b10b621647d08f491f3e205c01d808f0a6222c47c48e81a68a2252705c85b10b2382c7d08f49102e0f6c2988f889c17216c42c83e507ba3d3c7a38e098a62205a10ac1d306160c1415881d110b6216410a8e971c1252eca2e8cef1de2205c74985171c1639c61e883dd1e81382e0e88e051cf938267f5885b10b239c47048e891cea3a4473c828b101e193440c81b09c1339c47058e089ce3216c42c8f011e123bf477d8e93102e203c28b8819075e4fe44a54e0b8516382c4d590d11ec5382e42d885911fe240446988b727d6023c28b803b102e3d3a704c85b10b23c7478b8f251e2a203c326803b10324bfa10ac1d11fd6074c18583050562216433982151e3a39d477b8f171e4a0f443488f211c1222bc45b918d13660ebc8ee909d0a2e3c6c7918833102138261e894a7011e3a8401d8037040e3c54770957d1e46427423889ad1e324634a5f91dd1e35085633981d11fd6074c10a86911f423a447848f6d07a2434448092e7116e26b410cd4a7011e427475980371f76081cabe8ef2842b07447f581d306160c14158869d042a0a2c78642158ce6074c0e885a70b5a51dc47f890111a622dc4a682150a2e151c7048f631dfa39f44d38ee527d60ef41ee82191e8138260e883af077a38141e88f0119de269c4a385011dd538161de81d11d1239cc1e189a71cf239c410cc501128d0856339947725ce26b447f89870c52074c0e8885d10ae216440888191eea0854108823904821c5c10c8e051d123a347458d1d8c921d4435542198ce6074410c8e8927fe3a2a10cc6290ce64c0410c82c6842b216440888190ce651dc97389ad1202253445b88ff130e234c31481d303a23c3410a874f048e34747028e8912960f341e486ab1cf256fc740864900b256ec7454e0583a20f441638cef04be4f0268ec1d10d623a24163808f0433097c01981a8842b21644088215077a) (ReplayFast.packedGroup 6 0x216434c880c8003073c000438d90b6216441d838c87d3216c42c9712871b1a5c298880c858f209c89c42818c9a0f74a13427790b62164406880f0a2e0a140224219919e530a000c00103a63e920bec7d91f81054e69d8d0f0586347a04fc5f502f901169f293808067217442d83812efd000616380011e7e00cc04f804502a600ec32692fe82a70f4403186791e2a08647a7815304ee1ac20a9c3d100c619e442c89ad25ce46340d79477075e0844142851727fa3d3423c81531d8508669c7927b0501011604f80011e7e00cc0c880451e2a3d040308219271e4b9c4d6828107c60f947a289411e8d0a0633d931904ef4ffc3a786691e9508667a0885b10b23d3c1c685430d2e4f4c3238817077a0a140d84045813e3cfc019864d07ba09dc1408045268a26bc357893d1d260eec792404580663cfc04f827705020f74326942709a2011445b89b30d5e24f43108f2309ca248477040459e7e027c13b83dd04320fa479180451dc10866326803b07ba4674216942709a200cc79f809f04ee0a0442e88570322015408384e500c2252c0d88285025e04ac0d1819f0e3a14147b2816d04323aa2282c85d0b620c442d3859f07025cbc8d185331f211396083805510ba16c418885a70b3e064478b8f250702468c0d1812e85030f74326830506161f4433b82b30d5e26bc4d6934525ce4e3c78b8f2300fa22540228f1b1dc214cc3a5427787ba193401d885d10b6215c33682770cee1abc4d789ad13664d1497388b7284e46749c784d1085a1f340d0819f0e3a3c7c10c808f1d42017440a8ebe84ef19b41ee864d10ba16c442d83110b4e167c0c88277070219148d186730d5e26cc45b84e484ef0f74326803b10b6215c78b8f6d127a26bc4d99345116e509c4a584d10c363d7a04fc0011e7e00cc42d885710b2064440c882310523efc33687c52f8a134413b970f0502027c1c683dd284e24ec4a292e71172139429a8811101a0a1433986972e0e3c5a272cf2507d30184775438d90ba16c418885a70b3e3d3c7a0838123450a063268f56813f0f4403180330002206479f88291f7e216c42b97c504ee19b43e284d1013e3b8478a8037040f50e4a13409f87a2018cb878823105a19e440c8135109e21649b18f571dea39ac29a838d1021000679f809f058e0a041038001105a20a47c740019e7e027c1638281040e14141e883e9000200d427286490c963ea4337943a89cb00d497f42078a0a1424272400180023a5c42b86490c963ac47d4820708c256da000cf3f0d3e027c16382810a0a0fa41e88063074a3a5c339803310b2439c0d8893d050a26b44d992e7231a22dc0d783af0002038428b869d109a204234ec69d1d6661cc76b43e99d2e3c6c1f480351d42081c9e0957d1e4627644d6918d285e3c943488f2108f211c475f8f1908b25cfa1f4c3e925fe0824325957d1e4514161e880630a0a3c6c770882d006e51cc1f4866f916e19a44d9874f0d6114161e880631d2e19cc42c8505103220b44118ee91f2200dc04788af25ce4634a0c83af050a5112282c3d100c63a5c33988590a0a1fb497f808f2602192445b821113661ac43a7872b0e9219ba3f6c3d1006e3ba477394471de61a442388eee8a0b0f4474b867300b2141401b89b11dd2081c22c9447102a3bcc75d869108f23bba282c3d100c6216497f808f2602192445b89b30d621cac108874f0a0a19be3348fa689cb0f4403183a51d2e19cc33780590d3e074442d88570746251c3e287cd083212b440c825f033e09dc22c845713620fa40479301116a08444c384e504990fa678f864925fd0a0679482c7013e3a5c3378f3f0066216c42b83e90d2214d414084ff0c3720cc3e242819d2e19cc17e830b0c360a049e08209040e1fb44d883d100c6023c98088b71366427439595d91f5126c601a80371d3d1fb67d894b31ddd186e1e88e970ce6041c280894707fa186c7bf8f8108f2192c4148ecb00ee08aa30dc3d10c3626b484e84711f61186e973941908e60a14238814f00ee3b521f4c09f058e0e9474b869f1e7e1a747e083d100c6216441193190e9e1d2411c89b0858f074474c409f83a23a647ba809f1e7e0fa4337837f10ba16c418885a70b3e06448d182c70c3608249e0825f26c63ca44fa8fc08c373c7c9558f8b00c20f9498c42c78b4e19bc0c8837f0b3e21742d8831123460bf418593e307d6251c27f82812782082478f8e052555027e79f83e900663dd403e82c71d2e1a4c2d3866f03220dfc2cf885d0b620c448d1807d0c9219cc04f88230c361aac78d89b307ca22dca5380011d42527478c80f727263afa04fc6491d2e19cc7928fb31f2201841f291c527fe247c4d9821b116e3b5c23694a71de63acc103809f2579186e41189b5271d0fa674b83870e9e19a41f48f171eca018432487511ed21a447b690e7077a0f944a3861b0a0213fc77289d71ed50fa674b866f06fe21742d883110b4e167c0c891a30d260fa47d9875125550fa674b8693070e0fa47d38f210c92018487383bd07ca251c30d93e309fe3bbc4eb8fb087d319bc1c387510eaa1fb47bd938f293a0fa44808eaf128e22dc01a894b1f164f8c27f8e059dda275c7d4494b87ca50ea163c53307d64e52019c1d1060a0c2c15881d3006639dc7898f331df2018433d894b1e7638147058f2b1c42193442d8859287e)) (q (ReplayFast.packedGroup 6 0xef4373443390d2044c2198aa291bf0f74b7d443386fe181c4cc88d925a610cc76a486982260dfc923838106fe48f4057837f07960f2480e81db24a51e463c59011078e404a3c5c3d30782407a3bbc3db1cf1044e0898aa288174c7cb144113890a102c08980af077a12ca392c8df2dfd1b9e012801d0131044e54d85d502263a442a889990c0d13661a78776881702bc1de8163081612e4121818a881729dc24280af1546157c3038997259a440c53444098b96547c76440af815e2a8c06dc86901b60eb630a860b0c223e0c7c2930481b72a3c55880db081221a40b1801d0056033420584d91d120eb226cc61324f9102e00e816300562a3c55880cd0812102c7508e8911ca423426c8a3b1f2a3a4c5e798611609136605b8a08881700740b1802b151e2ac406680db10d20eb65da8a41075a02dc2589084875b2904bba8bd8842b0e041bf84b10d9a104206dca8f01b615f474b411386fe0e149b68e9f1449036e55180af90d2172c1b6840b152a10244348a8f06ea0dfc4cb8999133a4d4c46c92d31d42270c86b94c525da3b2408880ad042a1e2432b86e512762514baf8467140212b45ec8a412c9a1b9c05785e5165a136406d87912c8a2d7a06dc65712864b84089872501b60eb424044d997b228041ba878b25c21c94bce440b8812102c4cc843391b24b4ca62843d1d91102e43485cb06d9102620488691d0a2a3c19485cb005e009400e837f00561364219840b13320db45dc8a47083e586c46fc0b729b110ce26c843310d23a1419485cb17aa2ed42f2860513322364b0d8a4089b310cc4348e85151e172c1c284d914a24bb44f788df12ba435c088975506da2f52528c43309b21e2454d8a258baa43c226cca8f086610242c08a9a886728944348e85151e172cbc98433095a3aa42f286051332236496990d7298a4bb47648111015a1e243728a7d15562824b26964514dd10ce43485cb02aa214452885e50c0a265c4cc88d925a6435ca6292ed1d9213644948433152929464348e851d5128964348ea288171604758440990d23a142e58aa30812531446c8ed6881321a47428aa3081202b4205837f0b961794302899925a63b0c764440b816e29444348e851546172c1b680bb016e02b42e5899911b24b4c86b92ed1d92264408887890dca286cb228a24881321a47428aa30652172c1c1837f1ea63d5c20493050bc218144cc88d925a63a44a628ec9015a1b942358bc529d22904b0d8bb488130dfc4348e8515462a3c0b18bdd0aa2102c2048607203a494c4cc88d925a653149768ec91d8e20a4a4f921c9d8f00941bf802b14a22f1407984ad22122ffc8f5875124ad2f764348e8515462a3c2e5885f0c5e19041bf924d1d8e2f142ea84ad0f8a2f745ff925909c24adc9a190d6978b29440b1801d06fe00ac0668bc5016e41e2763c37f10d23a1455185cb1d8e3ac476bc99906d93b1e1bf924d0ac22a6a742cea30c263a12751c37f248d3a3e08890d6977b256c21f4ab189563b82434ca8f177a21a47478ab10b062a8a558cab1153621a4747857d15452ac642f862f0c8213443e28ab106fe1e4c92c4e8f89123b5c2428ec6977b2a3c4348ea3090a3b947478bbd0b963b8c4cc8ec7a5a63b241bf88d91d8e5312771c5511dc53a3e43484850afa3b845da4bbd97aa2ef42ea8e8e9dcb3a8c5478ea11daf266476b88690aa2172c5518ee38bca180a76bc4851dc22a52434c869090a0e041bf84111dae1b24320885f0c5e3a5c3e284851dc20dfc7728ee314a228ec3c98ea324b13b8e74b8ee5003a058c01584851dc20334320885f0c5e1f141bf8ee3178a1e4c92c8e8925313b8e1bf8ee29dcb00740b1802b090a3b84066837f14822ed4771c0b71d4641e2434c86915453b5e434848515463b5c770c5cf1d1d3b5e555848b15293aa666b8a4690d312141bf85e510d2266446c92d31d523b56a628ec91d8f02b4761c6e508ce2a5275fcab10ab62a7a754c32911b24b4c3f194c490d312147548a9b10d23aee2448a949d67122424a8bc09d632364969966121ad3aa62e58603090a0dfc1c084110ac22ac424a86c915553a8e21b84352d553a8646c92d321ae139c9764e9786fe0e142e68e970a1a3a7e3c481112d3d3a5e1bf838530c93a4e42c85f926093a461bf838511b24b4c86b92ed02221e242894e8f87060dfcad084650dca3a3605696aa9d13137426f969e9d0b0dfc7a98f570c1a4c12434c38306fe0e142ea850b2db211943c486e5015a21a273cc38106fe0f841e792348fdf0f8c326803b233a1fbc73c4e818c5218cc38c47a18cb2011c9be87a09cfb03cc0444e7980ba03dc1f1808c9ceb017c73a4e778c9e1ab273ac039011d39ceb3891cb02e5194e19386ef0b7a219a10ac653042939c628695190a1d39ae414888e9caf17e425c4e35808e51e2710c5d113a5382e28e8f0c9c133cfc4168fa49c0b0fbc8f94d0188e611c476a49d78afa185a4d8c4a11cad252e7dc84711ee924861199098909f11d476348158c423ee2163d3f726660b1a10ac04104291fb63938fa684d309a4680474b90b6216434c82a3101d1bd67d2881b1f7d1a7652b86ed147519be7388e7d078639e2336c37304f919a636987510de9188642e88590d261da43a2461b90b6216434b8e088a87017c775450590ba216c1c098228003070400044e590b6) (q (ReplayFast.packedGroup 6 0xbc00e864100d613442738ef5025e09ec0be82d9101a3f040ce8793182e1f645f7419d90b2190431b880d1f820e047ba802f004a2fac291814b1e1905f603584d1005e00741bf8f5709ce3bd40978a250a2e0bf4000830b00d61344017801d06fe3d5c2738ef5025e09ec43484e30fda154432b83811eea215c0be83bd0aee06cc5f98c0d0f1e0a847e08683033a25249c095c31e52072474c419d86fe3d5c0008f11008e063442b863d0c5e0dd49a2916d13a252540ce86e9085a07cc38e8fae8543216460885e710ae303431b8641101e0b345c9831d2ff506ce2bb82fd00020c2c268802f003a0dfc7ab84e71dea04bc13d84e30aa2215c42c86370c821e4c5fc8c1703661f4440782cd17320d1cb1841b390ae216460b82fd00020c2c13d8fc10fb60b3c5bd417d90ae29045d58793174d01ae3f6837f1eae195c035886902fa0ef4520417d86fe3d5c0008f11008e06ca035ca2f06fe3d5c0008f11008e195c17e830b070a144c035825f04f6049c0be83bd03674fd471a417d90ae2f641c08f7506fe3d5c1e1954303ba3e92035c06b02fa15cc5208b5a82fb21645b68b690c6e1904406817d16c501ae0008f11031a0dfc7ab865707023dd442c863d0c6e0dd401780250c82099c79f8a47077a15cc71a880d12764be47e092e7231a1a0c3ba806b131a3c340a782a1050a3ca403681b304221cbc3a68fb8948f215c5208bab0f2a2e9a517ca2f0b022a3c520c3811eea0dfc012801d0132550a512c00105fa0c2c5124a2f80020bf4185886916be289616c827a90d30004788802f003a097c135812f1de91fb61bf8f57070a142c5128f98881b0e0c1c28fbd1f7e16d210ac497149904c61ad96e281b71284302404997ba08540988a410fda2cb4526848501b61744024863d0c5e103417d93470dca1c6411c824518ae28bcaf9954114b910363f6886901b504c63f680490262103406d87ed026212ac0128a4710d24cc4b77486990ae21a2523c857003a4e5c43441318fda036c2e88049148218dc317802f003a2e9425a86d1148e0a1cb0f8ba116b62c9c5618bb10f223a4c56881312eca046c05a8e9c95870a1c5ad831f25862e0411f8b470c322c023f6c0db0ba229041c0838306fe2a6c3f68465015a2aac5618413176228d458083532d851fb631e863701b62a6c3a28a41152a2b2c5d28bb1173a28d4580872709161fb2565c38106fe104c561c1db00912a6e2e8869d8bf2185a06dc69d15361e445208a5701b6283a54dc01d0d3a1e440158a4100922a6c56185f90c2e173c066863d0c5e1c542e6802f06fe2b2c5738bc917c2126405b907520fe137c095905895972b2c06d8ad6959712649d44ac38f2217e442c863d0c6e00944348303266222343a38ac317562b44580823f065217cc06f92d117012b0e00e802b081a12ac06696ee95371a743c88a41180a036c56f479182ba174c749469d8c7a18dc3a28a410d3a2a6c5618bb10e4e1e42561ca4100921a741c0837f03b6104a54dca9b14821a74012802b178203ac5898a4d01be12348924a9b94821a74089862f0c7a1c5c1bf85cf0706083423247ed81be447a34ec63d0c5e1a743f687148d3b184c30684850c7a18dc3a28025003a1a74434815d26623eb43f69397160a29345e08b1315be02dca1147ed965a12ac5d28bb125ca2c0234ec63d0c6e1d141c0802500563dd47dc847901d63b72024c63d0c6e18bc1c0837f17ba10442558ae30c26012454d8a0f149a05744348e9310ae1d1452e87150d3a1fb254dc37f07022f7420b81d717ba2b8c31e862f06fe0e0420884ab082e18340248ac310d2215c38a86370c263a4c3a28001061e0bf418580250c8200ac0758bb9178a2cc41079433153609e43e6884d179d2b0e242808302ba3d9c5618adf27ce17cc06f97c12c660d4c565404986fe0e045ee84110c262b8c255863d0c5e058c024885710d20bec9a3871917ff09140c0404986fe0e045ee84110956105c0158163009202bc5e48a57016e3ad475b886897bb29045474bd9975602bc568479187024a2c3c8927095d74c54b134ae387020dfc258841095972b8c5618aeb2aa65c145654bd58f9a21325e2c485180a2f245e2869c96632f545e086f316612f5637686ef16552f3e242863d0c5e1c5431b802500561d140758bb9160a29345898bff01be3b04767882d1d992c16015802501d60e0c1c2869d178a2c145e780df2ba12f163768c171636107c393835301be53aa5dcc3811da23d9423c8fa6965b12ac51a4ab18bee151a54dc37f070a431254ac025005603aa520c01d077a009404c8a4094fb60141e783e507b648e2528c3c1079a405a523c7b306fe0e14bda4a4186fe0e0427c4a2589ba2a6a500c3d9204521a61c1838510d1250e2f4834b30491e465d88b0108e611c4a7941138b9e5682057c0af022615ae3c8838107060e142b583ad0c1618441df8f711eea16d22b5c7910702250c2b58f9507823dc24a1c79107023e641e08f748ad70e041c1837f070a15ac434c6130c1a16d23c8c38106fe3a14242856b0eef0dfc30586111eae3d4c9824433a5d25192089c37f0702044c2198791015e21a41e9877707be076c91c48698eee0e041bf923507b2076c92f4791815e1ddc1bf83c707820f340ed92408eef1ddc1c0837f0f2110ce057838110d210cc1eb83bf204e) (ReplayFast.packedGroup 6 0x57440c817d003a085411d863d10b24c142fd8ebf0c0e265c9668ac3163519060be801d015e2a8c01780250056085407585e5047601ac3208b1315e619be395913a8c8318144cb92cd15c659b231ec43d02fa18f2089c355022518f65558abf14d25b9c53b462f859a02aa2b5c5e72a6510f611d801c870b02bc0c142fb8bce036a0bec249003b02bc551801d14de298cac98a0882270b34a26401d822600740578a89154500761c2801d015e2a8c0be8acb0bc2121417d4385815e12dc00e42fb94de2aac2a08ab885431b2442540d386ae222200ec01d04962aaa00ec01d0e9e034c05680af154600bc50482a10aa20e1475e8abe854302bc55184a70d6a038411f8a76822708fc56140d387060dfc2328a4308cd00760578aa302262ee415081db06fe034c17d924307024984089902d078a007217dc2a10c7a57a2150c63d0c5e0a8412587188543034c089838106fe4984921927f078600765ce8b27003a00ac06790811469034e089802f0dca034c3b882a10dce2d8a069c6e504962cc40e980d323cd0a865938b9d0de22e92089c38106fe0a84089841505f607448f342fb8c7a18bc17d87190542034c17d82a116a5044e17d82a116a60a8417d856b06fe0e0420981d523ce18f4317871901a700741bf802b2a924a24069843d022642122b5c63d0c5e0bec38c82a1015e2a8c0178025003a00ac20780cf16a655842cc90d9047e03b484290310ad603cc892456b9476297450d8a4d1442179c378950085f70a840178381004a00ac12180ed05f51036015802501da00bc1c082fba4c64a2c23c9124854302bc75d8aa2833b0d4439980e129d505f654a817d07023dd20becedd005e11e47dc411383f22caa057c0490c22012430580ae819b0f241f19010815f0a840668857004a4c1499880ae819b012430a802f00920094015860b01d6067498280cd1a023dfc23c8eca819b00bc1c08f69109e3d6a057c02f070239bc7628f591ef901ae0358a2101be2bca035c0e701c22852017cb47154602bc0bf802f02262d1c55180af0ba6057417d9305019a217c024862f070219041bf806b1eae3dd47c283bf081a2e02017c113168e2a8c05785d302ba0bec982802f096205f45c0411382260bec066885f168e2a8c05785d30f22012431786410ad62ec4035840d8afa160c3e24113868e033417d8b47154602bc2e980490e4218542b583ad0eee01ac3c4811313ca4b1c56b955b0aee2c02089c31d0092218cb6786e5086a170c0898b9d0afa2ed217dcb471546182c024417d805e0e04012801d06fe1d9404c866e819b0bec55c406b80d61032057c02f02fa0bec59b80cd015d0a8630a8048819b283c17d8181168e2a8c024802f0c7a18bc00e837f0056184430580cd04921c74752930505420dfc5ec8eaf086a3a9a507c2fb03022d1c5518049005e00740158b370c22182c0668a0f04922b9c31e862f06fe1c745638ea50de602e4757930485f72d1c55180490c1618440178857260a0bec3b1934695af556c43f85ed161902be56b80af17912f66024861500923aac75686110c164c125e2c2612cd92ee6244848f17392e6676f8278968f2a240174b378ed200ba0becb4702f918debe5955a805f2e645e29701005e007401586370f222ee40658b36977317445dc82fb268d2f3e1a297348c6f18dc0c44b99ae0218dc5cc879103112e665e2863d0c5e1c640178bcf17322a8a5e7c637030d290e31e862f14861c6259bc8590bf2184431e862f0e2e0e0c1bf930508d63eb4598cb31180a2cdc3788bc8973318545cc4b538c7a18bc38c8ab916624a2231bc63d0c6e08fc3a34b1b96362d4c52b4bc58c7a18dc11c8746978317a43004bb98ba23a4a5d5d84b0c0d19be3378cee8a8f0c94ad4402f80922a8c017914b14c500be31e86370e8a2eac0248381005e0094015885901d612dc56583850bf6220c0a5912f24d24a6c8d885230a8d2d4e5f796a116a52eae1c0837f17ba104c0ed8410974f4c2c0bd4ba18de2535a5ccc63d0c5e0e0c1bf976508ca119c521c5db0e2d151e52180df16190e160248aa315060e041c28ebf0bf615140248aa315060e040178025070a3afc2a3880b029105161a2814497270c748714a9f857e0c5cbd29656950728242fe8a6901be0624544802b004a03ac534802f06ae55e40a58b93153e2a0c09f90be842b125410a461f8b7a187a5c9c63d0c6e1fec3e482d3056e08bc3a34b7b86962db609f90c896c70e041bf8b632b0a0f0c5b4c3d120252d8e1c0837f246a237c92f4521883e14848ea4a8995122d7e1b0961c96b70af4b95461f863a187a1b3d0e106cd2d1eb0f94f4965b12243024b05914e26743004ae3869e29da544c24b15112b2e0ae85dd26092b0e1258ac32c3e2b2a56fc34f2ce92b2e53b8acb15552b4696696a2959729bc30c8a689587092caa4863d0c5e2a3e1228718948f1c1caa4476f8ede12e2520d7792a2213b2517c1e30523039c14847098e125582512d2c51e85195e1a3865690d31c24aa447ed867a05ca271c32b09c51cbe128835b2e351a0ead781de8caf0c5cbc19788852f093c16087dd052d139e2eb850c887b491c21e908489c70944166827c86eb0d5415842a1817629ba0d9c3512a2501ae035930505f621c40cec15d02fb298c0578ab880d70dfc7ab800105fa215c42c830b0c6e)))) (q (q (ReplayFast.packedGroup 6 0x217442d8661270e4e420a3c00d057a051c7d2808b0c8205f4006885b10ae0b3c48c8fbf1a7a4c4c69d417d801a051c7d2838d1f321a5ca45885d10b601d49c38e990cc20f6c7ab41478d2e051ca438e98828f4f4c786800d071a3e640008f110072017c1f2808f115e4b9c0a388190e960fa479482852f19051e006838d1f324f4c78680011e2200e41f2805f011e22dc4d9864f127a4de4794400d80023c440068fa5028e05f40d58e9903764de4b078f748377003400081ab03bd06dea428ef4801b051c0be8f3f00023c440d58e9905fa0c2c0db8f99001a3f040dd8fbf04f6212413387751c4e2d9c4fa87a1079e3ca47ab8f750cc214120ddc01d001a3f040d58e99036e3e640008f110072217442d865f03761914019868f1eea56d479441bb801a3f040d58e991e7e06dc7cc814702fa000478881931e520a344fa8b7104ca0f6c77a94851ead003600e81471e7e0004788885d10b60bf4185868b0c821b14418800d0c8a3efc13d826716b106de0a381b71f8220dc32041b7803a3cfc0008f1103563a6401c885d061616b40db883d1f7e519447792e7271e3ca40c993c8836f007479f8777028e05f40d5800110ba216c17e830b0e2609ec7138e2316ce0a341478f291e1a1a3cc1486451eea1984aa1417d9e7e20640be86411f82207c4128fbf0e263e620bec8191e7e000442d82fd10ae21641858fa51c1220a49b18f991f7e203cb9d86290c79051e0db81bb1eea4eec0a38fa502fa38249b185311f3105f60d58e99028e3e940db819303763dd428280011e223cfc01c82851cd63efc3358f5707ba4eec28b869b060a215c42c830b037e3c3415a8e750a62200445a8f991c9e39344c3939b059205f42b641bfa7a660a44258d3a828f06dc0c981bb1eea141434d81471e7e000478881ab1d3200e4182830b0cbe19847df8f5728ca23dc97c88951f3206fcc1482b4837706dc0dd81c71f4906ee1d281b71e7e000478881ab1d3200e442d85a7060a216418585ad07a2193c0dd8f0d056a39d4b0788b1103245b4997853d033506ee0008f1103563a640db82af26c6583a0dbc2851e7e000478881ab1d3200e4182885906163ca415982b127a63dd4a0c88fd120245b445b9465287a3efc7cc853d0a6a066c9ce864f1f49051e79f80011e2206ac74c8039060a216418581bb050a0a040db8f290562051c03e8f75283223f4480916d116e5194a1e8fbf1f324e7429e976d1f4906de0db81ba85030c1418582b300f60ad20ddcf3f03563a6442e885b0b4e16b4140807f00f63dd478683111f82153c14785231c5606ecaa183d1270e19847d2431180fe3dd474c80011e22217442d88590d324e1c40786c51032583c7d24281803a016c0118f3f10ba16c418885a70b3e3ca43b28fc105023dd403e861b07d2468c7868f990d8a2134335828b1f4a42a47ab42818eca3f047948f3f10ba2164343828112025074a0f82111e1a01dc76e821b20de3ee2140cf290d0e1d947e08f3f00023c440d58e990072216c42c88b725f250f47cc82811f7e519447792e7283a507c78680770a6a3b7440b821b0d223ee2140c85710b220ccb9d940f0c8213447ab82811f491d9600081ab10ba21643c8807700fa3b747ba847908e63ee47c281df0eca572a3c8cf3f00023c440d58e9900723ca402d809311fa45b4a328fbf1202253445b88ff11a60a347868e750112213c7ba80791dba1e4428b80df000d213e74c942f2a86503c7cc47919e1a3ca402d80011e2200e40c6830f060a01e476e80f71f0a18847dc823704362cfc6db8e070272036444d47138002216c17e885706161c4a3bbc0011e22216c42b825f04ce3efc41e89188e27197c5cc89188dcf207c1468e228c83216c42c96ec8c7b4ef428182788a7b0004788885704be099c1328fbf1dea20cca65443d8d22216c42c931d102e145c1d783cd001a3e920d5c1ab03b63e9421e853d1f320f64a2d8f568a7b10f40ed8fa5038a3ca40d58f3f00023c44182830b289e3bd48a088ef25ce43447869185003201347ab83c31eea23ec29982b3029d10f60ed8fa5038a3ca40d58f3f00023c4417e830b0042005403a80711eea3c341e183cd13563d5c7cc88fd281e45b413d91411dea140409741ab887a06ac0ed8fa483573cfc0008f110c9e19ec0d58f99105a1abc4d789ad22da4b9c8a090d11dea25f478641ab8cf60004788864f1e7e216c17e885710b20c2c0d58ef504f24504477916d25ce26bc868909d127a3c347df881926c614d49de8629101906ae0d58f3f060a0c2c025944f230a01bc78682b11dba0a2c63a80df1b8d10f60e28f28881b3d5c7d780011e220c3c2d882fd0b3e3adc107846b03f237da1b6c49706d90eb626185710a150e1685192cf12550e0e441880c87030c1c17c827886ff00649ec4049a9de4b24881402f92e6256200ec02f070200745518049070a05742e983ad0c16252c9824215925e3d0a0bec5bd2ff100762fe801d031101ae1a385e700d502be253860680d716f45c9402b8bf2221a012c35b111900760be840d149a00740578aa3005e00941c1837f0056285410a80eb04762884035872b069e447c25b83850bba0324235853d0e26295a206c0af15461b9c00e840d0c7a2a0cb0f8c0d0b7a1902206c0af154605f4759843d096e1032373c3850c8202bc55185bd0b6e) (ReplayFast.packedGroup 6 0x740de43b1803a1ce21c7c01d2c190e3600e84d686230074ad3430b803a5672182c01d07610bf600e86fa85930074acd42c7803a4dca157c01d2a290a8e00e93c8853f00749b24281803a43f213bc01d10e504ce00e8132845700743224031803a00c20fdc3790cfd072e9c88633085507262fd87f9110d06ee0dd912b08e6499a0ddc47108ea44320dbc2d1015506c6343849909fa39da0d5c50121d905f6026839c829f4bb498a9624828f0a2c89641079b961bbc6e740a998aa037c6d4407780ee384c3938e1680ef1ccc3958e64801b00340d58fa4801b051c7ba8379001a0004788818d0b4e21642d6864f02fa3e641e681b11f7201dc7e085450a3620847258e4705aa1c9c39687e11c5501de0d88fb9028e3dd40be8f99079a003442c80770e963ca413b86290152204414282a51c160112054c1471eea06c47dc817d1f320f340008f110cf2003428b938103ae02a401c8e9880ef0f3433c80011e22193c40c88350d5e3efc4d789ad22da4634acf91dd08f23bd47868edd020e0a9403b822b029e3ca428b81c92b863a620d8c1471eea05f47cc83cd0cf2003442d85a710b216b40d88f290d2a06dc99782a3039220d440b8e991f7e145cae193f913b106de00e885b10ba051c7ba817d1f3206c4794933d0d2a064c1e6869f001a0af42d388570b5a3f042a2851b1042392472388450f721e243d3866b1c4a39147ab84db09be546c12782d51c5506c61e680011e22193c03681b11f8256f49fc9412836301b40008f11079a19e4327869104ee206449e81b1135a0a148c6843c82fb06dc006817d10761d2c79481471eea19e40008f1100720f4413b86290d223ee42388f850152162cae140a980023c4442e8857129225348b689b3015239dc0f9874f0ea21c5c7d7417d828e3dd40068fc103763a641e8817d1e1a2714140417d828e3dd40dd8e9907a2000478880391f8219e4327869f06f2063442b885902fa3ca414f93c51cee206437a81fb0e9e0a140e59419008a3ebc47e89030fb21f548b686271ca21ba4054429f87a2018c0008f11007219e44d689b325ce463445b91e12b86023428b80e123be3b720fdc1471eea0f440008f11007219e4327885903f60abc3ee829f2b8646548c342af808a1f64717429f83e61a7c37a881907a2000478880390cf2193c1bc818d10ae1f743eb95c3129225348b689d11366066c3748e7704be3ebc3a7937083f7215c42c8e510fb638b20e5c0011e22217442d88570cca5d4c3e281f309a213fc42a8f5682fb070c0064147803a051c7e0800d10ba216c182830b02fa3e6415781fb1f4a1a349ee86611e1a072c3228f2905760a5453f41fb801a0b1c14f8f8507c607ea14fc00d02fa3e6415780011e22193c1648ef5053e45b44d788f31372051c7e086211f720c4422c82fd1d6d0c4633b80011e22193c34f885d10ae571c37a86ab1a3a1d3c8a28fae85fb0004788864f085a115c7d781f90cd10b260008f110c9e0abc0be8f990b62167c6f885010cce34c47d7842d05923adc23481f9033223cc4dc866910290b26157817d1f32140469882c708b23e141f18e9900ea5122163c0011e22193c157817d1f32051c7e0800d0b62167c16382c91e1a0bf414f8ef51be214043338d3108d25034a24816d1d3204b401c94bc85fb23bc8b692e7135e4fa4b028f291f7e064c3358504853f0004788804310b6215c0cd959f04be3efc420829e859305f47cc82af028e3f0400680011e2260a4299862928be37c47df8ef52c0a26ecacf42c7890a051c7e0867702fa3e640008f1103763a641638f0d00be185401c885710b2023c69e8d3f1a6e22c445b85e722da26cc05485411ced0b1e0be89411f310abe0be8f99028e3f040068f57055e06ec74c82c703b23e9416489411e190b262a1867700023c4432d804710ae22c445b934522da26cc71a819b2c0a1abc268825f1f7e206438f42c79f0a06ec74c82af058e3adc0dd8e99055e00047888f570cb6011c0a38fc1001a070c0ec8f291f4a1a14164842d0fde50b476e875512423ee2164c1471f8200340e18f290d0a07647d282af1eae05f47cc885d10ae0b2421a8faf041a56dc38e98290cca3c3437a90c685930004788865b008e215c99d8e43285a07cc3a786ef0e363eba163cf851eae16c42cf80ad01f210dc2328c7e855f3d5c00681ab1f4a0f740fdc1d71d3106ae0ec800c82fb051c7e085a7060a0c2c2d6855102fa3d5c0d58f0d0a92147c9dd8f2905760a5471583d907b63e94a3f8e98835705f40a38fc10356525c7d241ab80023c447ab865b008e003442d88570cee20841ec82c7071e44e47df8ef5135e09d408393450efe38d402784d103f610320bec17d0d1a3e940d583e5036d06fe02691848357051c0be869b0d1a06ac03e8f29037e06de0dd8e9883573f047d288211e5215442d38305061616b478685490576147c14a8e33279e06dc422417d8aa2051c7e080011e22169c2d6817d1f4a193c0d595bd135a4b9c1578f0d0a924fa49dd8f28855f051c0be81ab001a01f40dd8e99037e0a060e18f28837f00047888fc11f4a193cade89b3116e26b4973867700c211b4a3b8ef5050a4dda0ddc1d7001906ae0a38fc102fa3e944108677001a0f941ef8e991f0a01d4a408401279a3ee47d78edd1a3a07244d68f2925ce086c03381ae82fb)) (q (ReplayFast.packedGroup 6 0x2324b854b298b9202dc18a833b2c362c9446e86f129992a3ea338b6514d22e445668a57171a298c2e88a8f268e0cec59280b5212a1bc45c184ab16ce2dfa547c61528ce2d945348b91159a298c52b8b292c3e2a3a5c9cb41069e2be2594cb8d0c7e18e431880230e322c942558457016a2dfc9c886a720f6421c1e09076951f18fc3188719170608e405b8b4115f25e7c5c94a6994ae0dcc5348b650c7218c400d8023151e12ac36880992fe529a60ca88570662065c531836f062616cc2d48e2114ae174430b8a8f047e1194bcf93ed1cd9295e1259467159a298c5948a57170653fc592962911ba2314534970b04822d02594d4ff28ce17440cb8191066e26849a396b90dca29a4594827906e62c945668b8317331724b4c96289653006c016812a94d32ca45344a5796ca174431886430e0e12bc52b84672bc221b25c9c0dd20a92d561a3834316a92e0631f801b004600b43218029013215dc2be84cf29a12dc625196bd2d6d2d9e3539092951f18fc3188a8f2acd2d9614380ea96c759b4afe8b108f3f129c3cf4b5d968228ac5c68af92db62e6a5acc5bd0fdd1d663ac955a96a7064c196836f1e523c9c9864aad832e06441998278946b0ccc1688a3494ff2ab41618a7e9693064c0cb880105652b4e3c48ad2968f557c30b47e18b960c6c1b487e12dad23d65088a5911ea2872594c0b5016e2ca251bcb491606037451b4b3faf42593a488c1e30e5624444c94b37832e0644a2b494b859e252a3f0c78912621f8413f4b33832e064413d8e9f04f12a260c982d115120ada598caad0fb629fa595c5f92c792c9e2fc957296370c74b318864905f170c3c98557105d28962de8991863a0b14512899093b327645354b138b7a5b3a586c6310c860b3c16a87c691c704fc4714b0194b228740248a1095ef176cbc24af38ac21902573c34506822bda571c5f70ae2185a56bc5bd0c052b4e08892d695970c5c18c8b2282cb02d40b24ac7866a61423f6c5df0fd928ee51d8a7e958b2c543ca8af4957f2afc5ae4ac3826a0dd255fc79517852ae61ea942c95572d945fe879518012a565278a530f2a288a544c023005a052a526cb032ab22c42341ca4d163903ae50280eb057a2a54341831d14ca3d0c532834515111a0e3418ab4952b03ac1b98a8495070afc1b54a7995f22a0c5cd40eb81d62a5453c8683140a2ad4542832315474bec5324a9795120da254ac01b005a05fc09440eb94f22994011802901d6064454a80df14092a5687d90a704ca4352545c0df2d752a2649792cd2cd90dd60c9819706e92a0e9728b8c94ef5d540b6911094bb0d141a38b1c8f6717342bf86168d071ecc2c1801b0046026452e86390af20ee42bf8631074200b4097861514f22a2c53b811b14be160c00d80230132174431c819303220cf4ac08173135a21043414a7794ee2a0c8aa83d7229d2a0e1e283cb22a129de7f18fe1077e3f9252ec7b30afe2a5a3d9c7b31442560c19e85d1003600b40978173135a2994056833f140a5b0c55349ad803600a4a7f96b9019d1ece53c801b005a04a453287b314be2a5c531811b10ae008c0148a052ef2235c96680eb14ba037c19d89ad209529760ca819701be59b475c982e8f6717443d9850f14ba616a534cac501722b4a52eca6914b929be255861694bb1744318801b0f66143c52e85110b460e7c258861694d3098c3d984570a21298e00d80290196587cbb74a5d8c7e18c4afb826306761c6252bc5d12c7a12bc383952e949b59b452c4a438bf65e2a520cf3f261928ee53c82bf150928d600d802d032e064413d82790f7604aa510c15d10ae0cf4986480d8c72064c321819705620adc1ad880c943724bc2c79450942b16f4c1c4a0f96662c8c3ca8b3494132ab453c8795156927d6b4a836a93b32a9c3778ab493770bd415849ad94be02d453546e38df226b444685990b4a4d1c17c86e2935b0bd418093470b3a1b8a1dac43d0769261e40387d692fb122ca81494d8d1a51aa247c48f092a32024a5c1b50155250605c80b71b0524f624a8497186124862fe8495297235123c5ca7d306a1e2c48cca51202123ee09f82c10fba0d2c97748e38aae5c2245ac8510b86232a44ac3452d2e5a8a441c5eb09260e9c24041ef83de60fa439c6f30fdd217685192cf2205213ec30883d91c60db241bc6e9111520ce2f18640904b201c401822a902b17a4b5147ef863a54941b440bf8bf202fa3f0c11130d11f5e2fd88868fab177caa495810dea5f3a3dbc33710e11e9e96691028f4317e42e8888b0dd222323cbd4f922051e462e2811b148100e601c80612bc651da3bbc68b0f0608aa3b2c5f90e911d2e66b8a448e7321c42cc85a111164c3421a471380760f5c03095aa8df718cc16882510c6a18a40de46f586765e9c43793470dfe08aa374c691268e1b5c09946d98ff658fa357c07927291a1e36b8693045519fe02e80351cf919162c186c9108919062dc86028c7b0e5c06284648c4f17dca3e46018bd25f943004621902645c4406461b80a659c41d1866b10e916b636c80a30855007600e97f48b3f0074b75458b803a5ab22b6c01d2d0d150e00e97cc823f007408f453d803a1e9a282c01d0f2d13f600e974a89b70074b3444d7803a1eda23cc01d239d0c3600e830c887b0074b334435803a50c2206c01d2c810fa600e95c0837b) (q (ReplayFast.packedGroup 6 0x218c51b86e509f303245e14375863a0da449892d328ce1fbcb6b86e50f122f0c0b680c9166e03ac5559559157d0ac60c4824501950a46065824503120a1406581f30772064c0c883750522075c58682cf03b2282490a9047254647e4327867b00710a460c98023005a065c148835b05610a46111829102fe26b45808b55151d0a4631f86390446190c31896790326065ca3389ad06de0dc415982910fa2203c47a43758446032c07582d1155a0dd436c8a350ba605b44d68bc316aa1a0c2fb88010af218c41dc863f0e2a008c30b884b0956115c0ed93a309f228c2341ca890fa22a3c47a437581d60b44011836f06ea2d249db44bb82ba0ce49864223848e032a0fac5cd0962275a065c3b90c7e18e431881930c8659e4111837306de0dc414884bb14a6285c5088a1d10a20c9c0ab834f019629a4520930d14b23ca45c0821b144e2b0cb5740cb90a2285c00d8191005205747878f3d0196282c75a8b3303ea288a25dc6430c6218fc31c967904460dbc1b8880f05233b6476e930c84470ee4148883b04462be45ca8b41102a4b344cb836c84470ee4148883b2fbe088c5a78a45162d088e1dc97df052220ec2de880f0d0621dc25d822285230ee4148883b94a628ac508885d14390a461dc8291164a2cd4587892516710a4612686430c6218fc31c96790772008c41d8aef15f22e545a0956503c603745c184af224a2f245958291092611c45bf91170aee4d9a577c3b92fbe24944078682924b0ee4bef887725f6088a341ca5d06d224bc96692c70d06576ca778aee90772fd45c483271249088e1dc8a1115f22c5c57790a3126a2574497890f0686190c318863f0c7259e41b0824d07725f7c5768b1d13d2078c581880f04460db43908925095e17e45959125111a221c24981f706b62bf441d857710252c3e590838515d929162f4889485630acc158880b029524965a68b0f0be622520fbc1f7067e0ee4492979f148a28ac5ca8b2517362d04428832706b6203c0f18af916de055cb36889121f52916bef833f06d224bc9668a45175a2842522d7df06d224bc966966d14c90db62de836c924b0ee41ae835f94b22e6c6098b1d052717cc13dc0df2f9107de43b81f714562c94aca8b41048229e20fbc1f707725f7c19f8369125e21dc0c9835f04f62844576959515dd09ee96392cd0bea2ee40bc41f787725f7c19f8369125e4b1c96688530c7e18c40c9819104820d6438b827b166a2c5c5bb81570bea58dc0bc962505260a5449291bf03ee47ea13dc241067e0bd45b18a1704f629243778a4496c709041dc97df06d224bc96392cd16c529061b7837114812f66253854097932e6c31f8639004600a45a0874d01da0384a9d4a95a9c660ea3f0c2c5063a4bcc8c082e9265109ee0cb819104f209ec5998789141605740938a3d0b861f84bfc833f273e2962527c6310c861f1c54a92a88fc30c741b4893125a6065c0c885c3219e589cb6b8a23149e1e2416c87e104f52f0e0ca81910672083a522ca2325e6293c0758b5914892ee6a939624975b440c50e4ba3898615c42a44a31974628c45d692e515f90aae1988504854f0aac1538312976b040c9914bb18d8a5dea5d2c4ab2db113c619e981288ab115422484f10b69081e01d820694370d14b9a8a1b309d13f616884fc8c7b177431e48e38696238a528c3cf14a119a6324866891bf0f5446f4ae38b9a2b8a3bbc1970eed189e2b886268c5f0d5431743ad8b9a0eb2397c2d10e5d2e762ed983c861b0c0418645ad88a616b25c9c3f529052e460008f1083eb07e40fa4117864a045a5c0c21b274d22461a48890843b0d2410e4b6790ae5afa170c2e12c2d06f61ac81bc96cb057ca5544fd86b213f25aec3432d4d094e1848252968b0824c054b31863e5eaa187c35125b90c36187830c965317ec39a81ef10492a9e2fd8aa6959717ec55dc33106ae20da12cc2590f0d20de41b90d8954f20944454899a9ee2264c1d4a9186a6563a53fc3572af1245e1a1858f0b2611fc48b896705c65962535c0df08fd0d9e1b3860294d306540cb885906ae0c4a1dcc3b91409297e1ae83128fc3064419a87e114bd295e16c80ea8e27196c3894a218bca43924d6cb9316b9232615f9646901f038406f8aee901b0af41b543b9901a0ee41b78a21030520361dc81888f170c84b0d43b990ae17445b288c902ba288419e833f14ae29a4a7f89ad2d7205ccac09549101e0d641ad91cb0ed61db41dc81d70f162e0430b478b804617dc9db880c877318e40c9801b004600b40c881df057a502413a861708362b2c2fb83b906c61e2c4978bad168a5c3457e480f91920cf453496b90ba253fcaa49581135a05cc0ae8b6510ae064c00d802d0322203c2fc876b0eda2a6c5c0940903bd203e31c8643101e2aec5988a6b152202e484d4a6994ae23245108b6514d20d641ae8a7f06d629ce49792c715762994598962494d329a452b836111920cf45108b650ba25e7c553835b2a9229fc5398a6501ba43ec16e97af2e052a9e4648a21067e2a3e5538abb14e65b6c5324a69ab022322531c27505b9295e464817f15092326534946714c6295c5c68acd151e232424c9084951f02d405b8b252c3e2e0a464c48528ce29a45668a57171a2d942e8863f0c7218c454786d109562e0c20f80b70b922ca49a386e50e32111411c895f1682) (ReplayFast.packedGroup 6 0x2554b5b844109462e3a507c0df0bea576c47488a706f20dec246847c92cf11f44b388ed2bb528161be837b0b9202dca4d49cb863a3d0a245cab709160d1418e969709160d14b368a06935b147c95f448b89162a1c0bf8a0714c217cc2e1885102ae0df41bd88b51252239446b96a32b0e272a359c5cf14dd122e54c85cd0f6e1acc2f9848b13591ace1a985f5150e21440ab837d06f61aca245c4ab0962122a359c17f14c2281c2e586b32cd9122e502848b177e126451c448b891a122c5254a05952621440ab837706fa0dec2e3892912aa10fc3768b8f02fe2812505d4e12a1d28165028a098b96171c56a4a0590a2055c1be837b1312229c4fcc37906f611ec23e872101be111c525872714b527ce8bd898893b31bb476449d78dda10224e5ca75047629b24d6c69d157925fe1be8379126b04fc293898111da595a2c8c59112fe60ea48bc31d068a55423dbc1570aa2160c2bb857d153a2abc54c85ef11c62a043db8ab70b86245a3dbc5ef02ae0df41bc89350a4a25ec99f87b713f21714530833d123e60ec55e498bad722aa249ac7d10fb258fc55e49258f26170c274491f86b6135a48bc37706fa0dec428879329be262a3dbc37b06fa22d455b85d112e20ddc27487890f321edc53d48f58be6039c1bc837b090a11f44b388ed2205228e195937a90c706d416a8359044e08da0a8c3370f6a054241dc29500711bee1679530833b1bec2c9819c906f0bec9a1878a904b0dec1be88ca8b2316442c787d90a4906962ea969f25da04444f781a523d1203e36484ad08351f563ae89f32ab51f1e16182c119f51e8668382bf1a551e7ec0d96f88257013cbcb812a8e97115cbf346fb86a2125c37ac73311390bee2dd82fa8dd30c64c0c468783c65cb2341c3570662176c3184643a41a0a548d8463f85fe4c3a011c6ed00450aaea878499263509ae13582aa8c731dd440e91cc85575b440cd401b80360aaa318c01b106d167e00d8aba8adb006c565456b80362a9a2a1c01b16510ed600d83b48a7b006c34345058036209227ec01b0dd113e600d86f489b7006c3ea44d780361e8225dc01b0df500ce00d803288f3006c2cf443d8036604221ac01b0a85047e00d811e881b006c5b343b9803614f21d8c01b0a090e3e00d84fc871b006c26d43758036135a1b8c01b08790d9600d843486bf006c20641bd803606f218ac01b07610c4600d838e8617006c1c6430580360c4217ec01b06150b2600d8304858f006c17e42b180360b22157c01b058d0ab600d82ae8547006c151429f80360a7a148c01b13950a0600d828084ef006c13b4133803604ca115c01b045500c600d803080d301a4a0d4223855a21c210ac733145d07de270819780862ed20cac5f726cd062e1a892da82df24dcc0140cb8dde032a075c4950e56039c48b97d8819712542de920280d702ecb4e9628805b147493640238b8e1fba00dca050036008c18e8aa2805317dc2bc963c803700b400d82431509006e00d802387722ad200dc023005a006c11f8a2a8037008c014801b005a08e411f8b2515f217a45ec4029805a08fc5c6402396be006e016874b00d608fc016956f04661c841ae8859005a0ee400d8b8d14562e5457c849901be228c11c8b24803718fc318801b032a008c0149467097615b438b80eb02de032c0c58ab48327037c0c8c5f313e9032e31886430f8e29245888aab0195062e31886430f8e1bbc9549137149e037c562416f8c62190c3e38a17141e2bb4065c0df227901ae1dc806b06be1d2c0168239077201ac01682110c7e18e431881930e2e05bc0eb81d914ae032c0068b911e523ebc74c8fa5077a1954030891f0ea21d147dc40cb857a032c5428359067e5f7c53983688197032c0ae86310c72006c0ca80230c86065c01484790ada0c540c58191162e2be45888b1515ea2974bd8419183260654bc08353125e5cd453c8a2a8317064c0ca8aed164a5e0410a416f877201ac065815d0c6218fc38b802d0c72006c0ca80230c86065c0c8802903ee062c23c856d02de05c407587c70446453491891d320e648b413581f91645088e0cb8a3b2d6229920c5c6310c7e1c5c4ec8fae8197519c5668b25171a28acb268b9480d708fc016c0cb048a00b4148822301960ee40358b6f16fa2ddc59e8b7521460dd44978b73258e15aa035c3b9044600b4158874b0d06062c55a8b550b7a0c745ac96d706d21e2449792c706ca179c035981d29b6606443f85510fa21d4c4248bfc86cb2d5418e8369126a25741b68a58831700b411182b107721d2c3418b5501960af40ec836b125e24c496392d306e20c741b28b130dca1e243cf8c072ab22f2c27c818a8f3f0c742de85e700d66074a6d981910fe15443e88753108a2ff2341c223005a2e6c3418b8d14562d0438ac3510b7a1e7a1b8cb4f182615ac60042b18772088c016829101960dd44d6402d85620a4411180cb07720dd438a802d06e22d0238ac291019609145b743718772032c111829105620dd40168a2b0c7e18e431886432cf22be406e8b8d0c7e18e43a3866e805b008c016837306e229a45a981491e7a0a2c785468381960ee41228b9486eb2ad4a338ae706c20c741b4893125a60dd42c785c70b861a0c38a9651160e28f444a8b4a8e2b0c745268a372f911a0e32186310c7e18e4b3c80eb14761f1c16e8a0921ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10240bf802f08822982017c3e709a200bc2458a74888311041f385c502aa190c204802f06ee0df41bd88530b2e24a4470896f2ef213ac27481110f122a7453d84e3093511062208abc8c87110401786430bea17bc5f84643888200bc58585ed163d1106204817f088100e601c82ed1469126e429815509361f9454043e794ca2a1c1f3817f157a11062208a6689370df41bc8a4c888309dc55b802f153a21440ab80bf0fa217e4245837d06f20dec2f78a8d14c2172c2cb882511da25ecb2b85251502554c52e43e794ca2a1c321840907ce2abc54c97b3091611042e58ba9163229541a98a8888830554533885306fa0dec52b43e78882122c1f38a6706f205542c88038888300bc54e43e78aba2a3201cc85306fa0de41bd85ed0fb251b2017ca0707ce2a4c01c85711532126c20480390af2154401785c1088225d40bf872514221eda392cae50e4a2b82220c49b08120ddc1bd895b088202dc321c17f14c100be2e08409007215441bb837d06f6559c71086e50f1200ba24dc48b151a0f9c24e8a9287cf00e42b8848b07ce2e7c24980390ae2122c1f38b9f0af22f6c24d8a8f17ad126e01c857107ce1024c24817f16122b640ab8a2709350f9e01c85790aa2190c50780390af22abc32187b7156e25d44a9840900721544245984906ee0de45468aa9094a0f9a3dbc5c5081200e42a8837706fa13a43c48e21156d190e3218a608e4b0ddc1be89248c8705fc20443e78d4e0f9a2f8c34f1481126e1be837906f6285c06f85f305de27ca243c4752bb500e601c840994ca2a1a01cc17f0072121c24d864308122ba43db8a05141910261bb837b0b9217c420486f314a628645098a5b04760d4c50f45f18b9205541be837b0be2296c52a8a4b1426214cab394ff0bea1b945398a188be317241bb837d06f602dc220895f12b62384b0d96110be22c642fa8c148c87441c32145f184ee17c224dc4870072122c53081550b92275c24d872517522bfc13b9567175e1b9442985f511e9126e216837706fa0dec52a849b1426559c42985f50dca5262392c5c906ee0df41bd80b7088225644af895b12a22384b0d878b2c22282453f8725130a1b942fa95671631282653385f51412302c13b8c0e94130ddc1bc86a707ce2a8c55b89a114f51c961bd85c906ee02dc220895f11c21e2c53f8725130b28f460a44878072122c52280390916121a2f8d5670dca261442985f111ea1edc502c353142d26161bb837b15d230242e494ff087e261459d472590a605542f88a048c87122c3218a45090f121c519464384ee10b450486431806292c5298adc8c8709dc2168a09164e190c52a8b1914d20d3c5a8464386ee0dec3218ac10e4a284a321c64314520d2c50f464394a6190c5644a5386ee0dec39249f9852a4f3a099c3310dfa04ca4b1c4270455190e1a58a16807317dc5499173091600342fb83770c4618741bc861312c63e54934924d14de4de422c844908ae483484685b50a6e4a5426185392536251c32191ed03f200e24b1c5f72c7a122c4b189f914a6299c53f8a07147f2aa49728abc93f32e7c5518bdb17ae28fc5848a7f25ca2f8a4b1c4850bee58f40bf8a6114ce281c55485f325ca27e450b8abd12c60d2c13b9107155a2de2516d0d70b96433224dca65091628e45068a2d0936275c52a4a0994122b942e48bc6956b5bd43684aada5a6236486b8ad325d929962458a6515192a3e3538a8e94cb29945334a8f8c2a2a3a532ca65140d2aae2fb8ba2954f0d14a524aa38ac62a62547c37706f2498c92394292505149e85c852694db23945364a89892629a2532c49314c929be1bb837914dd2a1600685b494f30ecc9ca8629002a0e7a53aca8d1532155454e4503876653c42814a1f9482287a539c0bb293529be81b924d291249a2536d86114cd29a650b8b1894cb0d1450b4a5d8aba2aba52cc39d07360054a024a578bea232c4729861140d294e5468563155d285e06f8a16949f0d0c1a28af0949b2094a5b45038e7600aa279c50309e616b43f64a498ba605742fb95812a92199437c850500561cec17e82b122ee16b421591f10fd9291624e8a8c805f10fc01784e88937126c2518a329417214c1be837b0be2282a4ebc37706f6275a520c0e7142d28f61438b6a94770d7426b4a3783b2075c20d47998f321e4251ac37d06f217b43ec97392a1906961c981a50f125554c2f86e51d1a4442518c2c3260d289e2e585c517bd28462e5837706fa13a43c98aae941f2abc2e5837706fa53944b3c7932441122e2458a6691eb055450247b782fe2b02245c1570916259c5138a2d0f6e121425584b1141e09dc5c285f311ea037c5a18a1706ba0bbc26b8a11067a2b3a3dbc48b12ce1edc54d8abc945b28b413b8a5a944f122c3db837906f6283c54d84850956289c06f8a390be623d450f835d2ade135c390833d067611ec5068a192fd6258a515c33d09ad289e1a28a1786f20dec2f9938b02f5283e4b38abc931724dc5e74967941e17d41bc837b131612142558a3901be259a4c5ca0f1526285c503848b2c3e17d41a9837906f629b406f966d11ca23a446c88a72c7211f45308499067a262a50bc48b0ba21edc30b85a50b46289c50b8a98944f283c5494a23ad72287619e8180942f587c4d09755222a4442507ca0f140d28461bb837d06f6172405b892911ae) (ReplayFast.packedGroup 6 0x21b42df885302aa47542a8878711c22a64bbc855f14f62a3416b82a114162aa247dc35314cd23d600588410b7e1e1c4708169015a059c088848710da179c1be837b2b462664302848510a605548ea8551124e27bcbd98ab725da219c3f187890dca548c5494487801621042df837d06f6214c0aa85e723aa15443c388e12b4626642c88aaf3072159454e8a8d0986121c16f816702225d545968a92890f002c42085bf06fa0dec2f395a31332181447289f710fe121c533486d950e2104005837d06f6568c498831b2e3d0a062eb828110d921d63dd84e28f0f002c42085bf02aa0df41bd88530bce165a39cc3b9108e1afca46822a85df2f441778b608e4b215cb9e9537066e1ed42cd85990e061be439c836505fe1e1c443873b05f91c3e1b2888a85df210400597790236236c4b982ee8907120c60146e38ffa1fcc1154643801605541be837b145913162eb887110da0bdc38686fd06e20ed4262838c85831324b45424f849e0b0413645f18e6e1b8a2cfc70f10e90f9e1a1930885cb17b4ba7400b908229842cf800b140e299c54c85b90bce214c0ab882514d9002e55e800b07ce167c1728ab68a27144c54c44db867a07241d883050dae136a2ecc5050ad61f5c1ae86930e8d0b9601785d904e615cc0c44039867a0b94ac680390fd917662ef856d0e4914a606180c5006113ae24a84eb0be21c842948b508b3f167c1f39583156d167e1f38ab7155e002c1f386430bb2299c0058565151a179c429837d06f6055c2cf8a930b7624a44cb8b2c8b3f0b2455495350e4e12544fd88a70b3d190e557861b8ab62a722ecc5d9005e2adc55e8aaf0ab62a742b681888b232a642b08aae8ae72af454c8a7f0a27154c54e44eba56e25842cf43e794ce17a442885bd02ae0dec1be8929132e0db4503427384e62fa42b08bd084e7156c2a98bda8317078c0c5400b8016210413985bd10a610fc5334367b0920622139c00b10821c941398a6706ce612443b8a3f14961254c20953486cf0d9c5488a3886cf214c2dd843e84e7002c4208b1906a609ca177c37706fa16e427542e580ae5214a9584f084e70f9c52a42018986176417287c12ec2049ca4782730a2500e6b3884f0801700bc550800b00722aba057d5492b021be4140873b130d00e601c82010b6e0d9c55b87250ada2c7c52d8497015d08061b38ab7007229842ef82010ada2c7c52d843f05de563a100c201150d0b962ef84c30f82049c2b9850e840300e42c88abd05ca0af41618a8110160d6c4a5944d14ce293c10045918b220b962f282e48b230b1453d403980722a72057c0df0c86186a005ca61007200bc0058abd0b2223b40578be514fe2e2a057c8510b7a02bc21f8b0a815f29fc2de885106fa0dec0578afa91db2fb453f8b968b230d9c52a8b19005e16445fb44838bf600bc5fb837906f655cc0e48b51149e1c8458c85e501ce120c9c4817a86cf0d9c420c02f15410d9e1b38a668fcf0d84392c02f0311167e1bc837b0bca11ea21fc37d06f602be0ab85e923a9002e21f833d005e0ddc1be95492b0257dc3c4800b17f62f345f185b90e0e13a46048971133200bc5fd80af14b5002eac08789067a57dc21f802f06ee0df42cf800b17ca2f445db8b0b0b7213a4b0f897713162cba005d5812a920cf4afb85df2e7a215c0ae800b0bf61104b38845d0fda132c876459f867a57dc21f802f11da23d439285b90b3e2f944208b8a8e4b0cf4afb88ed2b021e24017837706fa13a44b793530fce072453f87211716179439247e7ab021e241be8377067a57dc47684e912e226640178be5092a1f9a47ac43f11ea2f9c5238bb691eb0cf4afb95812a92177c0058a7f08825ae45c748ed97662f445c388418bf61a0a3f3cbc1161510fe21f842d067a177c01795492b0257dc37287891ce6167c3f3800b16162f942f4849a8fcf10b42cf802f06ee0df41bd8bfb17c63024274849f177a25d2005c7a50cca206431283770016188c1bc87f9039214f41f4923b246e47fc3f3840913b6485c481828d28ed10fe216802f06ee0df41bd95492b06560418286e50b3e1e2442084e912ea256c21f848917ca1edc5fd484197a22f8c3dbc73b03911c961bc837b092a11ea1b3c5e906cd190e4b086068c370de41bd85e508f9167e017859f17a617045dd459f8b7216ec5d94591868a0f9e24b8a6886cf055c1bd837d10a216f4465899915ad00e60178aa114c200e42dc85bd15322adc1b39583155d0d9e0178aa1007216e454c85bb152616f455b833d173a0ddc1bc95492b02268437e87ab14f608ac5338591157a0d9c3ee8a81076a1a4c93484ff24790d9e0178aa106fa0de4bb88981123a23ec5408809076a1a4c93a4039805e2a841bc837d00721f44bb8933f13365f8a01cc367156e00e42cf8abc807300bc55085e30a2e214c01c8aaf067a00bc55095f707cd167e0178aa10bc60df41bc8a670b3e0d6c49a8a808b3f0cf40178aa111121c842cf802f154212542448aa92d722a4a2cfc37906f62c1423d4367805e2a8442885e306fa0dec533815723a90b961be837b0c060d9c4cb82e705ca24a224dc37706fa0dec7aa8f5123a90d9e1be837b06ce0bb417791d48917175c2cf4441867a177c30d87ed00ae472c1d1866709e11026420887087cf00bc1bb837d06f20dec8ea8f511f263dbc1f58584805f)) (q (ReplayFast.packedGroup 6 0x34940d28189067a05d451d95490dca55c46af41759a8630b40d2818918be03bcac184412a92174425188192212449412684b503e613e410483bd0d7219cc86a91350cb64d54afa40b385863452058cc2d1a4a07849848da31a4a078461684a3034a06242e888ab049a4c2419d82ad15b6362c6ba93471b2a037437282c313ea0dac2c7892f126613ac96688c5138602c40598175026e21b2130c0df0be661843938260921b08343f648fb86ca611a30ec0b90c3a552247ac257057523b618d83171b25238618c965c90df21bc27c97a7071a1fdcc2347f18fe20e32017c4c7005d235618c84a70b7602e437888e12c921654222895f126e243446a48e1863226644d18907126e235646682eb2e69233605c86f103fd22ee39593c2915b328c9848d429157385472983e71b411bae35286eb0ebd226e395897c912f1a6440b47839cca53b471842a985521e0cba8489181be1f8a43ec6f10eb521b607e875f00121a9c00240db902a4b344cb85e90b76036a42dc62d2925210697d8dde907b3a6c88148259ba62054706443f91a6001a196c32d087d203e2de8605268226a23f4d6f311c91f9e2f488ad10291f8e8d088ab15151e9e39080df0be62f122cbc48d01be165a0d2c1a51ab91e7646088c32dc22364171961a834b0694616831d25f632ea1bdc345063a0da41bd892e8f1b037c6ea478790b62692384d66d1ae9190e1a383451bbd0df61a2837c8c3b1b945ae401980320e82002c005112d121e002878c80270014009400f800a003a21fc005131910e600289d086ef0014970432d800a226a194c4b10c3907861a283431b7506961948c2d1a4a06940f0817f164e328c6af8cbb30c2239446c964f090d07866ac8cbb02fe328c11d8cd5016a593c46e88c5151506966928329034a33b46168cbb069e05fc651966d11ca2364b27843e834b30b41948d2519da05fc6518d590c86173c21c8d5b197603741bb964d1abe33541ab85f9088e02fc19687210fa21a443848d350956069430b8d4d0aa253943c995392f262794aab81111a065b8415e81e12d120c242414709894a1a9c3ae87a7137d10e66ac8643185a33b40bf8ca30b9632ec06e83771abe188469a84a5234210e2321cced185a05fc65185cb1a861bb42518cbb016e13aa312c5832e2d188e37684a321be1d6c17182df25b118862e784ab0c3b160c34e41a5895615f40d2461ba57653122cbd30b2bb5164638580c92d51163620886972cdd15ce3c488608ab3185481b45138c2a4932275c0dd01f6230446192cd12ae539cb5144e987261604407449baf524b7ca7740cb864e032a243c23b19a9120eb3b8620887f092466a4439848a33520cec49703390ca6194818886fb0d046e4437ba59a6182005c2cd00150ca66ab8c2d06f60df46ae8cbb0bd208ec194437d86f630b46ae8cbb19da13646ac437b848635741bd8cba86030c9c180437b8b7a30b46768379907a20521bbcced2dce3562194ccd517b23562180c1e311210bbe2ef870885cf1fdc01542a18be61cac0739103271225f200cc019099d069e1969171059a0dc40d3968e84e70d1c18c96d282d353a49a08af282430d0c872411d89121cccc0740e3892a150201ec0e311b24b4c00283290b96435c0b49559020600f445d400b86560944a82800a805f0484baa401186025322005c8e513ee5894bb187d1026a044a002ca67001621042df800500220b9c21f4011908217a400585bf02aa0df41bd8273005e21441948597124e209447089ef13324bb485a811d00222e1a017c273005e0014420800b0b7e2f7c2b0855318160a845f642e790a22ada150c8ed09d6120a139c27310a20b9a139c00b02aa0dec1be88410b7e17a449389ef054209cc3c492ed05cf001455b42a1908217a400281110c862ada139c00b000a1e1c2a88511001605541bd837d108216fc2f4892713de001413986e51d920a845e3839311aa2ea4261855917d90a860058155108216fc2f4882513322cb2139c00b108216fc2f4837b06fa05542cb88e102d202b42a89821104a26643028485124e27bc00288f904e63b245968bc684e7002c42085bf0bd20dec1be81550b2e23840b488251332181421c8a92823b002c0aa837b06fa21042df85e90b2e24dcbf6402f800a21042f482a1001616fc0aa837d06f6305442883290c86165c4938825087e044447089ef133215440b492ed10ce181405687e30f1242d43728485179a548c5f140058fce001401785d7023a15b4543411d85422af2017c005108217a4150800b0b7e058c0178379023a10fc24d8f971ee60fac0c2858d14fe2af20b3c66b073504760058163005e0614008c2a1108215cc2c84005908200140088512800b0014008c273155e002c0b1802f2f660612002c00b108216fc21f82e70bd2180c4cc88d902ce25c44cb897904e6217c150862506fa188c1bc82ef12fe5dc43f489d5119a273400297791531001600588410b7e18941bb8011000a0df430e811d0f3a13a2177c00b108216fc1bc82ef17d25cf4a9b849b1ee63e5c1f5936a84e7002c42085bf1032121c139843f005e161c7cb4487801621042df8163005e186c21f84870309186e30d8840890f175c1bb89d31eaa13fc7cb42a190da002c24382a12f6623d43c3c329156d0a861be837b1082002cad189f70bce23ec43e87d1090e) (q (ReplayFast.packedGroup 6 0x1443f64a13809230e2508d7290305283e63680e718a515163468544921b039c6344205ac3e0dbcaa48205121928361508c1a90771a1441d4a0b8e6e15aa504c5d507321432503c72b1ccd0e5e1cb8414940b38643998e6693e7038406f8dbe8ad70d5c2b5424f849e353a273c4c309cd27be2fd91d693af166c2a749d5899211724e8c62d2649012e261804b13a20262025c04d009614324e8c07100ea541a4e6c19d198926c6656962519ed26969ed918492a325443f6499b81be32b24c6d37929aa0ada4c5cd7325ca36424c2c0df01c2370a4c0c54912ff525c2a2497d848a587216dc2db2f7925ee9ef8bd492ef33ac2af8ce692eb166c38794fb0a8925be2f38cc492c316f42dd8e0e92bf33c467b8cad04c233a24acc3e507b2404a2bad81508bd0ee61dc857492a7107c073961892a301dc9bb494ba5ca32ca49ac0e70f95249e06f80e11b7124962fd9572818f0ccc063491d8f721afc42649178d2e1a2c20c487d8986151403e93f28aeb15d43fc88450d9221f2476c68d0a9523862b08d4088f3176c23c48cd8f265b5a23ec5e5083e122423e48c9871a150a440c5e72c562202460c7212f1d22b6ba48e9f2ead22ae2fd955290fb15d426185fb0ff2290c3eb93030a890df62ba87fd06f921be18e8a208e1331bc384478b9a96342c3c58ca890d74a0c3a892888e131c24642415f82be5cda2cfc33b0f62167a107c9472a56083a420c85903ce297a412d7d118491f2e2f497d68f8f420c81780f322451dfe679856119d51c063bf87011a191e8625389b08eff1c043bf478d81be37023bfcd19058a33e239fc48918511c3e2cd940a8e1332343cd8c708d7b1af461547018f8e1e8237cc7110e0208aa35ec5611865196e2de85b9190d0abe21482ae8ca3409c238904489db1e4c2764643908a09d44254631ab0a237c5b492348b8316f42dd8d488a1313242a444f3839616d2246c26723d91196818912501e642121bec4c307721b8c1cc9856862316e42dd8d4084e3005c09787ec84bb35bc2b08d54801f245c9639625259a4ad458997ad13961dd43289637001d088e15f879b163505d6641849f191104ce2fe8027030502ce1b8873e80ef008400a812e804f02c412580b1047e069401387ed0bbe55843728c2d02fe335c05680b318be03bc07d88c111864b344ab9597104a116c8924027804e08fc058402781620dbc6168c5f01de009c03b81098e9244ea013c109044603bc6168c5f02da02c40bf81a50bbe057419888570c62274cb0f95610b4a03c437e8027026609742848465097205d41b986bd2f8105d60ba8e6284bb19ccabe8c2d01e2069405885df2ac203bc62f80b306fa566488c90cb2b1609d425c9385077a1af4880877f2f82449c32d90c08267558409994251111088e0d285df02ba02c419888572f665b2cab0801b2d9a587cac086fd004e04bc00b837f03e20c4c12e82d3062206e415b410981de30b462f80b102fe02cc25b9124804f009c08494ac840b177c0ae833110ae5584ac086650dfe0814435822304e21f2a1becd511aad02ce24b84991cc102c60d280b1144602ca136c5c92d3102ce059818083c31724b0a40b3834a062405894ff185a0784059864304da39546ef8dff01721234b60436381be2e9a059c1a5031202c419e85f90166552437c958102ba215c1b187630eda221c54d840d09e656621b1cc2d034a062405894ff164e552437295810f82350c66a8d4d197633b405c85c1091a13aa0d8c047036102ce0c480b1034a552437c870329fe30b40598d5f04db350c66a8cbb04c702e42cb41e1834a0624058833d29fe30b471e8df50172374406f85f3091a165c5d3833f09ae38fa058c0b11ab10516162963904da236417494ae8163349405881a5185a07840a2961f06c60c6c9618840828b07846928c2d016206240d285f92c3e098c1b1824d06fa55b43a1849913421c843a0814505024c5c499437d985a34940f080b1034a0624b0f826306c617e41268a3b2ada0cdc3908145125e24c4966935311b20df4b1c95871baa164c2c7849914d50df66d683450e1105161b581451b8a0b146ee43639afa35d4178c5f311c1098eb0f85f9050e5b3436c88ed09320df4178886f06c61e34afb826305ea1bf4387486f86fa21bc05a96c31b8a0afc6e4486f9bde0afc6f9478d925e24c449992cd11b2231438480b52c721e3407d4709acda36b2178c37d1afa1c246c98d95259a0bc2436c4ab0d730e4c2be841283c3349461681a503c202c46af961f25ca43746d641e1834a0cf405881891476587c12641759bba37f430c8e1481670cf451d8365005632ec66a8ced0e4228ba058cd591a4a30b405980b11abe0d1c45640b19a8606940c485f910ee02cc6928c2d02ea02c451d956d066e0cec39081e106d6356c1628d0283c3128c498893311b2270cb5b887d1af902ce61680b303c239549728dd283c302cc6168d5f04c232ea059c1a5067a34946168175031228ecac0891f1ab655240778c5f2f5e1fb453180b321f505d66ac81a5031234940ba81e1050e23b49618d5e83c3350c0c481a5185a34940ba81e10ba221bc36c828711da1ae46518d031a2a232466a46b985d60d046ca8df32d6e5a6c46641e19a86317c5b88d8b054235d20bacd25185a06240d2833d2a921b940ba8a3b03c2395424c954083c3) (ReplayFast.packedGroup 6 0x7f6b9a8caa8277001400785fd027624944be8c1b195607f42db8cc283fb32fc05c849f05dd04ee0028cc50bce25f460d8cab0942564464980b90b7617fc66195490c0a1b944cc89572b2d00162fe8005031104de5e78cda800b1db437985fd0b6e29fc2dd848f0bd218144ce89c3118a26649698957120e25f425984890f4215043da880f186a2acc68d80b9128604ec09b81fd088a110c07f97150842011c00247b58bd218144cb92cd12fa3074ba18cca8a8335b42a08cda8f434d644f7476d8de62494007473f99b258a465244c98992574a379c6f30bd216ec4be848f0c0a1cfc4cc8d6b186e337c4ab86f12cc91cfe37985bb0bd218144cb92c72a6a213c61846f3ac3a19f6121800e8bff128440745d7ad96060a2dbc15b0305165653f81888af7551c3f6455f8bbe552474080ea81971cac06545158b76257449685fe89831bc46d244bbac5202ecb91411d8f6a5bf4a9b82d705fa1dac3fe8846801f04740078ce882b7177c2b6400f823a003c0ad85b70b8230a42b6819d1a95122e2df85b7218615b46cf440d894e561cb2688d91a92266424588e10c0d06a6b268d9a82b704740ad8c290fce32da08ec11d03510bbe2dd859483530bbc206897d0351103600785e5081a265c96692c726a6440ca7784bb183617ec86c80e1118112ee4e68c52896733644d48d6889131bb43788cdc85df003c2bd85152f660bbc24484a13001122625d857b001e1454bd982ef0abe1bcc4bb42ef891212ec17784b32a92610c2eb44b3897615ec4be85fd01a2130433e84b32109145624485148acb339c2b28cf28983610c177c6071332255c4cb84bb0eda55242eb800f0982552437282ef259a1cfa3b6c57b0bfa25f4259876c8abf34fc2af8d548edb034437a9084898312ec260457b891212ec00785fd0a2a15ec2608183060a1ff499b4515897616ec4be85152a921b942eb85e70c0a265c4cc92cd12ae1bcc39fcc1f0e7e02e4acb473f8152576c6d445d781de17f423d9383224914564be84bb001e16ec06885150e7e175c2f38605133223643798a288baf19f461b8cf70eda55842eb825d01c21ad239fd0850cfa1bcc37ac6f5016e02e46bb46f5ab9230e2379c5bb0de919f64a08c410176317228ac0d10b7617f43a484b72516421428a85e70c0a1cfc3938c67016e363228ac5150de619f239fd66b132d145628a8e1a8de71cac05c8e008cfb310462e854719150d461a88cac8c3f33dc8818cc48a2b36445d08dec89e336343998da6898316ec26089970bca1032277c7271b85130696392cd0982440ca778cc4898332b4678964b19ed12ee007856d0bbe4522247c49f094230c223dc985141d05d63d08174881b16ec59643b9892e123a1c5c5531065038e2f280e287130d54451438387262e9218dc69107050ac61f7948884470d6425d41878c9a2ae208ec4a10e7d003e08e815b001d06169c6803082b7125c614411d8912003a06ac0d5039103ae19b82b110e103962fd8cc31a9235b43fc895281ab1edc39b83b8801f145c075811d081a03544b08cf519ee32b41a385e7301e5f74bec8605132e26644d192cd25a624dc0bc8065001d0356206811d01d603940c380d5068a17a467485bb0c0a265c4d192cd258e24dc0bc81352d96338418b8a831e86338c15e851503720c1451340d582b6214c0c3840d01ca0d142f48157023a33a45388cf30b76220430297d9301e5f746708997133219f43e98201259a255c4b88ceb02f21584032841f01aa1304465415b823a03ac67b40e5823a32b206ac5bb01ca1cb4090951d01aa1b9405684f10fda1e2408884ee82430e2c1c4832c823b1034075811d024216ec0248d4a824303ac206831b023b32dc66285bb023903ae206812101d606141a285e912c218144cb92cd02f204d44d1893713324b4c6748cf5063a203c43289cb2ab2331c3c482bd19e2056c67987f914861edc88387d7108e088c39b86bf2dfa08aa0adc9cb057a0c74512815b19c24fbc671418581d6048420686f30c3e3522075c47b19d211ec09080eb0bfa24d40c28721145e3342075c40d024211ec0758d4488f71bcc2068121068a17a42dd8605132e4b340bc8135134624dc9a985fb10161fe445581c919c61c84541841f19c211ecb9e83a513ad202e09a85bb0c0a268c49b8cf32f0e33842dd8605134624dc437880b06b62034a26486f99e618144d18937143e338a379c40d024216ec18dc0e72fb1048665b8cad081a04841a185bb10de330a10fd48f195d04862068121043d06162f885fb0fae0614bdc421f868616ec65583191441048620685fb0a2e17f449a831b1156475c2f28721050a16ec302899d1386265c9a9890f068632fc660841f2a2e11ec09086a705c6011410f431b8bca16ec30289a3126e26744e18cb1197e2a0c3958121195e0dac3ad831b05861b946498cc10bbe6132206c6f319c906164c382f5081a061249ac86903091bce6908cb30b760d3c49a4595901e26a43798595299d28d61a18ca91a96591c66f41a9998e06a467a422399ea33ac670822319c528ce64b8cf513b233c2516c3432e6928a66639629192d289e67895fd19ed287e161836a943302e4b8546f586a21bd2452c31911490c7e2dd88c3118a255c4ce85fe83ff0c7c0ff4a1799e60b0c67141a98bca203a02ad6fd0f7208aa028c1a900aa)))) (q (q (ReplayFast.packedGroup 6 0x1c9c84b413b804604ec0c88d451a5233641318145050e1b646828d1706820afc19d964719490cee0a286d91a2e0a1c6829549197e3a0426d8a9f1ab1051666c8d450ba2359c0a28cf106860cec652806b2c8e1b941629347066e341219dcd67028a33c466c8d45067a552448f86e51a2e0b0c4528931120e55fc05c8c30828b336418c8d45147655bc19b833d0e821d0c6828ca50e7e61642e488dd12b630c4aa281450dca0a046a74263832235ac0c88cd91a8a32fc1318c30855b4b1caae8cb684c332541f38c1c832309340c88d21199a1bc461280b904c22e6464d426183223094690833d147632cc1308d2e83230644156833b19be331461b834509650cee19d90dd19550cee86e92e518390ab666890dd1a95064650e8a3a827708e4011813b1a8a33c40c88c31197e0ab46b582e1925623a445397a8855b32fc618833b0ba24d1c37f859f1a8a17e41b293c712a506466788d291a8a06441568d6b093630c2156cc311ace0cec2e885f9055a560468b93470cca32fc37f80dd058635149e3910312a623a49668505122624bc6ac82e1123506466948cf1194a0f9c618413b8472008c0c8813b1a4233a46148cb709465b9c6a544a3996e0a1c67f831706860ab441e8d10832308e4011813b19d230a40c88d4b08775b9c65b4191985234846a382ad1a2232dc16180dd032110c64a58c2488170e7c00b801503950826920927707b640aa09dc0230276060419d85d1268e1b9443881f30472083410487ed239610c421d840a88631854218449f8e561c9c67b44318862102a244d80714fa246221dc7490e56495c9458437212d10c62428749096a0ef43958fb51f6e495c94b909723ee1d6c21888552bea10ec4e184d311de23dc4c4918d116e529c82281c507ea484c93885192701102e672957119ed102650b8ce48277008c19d85d1268e1bfc4388665147617e4106820903021fb48e5813b050e57dc27c97a706ca1aec03b8489110e5754205840903ae2a6c20b84b48817212c0ef8583289d04ee156833b1476102c09d833b0ba24d1c1568a3b08161b941508c1b198232c425182c306d624cc4e1872b0eb512261f486990055102e6728c1f195a33cc67182c3032504ee1508cb2804707c4011813b048a102c6a28cd10dde30a4aeb84888817008c122871b081604ea05dc0bb091f02e405b8c948817123c66c840b02fe3292247c6ed02fe034484a80bb01725dd464a40bb983202ec60e448982fe327a09dc13b1ae235a46a48c3504c2330a09dcd691a9230d40bf8ca70b9204ec66e84892b0e0c9425d88d705d64b34b368cc28277352461a817f194e0d5c11d8cf51986037405b879d2c41008e011813b1a5a358c2478cc31ad230d46a48345093e3374259c0b92d85127e61a8d491ad21b646b68859068a4c24653815d054217cc06f8cf513ea4bf41628d08891f123c6b443af8d421a9c1d7448f998630d46a48d1b091e337405c9746891f08e46a482a119e904ee09d81f199ae30ba09dc13b03e2008a21ac34310e507c60f88c29052632da1bdc15d067221020f8c85903e230c41bd8d1706b61b646b38cbf13d233642e3831d068a26446828251086a4bdc67883e7112a5b5c4668ca50bde1e246a7812725ae356221ac15d08690dee1bd8cbe886b4c24652437b86820dec42e8cf086f71e9cab741f1863a55644f88937214607c41bd840d847232b21bdcc1b13d232aa0f8c6ed0b8e0d143f7413b8046349c6908d2903e234a469086ed0b8e3094251813b199a0dec36c8cb31a5608e467280dd09d6188c056872113de0694b5088e525a65e544308cfb0f26523c691413b827634821bdc163132a34a41bd8c2487531fe4015437b9a1a0d2c1bd92cd2e850dee0ab84a30dda171c428895513ca5e544308cfb0be6107cb3695452a3a239405688cb291e1354691402386f634bc6a58d6b1ae2008c1a28cc486f70dec1d483ab99864b9461a43a986f60ea40b183ab1a4e26549728c2487575d641bdcc31197e35a41bd8d2887530ea46a58ca91ad635c4bba8c3687530ea41d58d491a5a329c1a3930918690eaebac81f11a410ea66a28d29194a0d1c9848c3084d704d455541f1984a5dd464d40eb9ae25ba468d40b3aa921c0c43485df0be20cf40ae885906b603ac05981f0840b196413540eb8be203ac31483a88157048c10280aa844f0b343fd87c9044e1b7c0f543a98e760ed2196c3a907560cb21c0c4a7189909c696788a482e7047c0b941f1876a1cec5b2843505fa1e1c8e4827103e10cce3fd87c92ca60b4439b873b0e721614206414191d627f40a04203859e5be2059c5f101661c0c9a341ebabce1d1c34a862e83d30b348e841a7800a04ca091c251059e4eb2055d5810f7e55240ae832b22e21b6c2af8763076901ee1018380803b0d6c42c833304a2057418981e903d60b3409181a7003a044c03d80aa89071a44241448b860e0be413e4445815a10c42bd4421a9ba36dcb728dcc881b1b2c4254005800a5872177c7272d5d001633e80051a8a103453f82ef1a95103633e80051a8a10846a5897d19a210340ad80e31a911036002897d19a230a42108d4b0bf6351c33e8d45193e122c2064421800a19f46a282ef98524b9465b413b984a534c696400f9342334a002c005027632cc2dd800f12fa306c65584a10dd223546628925197d) (ReplayFast.packedGroup 6 0x1814b2483808263129c3f3411d8e5e554c09882270b520a9a008c01119c102ce0e9827e8023587400880b3195a054467b82d70bfa047467696e919c60d5412894c90306265cae6838b19d504760a88cf7023a33d42de884f183d05462fe8a7f0e4a00746768cf519c616f409f8943092e307a059ccad034e00146748ced0bd233c416b9649132e4b34b2b8ce306aa0944a648cf702a202ca0d3c43b195a02ce2f483ae803b441c1994011ac3a32b40ab85e90022069c60f8ce908fe16ec3018997259a4d4c07782611db605dc290847c802317f40c1801119e632b41a4984919ea17a4193816919d6049c23c85bd0bd2180c4cb8999259a4b4cc18878909c602ca008c5fd0022069c6568cf3183e33c467485e308fe125cb2485bb1132265c4cc8cf7259a4b4cb2b8ce30a8233d427c8a330dda15cc00e45418306268428cc5df07110046008897d09fb32b42f484f9983e33c46638bd919e912ce0ae885903d627ba240c5bd0b723842008ccf30bfa060c4d0815d195a17a42ed88570bfa1dfc60f8ceb0c82265c9638389136233dc3ed801119c50e262b6858701de09848974011859a00441c4447988f212ca19bc3372d7111fe28b84b319e50ebe60f8cf119ea2f649b743498492331a110c6352ee501b60708045892a1cac2f2856115e6265c4ce890f26a6270c44d8481175608843ae847f00da1a9435383af084601144a48349136e22ec37b44ed8d825a42275c49701c211fa0f5c1eb0dbe0e2226dc7dd18f512762ad849c89af1f6461944d58ca63072269c7d90fca31e2262c5b12cf912eeb9e8d508967156c676447988f25d5c2b244b18e5639a2251c6bd040213ea24ec7d92c61126e18c8cdc88f31eecba0443b8bb65cf221ac72d0e6210e220fd4250c524cb2204c34507cf172cc2743b588ce23e41cc896286cb0d941c2c38512b208221c2c3d307be0f8480b4371a0565fa41e6901e86cb60cc814435180ae0e7a19dd68130590ca603e814a86471a4411542738b4216a413995f28253005409443138e0e17c4b5c828105ea1cec444868b0ee10b9e17b89ba8523566417a96a908ce0a4444542e185c2131437e870d0f560e341da42e1acb6131414087bd0e860ed2160c2e10dfa1c3446485050f5a0b02170c5db303e596c23c87bf0e86150a15fc915278507be1ae96cd057e0ec417b82e1071a07bc11542e18f4a234215fc6330e8623ea156c6fd0e1a0dc211ac313046a0aea139c4fd1115014619e85df2a9e0142138c27122050046183801084db152c387853d268d098e25f85570f310986070899a844b0d4c1a8421d8f2a0c8c54a41f1992604fc64c41e18fca34620c8c4bf09d9054e25f952929d105161a38aeb2a1905062f5957682771e4c25f954c822f223444594530d22579c409852d2b4902ee19b84d68173338c3f28cec816f4b54b51400f8276003a059cce32e86307a057c1412cad008e3cd8790801f008c123800e80d70dc4b1f400f804609040f8802300d633446908ce9001e0642035c00f00d6331c60f80b919ee165c656406b801e01ac6978c250d0e3332035c00f00d602dc66f8c1d070a32aa035c0af04c202bc05d800f03c6045c059800f0ba201ac143868702a61e2a035c687195235bc51a806b058a1b949a48d0a822f078c1a18c35183230dc2e885c900d6591c42986e5022e4d1c19b8c20815f003c0578cdf19560b8460e40af801e078c05781452e5a33120a2c0b903c602ccaa486e52afe2414966892b0c3d02ceb968d70815f003c61b82151835003e0078d2119a233a461480af196e214418c81e301ba02cc4978a2c81670874b70835b1a2102be6908cd10302352405980af196e34440138263153e4b3467f892f050e22941618d46801f003c0a28ce5198e27a460f4145801e05146669565184905160a2800e81cb2db4669400f801e33346728c2501ca078464d40e5984a02e469685f901660cf40578cb31a1a135c013834f01ba17bc0728ba71a561274471962303ea348a007c00f19ea331c0c080b3015e32b46718027068a595c54f92cd19c224bc14384092c75054e95c8a18801f003c0a9822519ba0c140c04225801e0d0c0c080e582a620642e98329060a30d46618d3d0172037424e8ba701ca17bc01341538e760b9a007c15319ba32ac66d8181016602bc6658027153e238c0078cc882a706041a1827304da12142588153016202bc61a80b901ba0892057c0af1491054e13188e9259a2314453892f114a054c0598a191869054e2f78153083e039cb52427386320d0c6618c1b198202ccaa480b919621b941618c592afd09b62e985f90c2e28b449792cd04da098c058910715c615dc5248d3d186a35b468d849d0172037416188c684db330c30e8c1a84c7595cb508c23016630d20c8c2731a95051605b885d195504ee1258022816f171c21a402383e2008c09d8145047605fc0c88d45194a33c413b8d6b0b92559c3728cbf186224ac05b88e512ae55120c8c145047609dc0c88ce91a9610ec6144191828a08ec13b8749028a08ec13b80ef0322257c070866e8323283460f4145828a33646a295670dca30c405c817f194a09b439f4145aace1b9413b817f047e05146688ce91a96327c19282ad120a552c05a8c28828b08fc13b95671c42199438c86d702fe03440a28cf71952151c66f41458176)) (q (ReplayFast.packedGroup 6 0x18fa186c68f056d0abe36484ad09d20e4c2c0802f082201d42949111055e5df215ac4db191d039e0738c6a837303ec7f78176829755241978a7f06ae216416987c90ff62d94af5809118ae06e40ef807180e2052a136c70d0dfa1412102d57905fe081417a87f9039209b438787b110e1098e6b382631a9d06e615a82b705ee06e41d842fd8f560bf2183d6572206338a011c4bf00450ab667a8a2f19b904ee6768ce519ee195c67940e381c604ec6de42ab8b1609e2154c00519750a9e0028d588323170c0c841eb89ca07aa139c7950fc10976490800e844f00146a142238aa20e12103c311001d08163f984c8803b097c00e42018b3225d20f6c5c3119907ae18382a883c31c9c15540438086081208dc321023504ee07184ee823716e408d85e90276180a0dec965187d069e399872718cd068631484ec830716cc262417b8682373a090c121088505d624b80df0f9505a618a825105a2088c0de82c7061a51520adc5fd06cd05461a2834b1a1904f611187b90f520e3c18682c7062a515209dc8e71331049ec03848914fa29445004123a4fa46b428e9262823b0f2c93241138b36548207fc1a12db903ae9d281e11add033e897926908e649f2055c1ed28e901160ad8cdc803b5874125801c807b18b43148816803b0044022961d003a00f2036c5531a81007600e82d70bc617f42eb806d01d60d5412880ab11ae265c1c580cf10ea573408882270c0a05d486b8c1902623292075c06d0bc605ec07592cd0b7a265c49e860480db32fc60d8cc30e2a331200ec24b0039017665f806d195500762fe801d05ae178c28b85d7030601740bd92cd132e0e2c0b4855101fe1eec09380b38166213207fd7f71a9e1364615405d8bfa175c2f18cbf1836330c5ec8245195500f6b0e80450022017401e824b059a0d54128811d0156265c1c58151019e03fc091820081ff32a460c96e71949033e6a78c2b2dce3552055d2cd29925a8461b403dac3a092c01e40a184c2531a01ec05d2c3a011400880ab059a094419585e30402265c4cc92cd0142033c1a781132d4205e4b2f81f3140630c461a8c19027a00f2067ccc32a0a324a050c201059a0944195815d01fe45c4a4781270f4602848e8819f019e044c09d41698c06181c2de81748227265c4cc92cd25a65a8461884d5186903fe16682510656178c28b8d51034e265c4cc92cd12e203fc1a796a102f230cc61a865b185604d40c8811302225a2207fccc11836330c09d8cb9196e125c21740ab8bfa05a4055818280bb0044022805d040e265c28b85e301fe07ac12e80eb0b7a180c24b84fa84bb330450a8cc2840f4b34963817b0842331207fc517134203fa0bacd69094e30d20a8c5e30a2e16fcb1a8605238e129c27d411d997e330460d8cc5094e156cc2096d480bb5874125805c81ff03bc0a685fd0b0e35448d8912f04c2460a02ec0450a2e587412e8011023a09cc07f899713324b34969817b197e330c65b805d13b202b4a478c9281ff17040f5983902e9017613984d10b82178c65f8cc11836330c65b84a702a2156c3768515063e03fc35a8999138e0174b8a89570dd6081c2214273834e265c966817b197e330460d8cc3197232dc253842e84bb05342fe89a10b0e35448d881830a32460a08ed61d008a145c00885fd023a060c09d817b259a265c100c93d03d7178ca7b86050b7a35b20d3c38b0bc6145c6a886030b7a354a0bdd657102a308a09dc5e3197e330460d8cc3094e156c2de8bd90c0e32ac4cc96512d0a25c409d8cb8823b05342fe89a10bb612ec2c38389230646c200ec32b10b2007408e416986ae216419585db04e655840f582ad01a504ce69188e31a19032e2dd849c808b04cc065804482b718646b440cbac3a00440ad801101960014c2485fd02d2069c1a485bd02f6080450897f084035d5c4568127142631020d3c00530920de42de833282d300440658169040105ee1a794c72b1105a6002984901960a9c1bc40cb800a61241a785fd14fe17ec86c87211416032c0b486bd0cb60eba0b4c5e92d4623a445383790b2613aa0adc1a70bfa060c0b4815b2e520a9c0bd8201809230da0bdc93d0fcd056e077897d000a17f40ad81272eae0ee425c80e72249056e0bd815a834f17f40c18201000a10ec0b485e904ba164c2dc81a70e5612543cb425d88f2128c427825c88f30d3c1d7c0e72b1105a600285fd030612cc2ee95cf0bf629fc1ab885902d2130c9ba948f024e114408b936c82d300142fd868314fe05a40bdc5bd069e039cac487cb092e1af20b4c97d02b70d3c2f480e702f64b344cb815b1cb618646fd415b95e635b2071c7330e563792022d61d00220114071819d1835038e53f8cc4808b5874008824b0089032e2ea87c307324d5c093818280db038c6614045a29201144be80cb00da36bc6d98c430e2a36d2036c5fd000a1d24077806d024e5d5c1dc84b9224a4a2c399847a819725f465585fb10b201140ae800500da130ca47812726ea5e6421387c30ad501b603683270bca032c6f081691bad01b66f18de718a201b46ec4045840232e42dc82012fb6056c42f896f0c06265c96394ef1bca37a46ed847b00890e061689790869301246484333809235c2153c5bd0b72012472f42278b7a16fc6534055adfa1fe43db81c90e6e015411586bf1089069e0248e5c82a3) (q (ReplayFast.packedGroup 6 0x434a193c367001d0bee14a90ac85b7211c29a884c8593176c007411d85920b6c08e82fb20410c1673394ed1c6d07ce0f98305187a02d46cb4321886e418c8ec81fe863f1a04a3d4315908a0764424430fa0861d448224305891e30f2135c26b10d61d4c3aa929e835337e40d48e588413137c10440499ad633c40248cbe84d33ffc3c4811104fe3fec7fc84e104d10bce38882f285f70b6c1e4903285e70e549e542db859204741ef83c7204504761f183e102390b261b897e907ca0f3c92f42bfab4a1762137c3f923e50336137863111be03320adc15b11250a0e3938e1c84df18c413783d7077e408a137d017079648e2135d2a725421d5c9454217876653c4349802a83230b64425416b9a7e1b6469d414f850e560c09740e3864e5a3206cc0d9032102a611f80a901b2085a054c24b047e02a40b5814f04ee3114135817f1ae602d43a480e3212d09ae11f816b029e311413b85d104de092c14182bf0c2e1d9413542bf829e559c0bf9462850708fc0a7827702d609bc1258615188a1d24135c0e309324a2a0a7c16b029e08fc6e0416b829e09bc122823f02d60a0c0bf8e1f06a631ac13596c2850708fc0a7816b015209bc122844702fe1c841358d8f18d6039c24c85f30fc505ae11f816b183d069eab386fd1c42199419883b10af21b8c16d416b847e02a4137816b02fe325a0b5d5670dca0c9405a96c315160bac48540a9829e09bc122824b047e37ac13b8ded0e921c9c054834c829f08fc1228cc704de0914125823f029e05fc07786ef10be0b242e781a7088e0d5ca6085f90e42107caf38fad1f5644dcad284bd0506037c0b58d7285071bbc4288c63188a30e42e185f31d924ac44f2846f1251069e19386ef057e31b463181a7188a170c31b414f847e092c122826f06de0dcc141817f0dde217c0a7841f05e5053e3778447057e31a463681a7188a30e4917814f0eb10bce07780a1226d0a0e0bf85cd0dde217c2bf82f3088e53042fc9553050629fc34e8721083e46dc0d28485256207c2164c6ef10be1c6c06890950dea0b2463042f3857e307a164d64d1b110afeb26898a856b18a4ba242a993423412137c23f049633c2135cc6b1b1e02d46f540dd869e037415f96a084bb35ec3778d9c84b335fc2608d98823f35a46188d17197e32943f49742814b057408f80a504dd090e233800e843b172c10e4227880e01341d0420987b224e499c8208800b00142b74223800a32f210bc00518c908260028566840f00142b441ff800a12a20f1c0051ac906ce0028d60833b001469b4191800a30ba0b2c32502c906261a985f5155a27dc472962502f21f44135414f9052208c0a7417b83d61cd20bac06f2cf5056e2be94b082a7201cb63400f800a003a098c1310275052e0028621001d04ee1ae94c082631fc4ab74107820e36aa090c4592969046e1b28223023608241eb924882370f8cc0640f18fea096206dc5c302a503660028cd6811f0ef404740d389a60ad2065c557032101b60f1830e80cb037c63b401da5ca32aa002c5fd000a062200dc2431ad5001611f80048023240ca3b4005800a32b4008819d000a0972008cc1b000b00140088c1f00360d4c67a85bd02e9006e0788011800a17a408d8815259a265c024801b092e18142de8d70800b452400e81312b0601940368353183e0044013800505921594ac7401186a60044c248cf3019633a2008c5170022006c09d406d81e2019609885fd00da036c0328367044d0196098801d00da019440a88eb13fa036cac196e52c3a61246a3406d869e007409885fd00ca01b46168367000901b6ac185fd06ce30cc0658c2880cb04c42fe836702f5007600e814b00ca01b4240884e80db00740a5819d00cb006c67b801b069e2054966899700ca0db472f40658b7205d200ec01d02b604c200ec00500ca00740bd80d301b2036c036822681b300446748837192d034e6158c2d1842034c60c4065800a17a40ab8131004e081c0bd885306a612740d9806d19d233ac5388cf309420bec2a984bf060a552444e962f0f9618044cc91d50ce61b9436a87df00ca036409c895712e21114090406d840e036c03697d48367081c0bd8353000a009c429801d0bd2055c6158c29183e30841c58553097e21a4aa481b3133256248ea8c1d0dca085c4838971088a07fa0bdc01b1a9633dc06d8c36826305ec09882a9033a32b2154c13104bb006c662417b983604c60988cf102964b9407881318296067400d8d6b0296205447488a701ba17a409884a70b260bca0a5cc1f0237012400d8c3681e3006c67b40e198a203846e040e781be039a069c5530235017611c8cf480a3042c0974045868a05ea00dd61d047e01740288011008a092c8a496cb003633fc65782a11a09014612f824b0bfa017400d89210551006e02297b30662092c2fe961f0036176c85791490c6a1fdc4e980ef127a028402880d3227e44940a583e90d2612e422d895121d6445c1de89c5217d017612580f104ba089c2dd805c84bb011434191490bf6009a078c24b0bfa03c412e82a9896e03bc153c0a1224903c628b80450662092c2fe961f0bb642bc8a489d301de24f4050912508b61fb4078912f238e156cbe98cc10c3233ca02ec005054e0aa4616813119d90116122824b00ba13f41a780450b7a24f405087ca862303843c641eb83d6) (ReplayFast.packedGroup 6 0x11ae86e8c1c889b113488c445b8192003a226d10b0a3a42ca225d01d05fe409a222d03d07864072221c443088a446c185910e888b0afc190910a888744648868315224d10ee81b903d0642409a051c0a308750f7e035873700490c1618283df0fb238e221dc44d085510de044933500d110be0c68681046a1b4c47e8903090e4f5a20ed2e90469106e13a8076883317dc9ba437186e22ac21e4c03b0c9a3bac00788b1085a0f2220ac4ad001d101ea3483ca87cb01a414a917887934d141e443e382da5d9a1f0c01507410f7e3ee830487bb17cc19884bf027e04f4293967287b74a94947875525590f6643b872700910f5e07a80f91fa10f562c186b287a704f488b43238ef60c8a1e8c9672c4d0f3e241888c877b1734738408d877a02321e6c3bd0d510f2e1de86ac83ff0ef40ff43c9877a46721e3c3bd0d61002e1ed800a878b0f7400543c387b2002a043c08700150f06249800a877f124400543b98ac6002a1dac4a500150ea61eb800a874f0f54005438987c2002a1a4c55d00150cc62aa800a86570f440054327879e002a190c3cd00150c7e1e5800a862b0f24005430b878e002a184c3c500150c0e1e1800a85ff0f0400542fb877e002a166c3e500150b1e1f1800a857f0f7c00542ad8d46002a14fc6a7001507ae18481ea815f15c4057428d8cf60d220d0c4ad03410a0e39984b083630f240d8423b87aa0c8210bc055042d08d6033831e844f198411341538bf6054a05dc0bb01b107261ac8234829347ccc22811a825319841a840e7804204a206ac0b104ee069202ac7f900aa16542bc83a92af608ec0e48b2b0c420354a29944b02921f3418a40e181ce0382109c2ad1985072610985950bf615e411d85d30392185a109c5950426052c00542138b2a17ec2bc823b0ba6084c30b423b94fe060206ac5952af20c0cabd83a90bf61fe406a85cd0c4e130ca2582be84030f4c005405580aa03620afd3f3098625fa02ac5fb0ff21b642bc823b00aa080430b40558ff215e411d805502960ea4abc82f505fe55ec2fd88590af212d42e7944b2dfa0b640c886bb1092315c11587bb290a1b74235815f0f4650aa128c251050642f414590f885070a3417d4251a15643a2124d509214508eeabc82f505fe15e43fc82d90322074c13c421d816255840d2409f813e556a107c7f30a1107ce3789562832b220c005407f8d3601fc0ca416ba0e205ac7e9904e83d327cc4868c4e833f56649c8419d85061ca4503411b8236106c00540018002224c4a3844926e905a633391a4827b0e9c00540f1827a0b441b8891d01e205a2069c0d3185905ce4ea82c682d703dc07a8fc4823b106408e800a824f01f486940cd882a033400540c7824e002a059c33502e502be2fb84c315c631cc273400b8712002c68f407b864a02d4ac3954b0b1e2b44482400b833a32d40058cfd07723274203807b1a7e09dc69e8c272c9e0914667407b984e0ee464e84072ef234cc007819d25ca34e4c2484af1a7a2b8ca62964f034a02b4667821d0e1634ecb5487b2801702bc203800b077232740078d33184e587cb1c8cce801702bc65a800b077232742038d33184e58e4667823b19ce5b9c1248d38801732d4057800b05ae067440c83b9193a101c69e94c5015a435c088832b02aa003c69f8d33184e05ac2e785f9017e29fc87f87f72c72343c0d28ccf00f6595c2f784bf0df2031c10788e5083a22d2005c3b9193a101c69e90d702220cac0ce80b31a1e0944166800b2d1202fc69f40b39a760ee464e8d3d1a66309cba1956b11c902be4d08d3d015e32d416682510656101c1dc8c9d21ae531419881111a76138c0f497310f5e002c059819f03e502ce1dc8c9d080e5314056819d196a34fc2fc80bf088e0c2c1c6880903a6577c1da8615064e5f02057c3b9193a101c057811121ae268469e40af996a343c1a5819d0b9a0cac059829f1a7e26840d29657015e23ac39089fd085e1eec16b857f109a143c288884904fa09fc245800f0d8a0dc43bb95ed28a910be69f950d1a750a7e0598cb5033a0ee464e92d70f8234f40c48d3e816706742e685f9017e111c059842f25ae2b8c2b884c31006012c3e1850d0a0a0a7c4ef80ef2b4a5bbc6258ed881671eec16b857f016510be05f832b280e1ebc12a866c884303bcb774407996a235c966840711ae4b3461384211a6a441cba18d0e8843309cb50823f19cd101e65a8d3f30c2309a169c2d31002260442543b9833a05fc1c48d1e875f0d0c516873d11750e261c483af077234f21d8c36104990e261d883890e9e0d841f4c36704990ec61c48ce707620ee642e8cb4876334e4a33800f148e34f21d7c38919cd0e3e1788c308713309c65a82f107110e2e5158180871308e4667438587124a8c1c292ae87130e2440d882725350e26952881d25250e16410929882d705ac0ce43798afe14421b8c59b30b50dbe2fb8b4686db3f2c28f8fc286776124511432781be312a102c205064d0a1e19d966e840b0814aa4956703010816383800e83e707cc6bc41c98ed207220a4c5d30d3a057436c85f910b20a1cac095832a921e9425a844b08b616d43f6810b00ee133c0a4820486cf587c0074365873e273c1ce434d833207e447989b90cd10d264da90d0866712fc4f289eb2a5a0502180c851060107a619581e886633a3c43a432f80f2))))) (q (q (q (ReplayFast.packedGroup 6 0x17e400780a106ba025c1a08cb1030205740178cab0672079c064837b05e61e1c1c6817a805f007443b80451982088c65980b5009200c4050835d0716330c04b834119620604377802f13da24ccb138b31233e0dac65c8caf0f122d6a017c01d196602d4024800f044600c4050835d0716330c37780b110ee01146608c1b012e0bac0c082ed063a214448489c313c203d408f875b0d3e00bc2f5847701b632e204bc01d0302306c00e8cb3016a0124007822310ee0114660803101420d741c58cc309320c740f68369197224cc4e1811f0d3e00ba018c01d196602d443b8045009233040728031195a0fa46618cb30686088c00784ab030207b465c8393075e32ac06496852ca2119c0888caf0dca09ca018c01d196602d40248c1b0932007411180e506ba0e2c6618c1b196602c4084818110ee0114660869f0446003c0178cb92c4e12fc2e1855707a227b446280fd01f600241e4402f895615f41c9802f0822046c03a80970a5200c488880a701550426007801d044603941ae838b1986306c6598877008a3304058811f0212272449b89c71152306c65985571972060407d836b015a0b1410f411f803a088c1ae838b198632cc05a80490ebe1bbc11c8caa821312ac4e089c725a622a4b138cb90afa49dc88c894d01fa020c35c40e5803a306c65980b510ee01140248cc101620a7c1da810902321c84072875c823355bc1114109983600740588cad076a4acc39580e5937e4d4c0ca40b5844617e460d8877008a330400784af164e32b419d80ef0686330c0f680a1197244940fa83c0803b092c06c8049003a03942f5823f016a1c84223849e816b0124050811f01de05fc08c80b50211047e0bf8c1b1832307c395834f0316244405a801a823312644f392b101be324a05ac277016a30d200ec0d9009205fc08c8bff003a307208cc0d9009205fc007801b008a111c05f80d517fe1a4460e8cab19b6126406f95df224a12ac30a813d06920ecc93440b5893205fc13b8447194e330c39080b51121039606a8c2d00364b9465d40cb847e0282057d2e5186501ee3bd97a28093012466c8cbf00f60e3c694404986ce32fc02480af00f634a46b4831d186261849668aa6815f01ec69481b3001e006c02281b91ace587c66c91071a2e0b0c1388cf106ba054cbdb813b0e820b04515826d050234141278ca4809332fc03d8d590092006c02281b91ace02bc68b88e3052e0aa46a740af801e06cc03d81b92c3e33642fc835b004a28ac05d8721194a3414517826305c233c2024c877197e01ec694804918620bc411c8cd880f702bc0d9817f194a32fc6188bff30c2336447280b511b253146b495670dca01ec11f8cf0815f06cc0bf8ca5003609dc6b485cb10a202fc3e884470e42003c61880451ace17e40578d5902aa2a9465f8bff023e17bc66c8805167e593c67888d711b60e34966935312f225cc07286472cbe05dc1748139032a1acc2be85511a9e12fc0a08793019614943bc8423084a046419640af831206cc0bf8ca510ee02bc6188185197e044466c81ef02c902be0578d4f031206cc0bf8ca50b8a30c465f8bff19b2561c0f7c8d7259a0394aed41898036441c08fc1b3186209dc0bf8ca517fe047c66c40af836617dc00785cf0ae25d5c26192d714124db40c480af003601140f784470ad61ebc30b8c3100960e34ad28459084106260d98571001e130c9b685f70b9e185c224845921ea0602057c00f036602bc0d9817f194a35a40c48cbe823f02d408f41ef83664b5c2b8800f2eae17dc0f7862710fa4e44057822083df130c00781b30ae2282496b80af277906e665f8d691a520d1418e8a971861061611c801b07b21d240778125814244ea072ccbf01be30c2022c01b0047036413d8239004605fc13d81310d8a003c31082172ade2c9c0f780550db205342e780d501ca01142bf837517620e64285837903ae617c2638233045e08a40b6812501020612072c0e5186101160dc8d17197e01146a741b9876a05340dc91ad236a469c30a8321236106e609e81e3046608bc0eb83d3240a487c06f828b196103966129183183630d450d8c1c808b037c1ee4023830209ec09880230afe0dcc5d8402380aa003c02280d5090a188436c8023066230ac65c8cd31a2632842f7813f01be02d40dc402386c2015400780d504f604ec3e881310d8a07bc36c80e500460b5cb5940e58c2a011613d813b0fa2003c59381ef0bf21b642e780550d3a1ecc2a881f1047e0112011c32501ca265465c8cc3004632ba072c34b027e0392192cc991a26346c0118cf881cb595486488e51856334c65096831aa501160228d251a1a32cc5bd8d22808b039402241f19a2e32fc6ac8b7b1a9d011668d8cc3008a35745b68d5281cb0c940a881f119aa039466541f1881207c450d4325995632c4649834107cd07c60f88ca284f7003c02a80d50c4203bc050821707a5078e813926324da18541669268816f160cb1e401b998a02dc66f801b1a5e003cb0f8d710be609ec61b40b7803634bc1788c368037003c1228cdf198a006c6b8984908f235aa00dc01b198a17cc67b824519be078c0bf8ca90b9630dc05b95868037091466f8cc5186e0c9400d447d853e4a0a23ccc37064b078c0bf8ca9064a126406f80b50c365b0c5458d7105d6230cb62956688df32cc65590dd1989) (ReplayFast.packedGroup 6 0x17dc06c43918ae203621c7c57f01b10e362be80d8871715e406c437f8aee03621bdc5cd01b10de62c180d886ef17e406c4375895e03621b9c4ab01b10dae30b80d886d3184c06c43678c2203621b1c60d01b10d2e2e980d88687173c06c427b84f603621a0c60b01b10cee3ec8228867327746b6432d86ba08ba192c0d90b9e1a2462b86090e8d0c461888325205e0e9c81d4325878a0ea494043138c520e82188d25120360b1c92240518b6a13d4028417582ea4e4a186c71f029a1c248c19190861301d486943058c2a0362063c417018d0bb693d96de85d3036408e8485012d0b8643680d885af464c28e921e858b019436842c192d60f32154c01520cd0a5e8219289063e49ba148c8012c0502ae17d831f062a4874807922b27da505c055408f9162023a0f5d1c303d505fe0bf80d8850b0f041b1419d833a2812141d29924e60c84951428183d244f213dc26d04e6144c1e2929284e70b34005925284db111481b426784ba0c34368426387120c2c100901084bb01949934189831209747bc82cd1cfd09761c482bf1d0d06260c48e8280630504018425983fe25ac1e5424fa34e147c93a41fb845e01941ae932703f6221a124c341146108be0328ab483e307c44f9409181221c6a114c5ed068e4b04a9e41459986330465c81451965088609e9264843f08bc926821f206d080e03c80cc83f71a24a2586d0836f57f4393931a835f112402b85072ffd06562e7894e823312349144065832a019433086c701b204640e693790061046603281d9032a1b0c36386c50cc6479c330865f0c52191c923920930aa011c0cd88ef25ce04640db81af28960844a0e9263290e26f405a41afaade4a2c077823522490466973865f251a1974944866323ce0634314864722fe4a2c34086d3046a0ddc8928775279a4a3c931986713a101960ed81c700c9024e117822080cb1b1c3b78661023201940ec86c50d8e1dbc32e865f228e198c3309845292e0eb4049824901461c24c0d8203035e002c26e900f105632120d7d201243a20ac1458c788147411c00592588127197c0ec86c70ede1984a4b80650cc61854926903724524a648f691b10076519447895b080cb198436186c700ca024c25c80a326f2046611782228147401c900800b0145024e36186c7097201943308629039a521c04980a38c2a4832049d20105fe4812043cfd92256002c88240658c521b1c05193cd0d8a1b0c032917f0972197432f9147031e12d421681d90cc6198432380870126076c08c900f208a407480090270da6011ca3288ef11ee4b9c0fd92f904525072049c1db208d021e04180870232024c92c830924e5024e0308647035e48748ed923d28ca23bc97380932832496c14289d0835f01840c7830924e2487c8f286810da6519447788f725ce0ddc97c81af04530e443c7828281471b1436386c300ca45fc25c865d0cbe076433186610c8e076c006824f01463f7c87d910921aa44f4030800b0612099c897911728c208a2051c6630cc2197c12c808701e609743318661014648748ed9257083a5192051c0670cc618ac005830904c6028ca328267111e23bca30828525ce274411a92ac81473c3c8f2906b23da6114051860e84c718549144259a01e4114823901d200208d40238432849f093c12c9045208e410c80e9001008e10ba12cc08704b2097692c861500164a6212cc61504b220ac005921c84b347b494b842f2529093e7ef90fb2f86442489e8309103e445c114c9bd227d07be1bf918480cb019436181d90d8e076c25c86150cc207ba0f8c311124e4c1c06f8cb883df4874807800b245101960ed81f10d861b1c25c861503de197432f914703b219843628229308a525c1d6910700ca093c14591b0849f093cbe180df1b9e5bc465c406589720eb4124828b049e5f0c1dc80651971093e6e68e3b052638a2124d19b00163fda114c6c30d8e076c3308229045f112c193800b247908a625c82238c2a08862ac8513043f0c2493441f18d861b1c72b9613111a08cca2541ef8d86111c11f944a83cf1a141f24011852a00420f1c1e3247e404c193923483c7078c005830924b9078e80f82ff205106e629b94f0836f00ac09d944a832b1b0c0ca804883670ea482141958d8e0efa0c5c3510a0e03f631480fd003e4e420c4cf77058e3e1a0bdc18902f60ea41d3900c8313486480583c5244505ee80482c7243505de8d483a9233100463f586850022276a05dc35b01750596945904525420c7cc22927082ab0cdc18996b915ee1c1c2f8829082a753c4a489003262105060a082fb063e40720a0d027075248f209cd49129e2427a08fd3350cfd0466821926f06124952088c11124960b349274111878a002c9484109860a1e0a07ec62b073210aa07dc259192a1bc412e40e5879e222a06dd293058e49f205ac0b5249a49f41d49036816b02d49238389203902d6100800b206102ae0ea827e814f20040db40978876078c193832b252500c692390310612498a017c877008a00746598cc1183602d4024802f053e0ed401887210eba272449b80971986003cb0f8cab10ee0114660973506d60cfc16280bb195d025e3ae89c9126e270496989071966589c65c80971956264c5988c93195e523c056889f2e69025e6598249081900c60188119014100be01880d7003a32cc43b80450446)) (q (ReplayFast.packedGroup 6 0xde40118188841f0e2c1374039a35a0e9c8da4023801e0c141078379071e00e410d81ab234a18a4315866704821dc4011874c843700e41c7821b234a199c1828045009221dc990826a843700e4182820f06f206aa029c68926fd00e61bc838f2ffe014ca0b81cb007216ac21382a305ee470201cc30506f20e3cbff805306ce11a4a0b86610682072c1c5818100725a1487a80190ed6216a107c38b071e0de41f041fb84c6469a0e5c38b003906e61c8811b06e60e4413641b38e4e1cac6c8419f83d2067489d418b87320dfc1b541898312067c17d83a724d90626923818b250505de0c48177078a0b1c8cb41af89ae006a0d5c1af077a06ac18f903c835f4a0c931832b206106ae18a83bc833f491c91e831524a5062e181926282a70e541e440178252005c0a99025205a0c5481c415382a60b1c18f926a82a749fc195926082530c1400b904324de0c9c94a4111803601140fd40fd86c600ce0d78128802f005c82180fd001600ca07ec1b3251100ce1829294802f003c00b803301fa49540889379241e3eb40a99351137a46cc955829500d223f447f916d11a6062c28b83990a560e44a21845f128e459484791ef1be200d4323862903364e4412f80768317054c4de92ab26f2483c9a891b300d2240445b830524fe0f8435785012262459407b950a82a74de490783431f5a4a441c4927f0892067c95581532006087428f91b282a71a147d68517073216d429c91b3052a01a447f88d3131e510c31c9165290a4a72088d255001e005c0198fad308a4e8400a97ff08321124206410187160e6410784270d8a08aa019cf9b1e96198401940fd802e406481c86610d1a03f4b00839e81fb0d0c3308e8b1f5a61149d08399002a0e841c8841908920daa00bcfad01fa40647458111206a0afc8168101208252147f38017068611240cf9379255640140c58517073216d429c89f91fe9005e3358167073e005c00a8a7903961202080c111206a0afc8168e8b1f5a054c955809d813a067c34b94f102024e4400a8364833f0d0c22481b882a7044481a82bf205a3a2c7d6877502a60d0c2249379200a062c28b83990b6a14e408f8ff483170874801851f1fe9054e0889035104e3a2c7d688931ffa296426880431fce29e41cc8100822304441c88a5902220e444a38ffd0c9e14cc7fa8531255614ac1c583990a2e3a2c7d6845f1f924de401f900500d223f48b6819b04be047c820940f033d047e40d832c82230c1481686af1fae524423a903e81fb03f40884101831634c207ec2c7059a040493c80fd2776482c80194f114f21abc8d792ab08b244a4034811f211103f616682c7020249e47c58fad0732054c1bd84c30b6a112407e840a82a729649bc920b024242241cc85171f163eb41a184490b6a14dc29c92ab235e0a5403488ff1202234c45b94430cfe4584894805706264f32080c2c7060a054c28b83910a6214cc4a392ab2356479cc1b937900be193c903829500d223f447f916d11a6066ca21814304be457408081aa82a70c149dd920707c20e3c27f92870d5e4d444de9491223a46ac955928504360a5440d8cf302a634621f0d395076618a41f04111858e1a7c0888305248512861d281db22b6128402693bf08e64292251c31522bd12862508315074e453a250d15705f6454a154c2a90e890ef693682c7204d0e761ce927d206e0c7c934421599b6330410a8cf2873b0e741c4832724c50e76813830b20610d4620c86ae865b1dd40f342738d120b12136c26d04e64a4c1e2924c855300ac09d945284c7466c17d91ac83133fc47f683a71fe505f60be82a9274105f60be8a79001a130c1cc837b031216d407e839f06a200541de417d87e20e6c0be839d0c52580408e420187320dec0254195840206520f1c1e304c6078c196901505f6408224ec7d900350cb60f1831f075248da098c37702620cb2249d2d3233d019e0339460850b17cc14244918b3a0daa104d22b229a082490e420184020afc248420189260c2c10092388927124c9204497878649b217fc30305fe4a4a24ac32124a5124e17f925e8923065419083c32469068e0d1806503bd123e0ff91d92eb90ef61bd83bd0312005c279448d98f24b9471b448b877e0f04618416182c24622244c399058a09742a242498492311a243c2c504ba23b2241d053224203e47ed4481873213da0cac195247e48dc18a9248832b065492e830324ed065617d83a724c903660ca80d888ff4d2c06c4479a28e0362049c09301b1088e11180d887ab0f5406c4477b0ba03621b8c37101b10f7e1ef80d8816f02dc06c43bd877a036204bc09701b1106620c80d881e303c406c407f80fe0362014c02901b1112e9a680d880d701ac06c44478d66036206ac0d501b10d961b280d886df0dbc06c415b82b60362222c7b301b1085e10b80d8829f053c06c42f385e60362219ca2b01b1069e0d380d88297052c06c41318262036209dc13b01b110be31280d8805700ac06c442b8a060362212ca3b01b10e0e1c180d883eb07d406c4423a9820362210cac701b1107659380d8882f2cac06c440d95c60362204c64501b102fe05f80d887d31d9406c43e7a80603621f2ce2101b10f765ab80d887b3614406c43d3ac7a03621e8d63f01b10f3eab380d887974eac06c43c9a796036213bc27701b10eb69ad80d88733) (q (ReplayFast.packedGroup 6 0x64461841af893206ba0d1c0b1309206920d0c3e906d5065615b93b905ce07aa0c8c0d307b5062e1b9834303150636a7889bd07320daa0c1c02307a505f620981e2814f0d541c081c7014d05c628f811e82d71994191407b88f211fc03d4155849e49a20a9c25d04e600aa0a8c68d0589052e0d984f0829308249144133803e008c07281490d960652087c5c30f265fe2078c4b501cb0dd400740e18722080206ec11b02fa047206cd845043d0356261848903710316a4b821e81031b840c5406d83423302035c6cd00da0dfc040806b0dca0ddc0fa841d003e003c382870b0e0e0f7c06a80ef005e0284183815711ca4b34969892f018a0364b8c8133233e0ce206cccdb1a3233cc1808d6c818b05440628cdb2c7634aa062c15103220314b1d8132818b038466e40c3904a30741248c25016709c460f409588ba0e8a040c00f003a0dfc20b406b8d9a107420a806d01ca025407780c300d605ac202824280d7030c20a8771083a03bc04a80e500da0dfc06a824b0e6e0ddc0fa801f001e0d0c06c81550792054c0c083eb080a01ac0a6830d049202cc040824703823074611813f20ba463c0fc916e818702541258377003e030c41283df02a6003a061c4150ee21074077809500da0dfc06a824b0e761cdc390801f001e0284017834308d2054c0c0806b045605343808255066a091c0c180dd03422214b7b40b788ca03d407b8fcc812b02dc20a824b083a03c43b895dd01ca01b41bf873b0e6e1c841bb81f5003e0d2caa480ef288205c40a580c3012a18b4035814d018a0954b448279038202841288c2301bb03540178ce301ba332a062c0ef0e020c3413090fa812b025420e80ef003e1054115843d26c201f40ef81a32f8a028487d90bf227a429c89a941121d5030e06280c302e255248698529021e08ac21e839503a219c4155871e821f18b4266825b00d6043a0a5c41d01de0ddc42c8923302e16d43c084cf07a2108c8bb8785067e09f4380830d03e243ea078c45b016d03960729549016d039620a8771083a03bc0a582bd00da0dfc06a824b0e420ddc0fa801f001e0284017818127ce05c406491c9031a0b740a680e5110a06840c890bd027e03c468d41a199b628bc67941918fba098c611418d90b20a6c1e8414b882a01b412587710e6e107400f81c303ae02dc077800f06960dfc06c83c907d60e5403582dd029a020405940f19a1a20bc68940e1999a20bc66940b784960602036c417001d007e0a5824b003e00f60b18180803f007c0c082af001d007e00f803d040a1b2416a8291034a008c42587ff0fa210bc20a806d048e09041af87710e42011495f821280db1b2401184150dc2062c143403d816e007c36482050046105401e834b0316003c0d0806d05aa25ea05cc07f26ce01f415d406d80460d2c1b5859105a203c442589270fa20114666806d19c902de05b80b9187502de00f800f0036081461a80b70bc2081401481a50d92105407087210ee21b941af9803081224c43c4849281c303842e18c2a81c30d1c9f882e4817305fc61240438dc20daa00fc01f186e00f400f8415069608140c581a518465ba460d403d801e00a400e8180803f09043648205082a007c204803d0cd6010c0a68029081a02e43e6824727f657143b840b980460642021c4150046007c077836f0046105400f8409007a19ac10281a50d9206ec0eb811d26ba20643a7824b039e0b6405c83c7008626cc8f383d7116e003c27487cd0c6a4fec9b3877100ee59c482b906520c211b413740b98172038428f903324ee03dc89340e181c244ca05ccff3216e03dc8d44043840a069401186c9082a06ec00f803d03ae04749ae84090cd620643a7864f078e26bc00784e90f9a18d43b993fb26ce1dc403b96710086086c28f8045014202e439990ba808706340118045014210d4895403d882a008c51b81ba803f007c014800e803f4ff420a86c90ee2092c011858d007a08140d281bb106a1f4440c814d01de03840eb811d122e205c9b3863b0ee6007c010805b02b2120c15184e905b2073c8768043223242cc8f381f72141010e17b804307ae4132021c659008613848958fd520a2528c89342f79f9e03e482542a3848e1c720ddc6c9040a008c40c84150e9e212c9ef87d105ee062c0d293d527fa225c48b86970496053407781d10572038422682a305f606ec88790db0c9e0a320ddc51d03750bee879851d21dd0a8e85884712175038615180e085ef0d0c00742a3854611ea172c6c9063a105443288670f121b942178771057a1c84172428f851e49a424b923c851f0bfc14742a3a57e249a147c4952499092665c8c5118920924627426f86da3f1a10dc21b0f8e03d407c8fdc843741b47e5909120b641a4845867b08da193c20341cb804601348c282b103960dc400e41cb8562008c02681cb277e1b2c221820f848202820e5c48b009a008c8c283710046048c05841778cee1aac93d806880470c14011884306f20e2c1c78177041e072c9419031078a0f8492341cb83960f840bd41cb87520e9c81e417ba03a0b1c9294177860a008c421837903ae06aa011c30507160de40bb98450046076c018417780460de410d80cd26a20de41c58023043603349dd81df001e0e3c5a281cb02ee03349dd817b29e20c4415b828f230632c4131cccb05e2343210dc38b04de) (ReplayFast.packedGroup 6 0x132c1659049201e2064033868504be269c0978fe8806f002c06c80e5043e054428b8e9510321a34006801301461374103898325ce12d49bc83430202401c29b806920910046072866120ce115c1e5801102a2121c12e815504390046bff84d10cc20f2c8338457001a004c40c80071ee211dc10e81551062022c93981c703a60d8c90291e5006645a40d64007a0ce19841e597ff08ae11241ff869f01ca121400683f326be611410b839902be130c20c837d01162004b778f2713c60a2c618872118f61f54623400381ca12d4072821f02a220641f991090026407402f868d1ea600341a19379308a480428b81010a6e496c0088069052a23fc48088d3116e050c003867f00060d4c142808880273c347858013235a03940078373006e46d401c91a70d1a4e8c0a883b7308a00540118ff7073204049ba91b100165ffc8cd4039802646b4007837300723fdc1938208807300dc0ed91b4806f004c8d68209002646b4007837307860c84166919b234e0ac47fb4013801e004c8cd8485006e00e4330804f234e0c2c18f91b11fee008ca0b91a5039a4fb48a1840d231646ec0d181dd03aa09748c9826722ea09fc8de82650dcd013e01c80370026466c2428047a742611400a840d2ffd00e601b8013233646d416383151fee52248d340378026466c0c580371fee38148d3847300c500de216818b0026466c1c98037088e00e402391b506ee16941a18485010604749b0918b00c2013c82f8469006a023445788b325ce25a48f081ff0e561d3cb0591b8809f19ec0418013233600dc8d89671009e46dc8a186490eae101c2364047890a004c8cd8037008e46e40288ff7012a0472028c013233638148d395df00a1011e009919b006e11d485f8013233603bc11682112316011c7fb8e0508e2469a023d1b52362121404180f92f8e047482f804f228500e6009919b07da469c01c801323360e4c1138ff7008e03dcaef90be808f004c8cd8037088e0ddc029818b07da469c8d88343043a146c8de939d08f246ec24296a90726011c36791c2808f0ddc00f88110e1200740dc4013808e004c1c38485075207ec1db8ff6808f004c02383f7234e11c48dc800f070e121423990bf0ece08cc1924047808e3fdc007818b085a004c1c38485088e05f403f894d231642fc07b871303a645d2023c00f00260e1c242840f07f6111c1f391a706ee014c01cc4712371004e0078485007246d41c38013008e417c22580f901ea16942148ff7217e111c0e883f900de03b48ba91a7045a06c48c540478026126406640418316046c18484108027004c02380cc8027121401c818b085a46d41c3905f08ce112c020906304761694214893b127e1d5422388bf237257ac1c6918b031e024402d80d3217e026c05e80130216058cbb391428217045461540d380de080a048d0d3234e11cc8f590be808f46d43aa91b90eae46dc3a7848500720834048818b008e609c86991e3234e014623990be808f46d43ab91b70e9e1d548dc820d0122114c242803903160d0c21686d70c9a0e1c7858f0d0c7a034c38b97532e420ad48dd9175008e5d744a288a12b3e066c8a1825f264259bc1bb805081a712148da8757236e1d3c3aa91b9041a024436b870d2b0205acbb490bf08e6469c34982a90a79033600780cd01a6121401c842d091e07448ba40d3890a00e48da8ff7001e00ec216917d23b207fa066c485007246d41c3800f085a062c0698ff7019a00ec07b90bf065e46e433a818681a7121401c800f031646d4326838701a646c422384110b1a59bc03f8309237a19cc0ba918b2372208485f823524f60f32069c48500720fe48d3847108e646e485f806f23c5024604880d0812b03dc19790be806f10147fb83eb234e0ff48d6803701ee018e85f84712bbe46e201bc00f072a0fac202840307fa0e5c2168ff701a6450c01b8341234e018c8da91ad071a3c2c786810b012a46dc3ab81ff12da22e4046410b87d6469c1fe91ad08e642fc23891b9021608ccbcd410b8b56100c8da83eb234e19e4007842d07fa46b423891b906820d9c1c6837f1e161e0426791bd0c6a18ec8bb82a923761d3c325881b058207fa069c3fd235a0fac8d38403236a0e3402b80d3025a03e407b905f273242fa069c05706820ff48d6838d1e163c3406980f920be05b42ba40d3885a0fac8d38403236a19e41fe91ad071a0dfc2388473237242fc06991b70c921d5c12c40d380ae0d041b380231e163c34227845d00a2042cc0a833504a61e0407791bd02760724069412d82b60e8c8ba866727621d5c8db404f840a013c0b6869f023646c47fb91ad058e003c0c5839308c25d9c0969369236e434c32191bd0eae1dc44108d668257111c007404f9fee46b4163837f009e4d848c5404fa35a0b1c1f5919b00760e341bf804f0d3e3c2c786867b06ce0d040b683e30256605421685b5030e434c2d6826a840b3fdc10282cd04130c148d8420586e6003a100c5230a3646c20f8c07d276d00668bb866b0b6a13dc00c41eb83e207ac190832b1d0507c67c38e87064e3d820f5cf5d059a39ea0f1d28924de0c5494f41df83120c1414740e7804e069407389a12ecd073e1bd81a5043a0bf405883e50349070600781a3827a068a055c0ab244d06ee91380ab243d044ec04811283730604a2083350df506ce1778c1a8323)))) (q (q (ReplayFast.packedGroup 6 0x6407294d523e64de442585170292012414f801701ca012400c8013056e00ac00d8d190e4e0a2c909401983ae000200bc0150022062400783430002005400980750132512422584670b4a06348f99379290e52041b5840d0c6a18a44c3802300360084125870703ae1f144c680ff002e1c0400c40218092122c6c040198782489a00bc825184647f414a9232802b00040eb8001009a026403982b1002a004c00c80170a2e103411392eb004200a425092112b7248aa014c013062a128c91395b9241100868ac921f240a49cca08926c802f0064000804d277e0ac4019801500260ae400b802327da162413f84d10042457c0cb928c8043122c0e083c122b2487c1328c20802f000402693bf0562005400980070246005c107848a8033003ca428001009a02640398021277e0ac40198015005200c400c840d06e205a4af283e3025e008c0f1847902fe4bc43cf81bb104a122cb49912501be041a00cc001009a0264158801501ce0064011946e8063000402682b101320054a0b83710032039a014c001009a4efc1589485013201cc01980150052505c11386b706e2033c0e781c1006249ca014c001277e1d3c04c80730042004c1258241006e07042068371005204bc055879f104a0f041534037a3ca487c902926d24e6193c414828c8067074400040198916048a00ac00f0002013404c807300b600849df82b1060a10040728013085a1164008801908ee0f741d092eb009200cc01b8015226900de19082ad20fa48148f2926f03320d34477927125ce57c4a254015a1264a7c8fa8015013600fc0cc81f92bca23cc0b188bf018100ce94a9269241a42348f6819911de075c97389ab2451006600e8013060a0004158804d08020da410e801108920d8c04c807301ca003402481d103ae06040ae8019050600c4934920d252648a408c829f028d00c600983310692147416b92050512479200bd12f0a3a445a008c1db0003000418280010026004434f81ab002e00cc81883a7203a1a7c0d580230062162428b853120924de49c89007281e047c823403380260f141639247137a4a3c01995ff251900ce16380310046162428b9379023e4822018c40d0765005e008869f0356000400680130ce61a4c34d8697005600c41e282c7248e3e0c9459209251e005c0c7928d00d2006c3258775103623f40bb8723087100c634f81ab0d2e1a6c349800d20623a54822900720920e9c3aa901d002e411c325881b02ed005e3148635004613fcacc87c50b120e6c164847f089e14ba008c011207a40c400080230026003c00b82c50062409c0239379274261144de93cd200e016c28b840d20923f7c14a806908ea23fc82288d30ec2050c233810307c63fa2018c011207a0004011800f002e0b1474a9031001a0e940e08141073210340b986610066251cc04829700f6091c8008fcd03f24d3c66d8cdd19a61e4c8234017a0621a24346865080230004006801300223e0c9418017282e457c007804724c600c494780330d1e4f449044033808e008c4cf81c1073210340b981130a9d00c60068f83001e011c931866100461a2c12e81c1073210340b9852d08be251c944807b210a091c8f381f9269e336c66e8cd30f264a3200bc0010026491c018803b0d1a4de4c2289bd279a482428b928f224a0a54034801711fe037c21f401780be10da008c0010022005c011803102a21a341d493cd221211d43b39256802f0004009848b063e011c1e0876724e2505c8ac81c7240a1a040ec950b243e22bc973941e8023003c1d4817b0356000400980110d5e524489a847502c900467d181ab001a0e6420685310a56117c4a392a508ba424c8fa93790022005a000c00100070e7405a8003006600dc9418389207900de16682bf206100ce1ce80b50006036c81b4003b08a0e64206836b06860fc2000c00d0026000413680031f2a40dc949832b24d200cc94d80f10892115c22c937902524234906806911fa24048b688b7033219fc8f6912f06a20f72019d037065649a47ca803280070004001803708760b34193926c806f002c1368033801a027200ad2a323ea07dc8b3400b9d2a0b347d14003800209b4009800b0a3e001c1cc854b27e60f743a581210252000c975801526f25204019903d200e0c3c324882102ed00ce16691f521260046908865503f220ea001c00b0a3e0e14001400ba0920b349524003a6f2000c1669211065a4a8a001d03d208e05c4803400180060e9410f83ff00260394000800b000e080494d825d1062022c40c929901d240dc8468035111e0a2c01b400b8d3e039424284870a961f4402288790091000600183a5043e03940068013064e147474a80070732121c2a58477107220c482380331fd200040fb8268800f0074058400381ca004c00180070016087c02b805922b2479401c801d01620554008825c8073004c243854b002320c40fb92728017000c00a93a2800f000c00a93a324d1000e0019269308a004c0728151000e20641f9912f0a2e0e64005883f106248a494d854927e6132c9bc920d00ce1a1412f89a7025e458a005c51701ca054494c800b2536022c0088037838e4832008d037249a00ec072815110320412005d29901ca054440c877526f2079c90640038022000c00580d90732145c10f83f31fbe03940a88013006e20fc418854927e6) (ReplayFast.packedGroup 6 0x1b2c000803b10964f4c14740058006008c002812b001500160018023000a001c1bd844501ca08fc0778015029a01542618749001e111c4d280490142127c04384491da50056001802302560002003c003000a008c00e800f0686111c1b5800127b6269401697ff25d60b6a002c00300460074400884b10921b140078029088e029c169815f0efa1f32001c399003a000c12080a1000e005400b95db259a24bc00180e5000a003c69581810b2204da00bc015073202c43ec8016800700540038005003200cc1bb8399000a00644088015000e000c058803f0fb2037c4129232807f006400a8007000a0e6405896e909190086057804880330064050803f0042001c00a8353000600142f0962513fa23ac0bc8135036a011a00cc03f0031011e1cc8377032900fe0038015000600141cc80b106ee1f443ec803f00fe0adc09a832904ae0acc1ac819d03d2027a01fc047007e04d400a80072d5e00541cc80b10fb2001c002837701be1532023c0210682445c01083990162146c897403f802a0e6405887d90fa20084001800506ee55d43a4819d03d200fc2919112807f0ddc3a4819d03d242ea010c0ef045a0084001839904320adc06b8007002a0014058837701d65002019c39906ee5004a798727021100863e880d70033005400bd401000d00561bb801a800f0ddc00d81811836001c1cc80b1196654fc4ff8937068e0054072800f0b2207f200accb3002a001c1cc80b106ee0cec0c297fc802b55243728347265632fa003c0051981000e0c08003000a0e64003858906c60e640288016800f0ddc00a800500320d8c1a0800700060e640eb81d9038628dc08e93b52c1600cc01f82dd00420f6417a82f90416093415a946b046d00861cc837700ae4ebc03b812f26d2233c0108385033d00fe0ec839906ee169c16784211022064401f80ef046201e40524033a9fa108438f401986c60d040038003000a0e64ac081d7003228dcb3887ed04ea106cacc93668033076408e401586c60d040018015148e110451b401586c60d040038003057a00141cc80b106ee075c51b8241048e59c40778019059e1c7c01f8c250066316c38492e30029006607783630006001401f80c2802b09041404007800e0d041b19549002a1b343b881d70a7e047200ac36306820e640a682a500060af400282cf0e3e075c0ec811d070a049c1358c311bc2064c7204007801e0dcc2cc85a508d203242318005073202c41bb83412a92001c009801b00920eac218831d135a08a40d7927c800f000c002839906ee1b34120877127f61c84bf0831b070a01b2001c1810b4a168c001834106c629dc007400386c6000c1a0839923e602c40ee81ef000d000e1a0836303b2046c001800f07260062001c00f0732053414e8299054a005402383410005011e1cc868d0171000e1708363000500561cc800f0682011c1c990030029011e1cc85990b4614340f880c6802b0d8c08e400586c6008c1cc8599000a007c36581330016072c023400580460e640588005002a233ca618053000f04740038122802b001401183990162013c00a80538d9e0002027c00506ee01240c2846f009e1b3c1cc802300a307bc001404f873205341bb801b0046014c08e807105aa0434b58400586ee06140c0800f073201440028053009e0532028c399119e5eec03c939328d65aa415a814f0fd900160118181001e0144029975b00fe0ddc00d8049030a11bc1a983990162178421896e9000a0164390960b10fe55244ff816f07550166011811b009209ac31f81592c8600fc611405380920ddc00d87490e4e0492028c3990d9e6112027c3bb024e218a012c377004a577c89a404d80461622023c84b031a047200ac11d002a048a01fc03f016e119407c8fde808303943b8403f816e415201dc00b00460fc40b3884c806731b46298c7d04e23072005c1d90016008c01981d7023900ce01181d9001600cc01cc28f037e0002019c4850016076401180968017002c80180008017002c01c8033056201d4a24844b001d00e61cc800b0046124201bcd2d0dde3332005c1d703b2008c072800b096900ce0ec8023006600dc005c39906860dac006800104f614e422485b500163e5201bc4b501b900ce01180e5000500c60009497012500b6011827b018a0002014c1a7001d00861ac88f4800f00141b8801303ae00c40148021005a001a010c1c5004100c6002801524d203bc1198471252d005600280cf000a0dc40008411002a071401081d7005100860008013105a001c28e92050042193c0e891e480530dc416b8006802b00140099293226a49b428e8c2d0162069400780f5079e1184849400580020014008c18b001d001600083f507de0fec009801d000e005428f8029001e111c0c0858d0b4a00441d6816d24b600148b54029802a001c009851f00020fd41f783fb005216349524029802a001c009851f00020fd41f783fb105a16340eb9232802b00041fa83ef07f6163400a40218cf60a2c17693e0802b00041fd929307de493432683f524fa001c009929b001e010494b802b26c21d5400d920d0fb205da008d2930a3e4a92000c0190022005c00a8001002600849159253060a0a3c949807503a2513c8fa916702060994a2c808511ee5082010c011002e00540008305051e01d4a278001002e0054008828f1726)) (q (ReplayFast.packedGroup 6 0xc0234007847e03ba001c001001e009400e8051000616cc0048cb9000e5d5c1c9837307061b940b04007800a00642d7800f004a007414f807b01c2001c22c8f78800700040018cb9001300140078343004a0074024818b08b20ee4016802a8007003c0398019003a130c007834301c2001c22880028003002401e80008013004400e4001804a008c00780170012004c64d80bf003a000429a800c802f007c002802500a2002414f806311d2270c3ae8013004201b2004c0130012005c009800f007e326a004c013192e00941a780510be60a8430c806b2e22016c004803503ca030445e808e80430014012801300a617cc01092d100d20b8c18b82c32e2236146c380bb1b1d008e02c801a803f004c00bc06f04723252009c0390022008c013817f002600640028025004e0d6c00b804d0075005e1ad8433001e00940bf803106e6005c11c80c905e6013a00bc005004a011469687930b8621442ab800f02ae007c6668037002e02b401940238032001400880270072008c1ad8025001e010400640238022009c0bf8013829a004c09f800f1a1a01bc0108ccb2c3e346a008c02500720044011404f800a00640228d2d0f26014402980ef19ca448402a80670f8900c602985f300424b4401882e32e220172011c023001d011669180211aa500e600d8059004900ce02f805b11860bac16f976a80635f2424d92d0805b006403e81db044500ae00283bf053e00b4949400d803201cc0064023800a00640058077077e11f200cc8190009005629a801480170c141b9800c800b00141b0800b0301003603b802a8017003c0058025000a003419e8019004637a4b0f84251b6207a41d78dbe80474b0cafe90dd05c627ec6d889130472015c6df4019801a0cf4007800506c20064b0f8425009d006600d800b015e0092006c00b000a00340108d6c801b3304005c00f0032008c01280050066008c1b0804300ea00340ae80230016076c018845908ae03f4aa4968508421f3c96180448033519c002400b8016008c01c93d30031008614980208007000c5424007800e0352021c003008501f6003815080f7001c2444079800e09ca03bc00702a501d600183d480e7000c2234071800e0972037c2f1004101b6003814a80d72b7c010406983260082033c00728a5012e001804a80c75ad4010406183c2008202fca8b0041016eb61802080b34b940104057aad2008202ad3b300410026004802080a7037c010405189320082024c00306d5011e010903d226a03cc8494025800e0122002c007000a012200fcd2d006e33340718d22800b00140bf801f0862011200fc00502fe34aa002c181003e0014660401f8042007c972801a803f000c0038021000a09dc05f90d90d22091400f849901be009402381bd01a21c6c84a81a903e603ecbba8e02804b08cc892401f8006001c12290d904ee00140f4841f01520d3c0128343003d009601081bd2d85007e0018007004203bc89b8ed9017e4364348874706ae001402381a1224a007c08b83b50eae100c0124047800e0c141b982c5005700ac01c40218042003a016c305250500860018021088e008401680510056011a028c003000e00b443b8110809f001c126402b80660eec03e94810055011e010803980720ba2019c003088e0002016c0071862006c0168c1b259608e4050402d805a001c2358c30804300b41b08021008e013c019835d00a2306c61a834503da30aa019c35d0065013e003802d009e0ec2028c007008e008401180511861013e0038021005a011cb0f804f06ba008c6188c1b186a0d140f68c2b00a30e440208c2c809f306c61a885d183d011e0118c32806710cc0c040218036306c0108007006630c2010c007004600b41bf8c2d0042061460e40218632011c0038c8f0042313a023c33b003500ee0038003053e08bc1a48139044100b6016803b18490106003800310b20e3414f822f027204f424581df1ec2115492f403b8076441c00e403b803a006c0c58007186200cc60d402d805a309400d803b007f062c00e403b800e000c0028153017e21641a1803b06d6007400083bb134a14ec06381eb294100ee00e80bf0a6a0002019c001026a0bba016cc25000e30c40168135036500b600e801583160002003c003006600540fa8247049609040078007007602c2003c003002a07d4366806b000e2bdc19b94a9005900ee00a806b000e006c050821525ea0512019c00301ca00541bf824b008500561258015030100b6003870715ee0cdc02095990e9900a620e8130803f0d0c30440198046212a00bc3430665001e0018183000d0056001801702fe003c0c18a47002a006c00c8c2b186630940878c348033005400d800f148e05fc00b8019003e32cc66183472e6a428c655823d1959007e00b800f148e05fc00a801b00320d4cc3088e5048e4b4c001800f0306007c6958d2d199a5c9c691401f8006003c0c1973519ba336cb138cd28033000c0078a47030605fc4978931259a4b4cc308cb31972330cb138cc0802b039420e80a101de0054883824700320f0489240198006003c0c1817f1836309441280b31839005e072840d002b003c523817f004e070400a83c1184a30d418e80170036107421580a101de445a00bc003001e060c19d8c32802b070407280012006498a003c00301ca008c00f800b088a) (q (ReplayFast.packedGroup 3 0x1274004400d853e0032004c001000632cc00480250e4e006a004c0090002006c00897353006003c655961f198500260048011868e006a004c92f258e21ec00d40078006010c00380190002009403c801101de0022008c01900ca01e401283bf0052360400d400d8006000401281b71965001e01285510055000e0038003001e007400a80be800f001c00d400980aa32b2003c005004a0074001837f053e08fc11280608007003c0398001000a00640038025003a000c03d807100f2130c05f8cb900360ee439380cb2255000e0008005004a0a7c003800f06860074001804b19720ee40659126800700140038025053e) (ReplayFast.packedGroup 1 0x20064001800f005e002c0c58006800700140018485001e009400d83730019000e0018009016202040034009800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34460 : (runProg 6 (evenMask 217) (s34460,get4 s34460 0) p34460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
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
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6699 := (m.poolC false [54, 63] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h39 h64 h72 h76 h79 h80 h84 h88 h103 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34460 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3035,(R (R Z6805 u64 64) u128 128),(R u1 Z3 1)⟩,⟨(R Z1121 u24 24),Z3946,(R (R Z7596 u64 64) u128 128),(R Z1121 u24 24)⟩,⟨Z1857,Z4714,Z1857,Z1857⟩,⟨(R Z2457 u16 16),Z5505,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z139,Z3237,Z7011,Z139⟩,⟨Z1358,(R (R Z4075 u12 12) u76 76),Z7806,Z1358⟩,⟨(R u39 Z2002 39),(R Z4864 u72 72),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u49 Z2588 49),Z6000,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z406,Z3505,Z7130,Z406⟩,⟨(R u93 Z1490 93),(R Z4216 u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2177,(R (R Z4984 u12 12) u76 76),Z2177,Z2177⟩,⟨Z2770,Z6272,Z2770,Z2770⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z3724,Z7326,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4516,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2282,Z5099,Z2282,Z2282⟩,⟨(R u113 Z2933 113),Z6620,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3060,Z6849,(R u65 Z25 65)⟩,⟨(R Z1171 u24 24),(R Z3996 u72 72),Z7705,(R Z1171 u24 24)⟩,⟨(R u45 Z1880 45),(R (R (R Z4738 u12 12) u72 72) u76 76),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2496 49),Z5592,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3328,Z7045,(R u65 Z226 65)⟩,⟨Z1394,(R (R Z4103 u12 12) u76 76),(R (R Z7839 u64 64) u128 128),Z1394⟩,⟨Z2045,(R (R Z4914 u12 12) u76 76),Z2045,Z2045⟩,⟨Z2633,Z6052,Z2633,Z2633⟩⟩,⟨⟨Z492,Z3582,Z7149,Z492⟩,⟨(R u29 Z1506 29),Z4314,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2204,(R (R Z5003 u12 12) u76 76),Z2204,Z2204⟩,⟨Z2787,Z6436,Z2787,Z2787⟩⟩,⟨⟨(R u84 Z923 84),Z3763,Z7365,(R u84 Z923 84)⟩,⟨Z1762,Z4564,Z1762,Z1762⟩,⟨(R u109 Z2317 109),Z5180,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2970,Z6668,Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3094,Z6875,(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1234 84) 88),(R Z4024 u72 72),Z7742,(R u88 (R u84 Z1234 84) 88)⟩,⟨Z1946,(R Z4767 u72 72),Z1946,Z1946⟩,⟨(R u113 Z2518 113),Z5747,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z272,Z3392,Z7082,Z272⟩,⟨Z1417,(R Z4123 u79 79),Z1417,Z1417⟩,⟨(R u45 Z2090 45),(R (R (R Z4934 u12 12) u76 76) u79 79),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2666,Z6128,Z2666,Z2666⟩⟩,⟨⟨(R Z535 u12 12),Z3637,Z7175,(R Z535 u12 12)⟩,⟨(R u29 Z1554 29),Z4378,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2234,(R (R Z5022 u12 12) u76 76),Z2234,Z2234⟩,⟨Z2828,Z6536,Z2828,Z2828⟩⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),Z3827,Z7492,(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1820,Z4608,Z1820,Z1820⟩,⟨(R u45 Z2334 45),(R Z5233 u79 79),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z2991,(R (R Z6712 u64 64) u128 128),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3179 u64 64),Z6946,(R u1 Z91 1)⟩,⟨Z1309,(R (R Z4051 u12 12) u76 76),Z7771,Z1309⟩,⟨Z1969,(R Z4817 u72 72),Z1969,Z1969⟩,⟨(R u113 Z2551 113),Z5853,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u39 Z310 39),Z3458,Z7101,(R u39 Z310 39)⟩,⟨(R u29 Z1469 29),Z4179,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2152,(R (R Z4966 u12 12) u76 76),Z2152,Z2152⟩,⟨(R u113 Z2726 113),Z6184,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3680,Z7273,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1606,Z4447,Z1606,Z1606⟩,⟨Z2254,(R (R Z5047 u12 12) u76 76),Z2254,Z2254⟩,⟨Z2867,Z6578,Z2867,Z2867⟩⟩,⟨⟨Z1042,Z3866,Z7534,Z1042⟩,⟨Z1836,Z4668,Z1836,Z1836⟩,⟨Z2382,(R Z5307 u79 79),Z2382,Z2382⟩,⟨Z3012,Z6754,Z3012,Z3012⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3043,Z6829,(R u1 Z10 1)⟩,⟨(R u88 Z1134 88),(R (R (R Z3976 u12 12) u72 72) u76 76),(R (R Z7611 u64 64) u128 128),(R u88 Z1134 88)⟩,⟨Z1861,Z4719,Z1861,Z1861⟩,⟨(R (R Z2461 u16 16) u64 64),Z5528,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),(R Z3259 u128 128),Z7017,(R (R Z162 u12 12) u20 20)⟩,⟨Z1365,(R (R Z4080 u12 12) u76 76),(R (R Z7811 u64 64) u128 128),Z1365⟩,⟨(R u39 Z2032 39),(R Z4898 u72 72),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2602 113),Z6008,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3531,(R (R Z7136 u64 64) u128 128),(R u65 Z440 65)⟩,⟨(R u93 Z1494 93),(R Z4227 u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2182,(R (R Z4989 u12 12) u76 76),Z2182,Z2182⟩,⟨Z2775,Z6288,Z2775,Z2775⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z3733,Z7330,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨Z1729,Z4534,Z1729,Z1729⟩,⟨(R Z2292 u76 76),Z5106,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z2946,Z6632,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3067,Z6856,(R u65 Z29 65)⟩,⟨(R u88 Z1178 88),(R Z4003 u72 72),(R (R Z7717 u64 64) u128 128),(R u88 Z1178 88)⟩,⟨(R u109 Z1906 109),(R (R (R Z4742 u12 12) u72 72) u76 76),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2506 113),Z5660,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3337,Z7054,(R u65 Z239 65)⟩,⟨Z1401,(R (R Z4107 u12 12) u76 76),(R (R Z7847 u64 64) u128 128),Z1401⟩,⟨Z2056,(R (R Z4920 u12 12) u76 76),Z2056,Z2056⟩,⟨Z2649,Z6068,Z2649,Z2649⟩⟩,⟨⟨(R Z506 u76 76),Z3594,Z7153,(R Z506 u76 76)⟩,⟨(R u29 Z1510 29),Z4334,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2212,(R (R Z5008 u12 12) u76 76),Z2212,Z2212⟩,⟨Z2796,(R (R Z6448 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨Z934,Z3773,Z7371,Z934⟩,⟨(R u39 Z1782 39),Z4583,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u109 Z2321 109),(R Z5208 u79 79),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2976,Z6680,Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3101 u128 128),(R (R Z6883 u64 64) u128 128),(R u65 Z62 65)⟩,⟨(R u88 Z1242 88),(R Z4034 u72 72),Z7748,(R u88 Z1242 88)⟩,⟨Z1951,(R (R Z4773 u72 72) u79 79),Z1951,Z1951⟩,⟨(R u49 Z2523 49),Z5777,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z293,Z3399,Z7087,Z293⟩,⟨(R (R Z1438 u12 12) u20 20),Z4143,(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u109 Z2121 109),(R (R Z4953 u12 12) u76 76),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2671,Z6138,Z2671,Z2671⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z3644,Z7209,(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1564 29),Z4386,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2238,(R (R Z5027 u12 12) u76 76),Z2238,Z2238⟩,⟨(R Z2837 u103 103),Z6548,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u84 Z1023 84),Z3832,Z7513,(R u84 Z1023 84)⟩,⟨Z1824,Z4616,Z1824,Z1824⟩,⟨(R u45 Z2338 45),(R Z5252 u79 79),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z2995,Z6726,Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3183,Z6957,(R u1 Z102 1)⟩,⟨Z1323,(R (R (R Z4056 u12 12) u76 76) u79 79),(R (R Z7781 u64 64) u128 128),Z1323⟩,⟨Z1974,(R Z4823 u72 72),Z1974,Z1974⟩,⟨(R u113 Z2555 113),Z5871,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3464,Z7105,(R (R Z347 u72 72) u79 79)⟩,⟨(R u29 Z1473 29),Z4187,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2157,(R (R Z4970 u12 12) u76 76),Z2157,Z2157⟩,⟨Z2743,Z6208,Z2743,Z2743⟩⟩,⟨⟨(R Z695 u16 16),Z3691,(R (R Z7291 u64 64) u128 128),(R Z695 u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z4460,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R Z2265 u12 12),(R (R Z5052 u12 12) u76 76),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u88 Z2876 88),Z6588,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u93 Z1076 93),Z3875,Z7546,(R u93 Z1076 93)⟩,⟨Z1845,Z4683,Z1845,Z1845⟩,⟨(R u45 Z2386 45),(R Z5311 u79 79),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3021,(R (R Z6763 u64 64) u128 128),Z3021,Z3021⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3048,Z6839,(R u1 Z16 1)⟩,⟨Z1148,(R (R Z3982 u72 72) u79 79),(R (R Z7622 u64 64) u128 128),Z1148⟩,⟨Z1865,Z4728,Z1865,Z1865⟩,⟨(R u80 Z2474 80),Z5570,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3317,Z7025,(R (R Z166 u12 12) u20 20)⟩,⟨Z1374,(R (R Z4086 u12 12) u76 76),Z7818,Z1374⟩,⟨(R u39 Z2036 39),(R Z4903 u72 72),(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R u113 Z2612 113),Z6024,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z459,Z3538,Z7140,Z459⟩,⟨(R u93 Z1498 93),(R Z4238 u79 79),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2186,(R (R Z4993 u12 12) u76 76),Z2186,Z2186⟩,⟨Z2779,(R (R Z6400 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3739,Z7350,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1737,Z4542,Z1737,Z1737⟩,⟨(R u45 Z2298 45),Z5114,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2953,Z6648,Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3080,(R (R Z6862 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u88 Z1182 88),(R Z4010 u72 72),(R (R Z7731 u64 64) u128 128),(R u88 Z1182 88)⟩,⟨Z1931,(R (R (R Z4747 u12 12) u72 72) u76 76),Z1931,Z1931⟩,⟨(R u113 Z2510 113),Z5694,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z251,Z3352,Z7059,Z251⟩,⟨Z1407,(R (R Z4112 u12 12) u76 76),Z1407,Z1407⟩,⟨Z2073,(R (R (R Z4925 u12 12) u76 76) u79 79),Z2073,Z2073⟩,⟨(R Z2653 u20 20),Z6092,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z510,Z3615,Z7158,Z510⟩,⟨(R u93 Z1530 93),Z4356,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2223,(R (R Z5012 u12 12) u76 76),Z2223,Z2223⟩,⟨(R u39 Z2804 39),Z6508,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R Z960 u20 20),Z3797,(R (R Z7382 u64 64) u128 128),(R Z960 u20 20)⟩,⟨Z1799,Z4588,Z1799,Z1799⟩,⟨(R u109 Z2325 109),(R Z5219 u79 79),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2983,Z6692,Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u45 (R u29 Z3115 29) 45),Z6894,(R u65 Z67 65)⟩,⟨(R u93 Z1281 93),(R Z4040 u72 72),Z7757,(R u93 Z1281 93)⟩,⟨Z1957,(R (R Z4782 u72 72) u79 79),Z1957,Z1957⟩,⟨(R u49 Z2527 49),Z5788,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3418,Z7092,(R Z297 u72 72)⟩,⟨Z1443,Z4152,Z1443,Z1443⟩,⟨Z2136,(R (R Z4957 u12 12) u76 76),Z2136,Z2136⟩,⟨Z2675,Z6152,Z2675,Z2675⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z3654,Z7249,(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1568 29),Z4415,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2242,(R (R Z5039 u12 12) u76 76),Z2242,Z2242⟩,⟨Z2841,(R (R Z6565 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),Z3848,Z7520,(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1828,Z4651,Z1828,Z1828⟩,⟨(R u109 Z2358 109),(R Z5262 u79 79),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z2999,Z6734,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3207 u128 128),Z6984,(R u65 Z116 65)⟩,⟨Z1343,(R (R Z4065 u12 12) u76 76),(R (R Z7793 u64 64) u128 128),Z1343⟩,⟨(R u39 Z1983 39),(R Z4835 u72 72),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2574,Z5964,Z2574,Z2574⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3489,Z7120,(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u29 Z1477 29),(R Z4199 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2164,(R (R Z4975 u12 12) u76 76),Z2164,Z2164⟩,⟨Z2750,Z6224,Z2750,Z2750⟩⟩,⟨⟨(R u80 Z711 80),Z3708,Z7311,(R u80 Z711 80)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z4474,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨Z2269,(R (R Z5056 u12 12) u76 76),Z2269,Z2269⟩,⟨(R Z2887 u128 128),(R (R Z6598 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z1091,Z3879,Z7554,Z1091⟩,⟨Z1849,Z4691,Z1849,Z1849⟩,⟨(R u45 (R u39 Z2396 39) 45),Z5441,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3026,Z6771,Z3026,Z3026⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3052,Z6843,(R u65 Z21 65)⟩,⟨Z1166,(R Z3991 u72 72),Z7689,Z1166⟩,⟨Z1869,(R (R (R Z4733 u12 12) u72 72) u76 76),Z1869,Z1869⟩,⟨(R u49 Z2490 49),Z5581,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3324,(R (R Z7035 u64 64) u128 128),(R (R Z189 u72 72) u76 76)⟩,⟨Z1389,(R (R Z4095 u12 12) u76 76),(R (R Z7831 u64 64) u128 128),Z1389⟩,⟨(R u39 Z2040 39),(R (R Z4909 u12 12) u76 76),(R u39 Z2040 39),(R u39 Z2040 39)⟩,⟨(R u113 Z2616 113),(R (R Z6028 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z477,Z3566,Z7145,Z477⟩,⟨(R u29 Z1502 29),(R Z4247 u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2194,(R (R Z4999 u12 12) u76 76),Z2194,Z2194⟩,⟨Z2783,Z6420,Z2783,Z2783⟩⟩,⟨⟨(R Z906 u20 20),Z3759,Z7356,(R Z906 u20 20)⟩,⟨Z1755,Z4548,Z1755,Z1755⟩,⟨(R u109 Z2313 109),Z5161,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2962,(R (R Z6652 u64 64) u128 128),Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3087,Z6869,(R u1 Z38 1)⟩,⟨(R u88 (R u84 Z1228 84) 88),(R Z4015 u72 72),Z7735,(R u88 (R u84 Z1228 84) 88)⟩,⟨Z1940,(R Z4754 u72 72),Z1940,Z1940⟩,⟨(R u113 Z2514 113),Z5704,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z263,Z3359,Z7063,Z263⟩,⟨Z1411,(R (R Z4116 u12 12) u76 76),Z1411,Z1411⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R (R Z4930 u12 12) u76 76) u79 79),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2662,Z6102,Z2662,Z2662⟩⟩,⟨⟨Z525,Z3620,Z7168,Z525⟩,⟨(R u93 Z1534 93),Z4366,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2230,(R (R Z5017 u12 12) u76 76),Z2230,Z2230⟩,⟨Z2817,Z6524,Z2817,Z2817⟩⟩,⟨⟨(R u84 Z971 84),Z3813,(R (R Z7394 u64 64) u128 128),(R u84 Z971 84)⟩,⟨Z1815,Z4602,Z1815,Z1815⟩,⟨(R u45 Z2330 45),(R Z5224 u79 79),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2987,(R (R Z6700 u64 64) u128 128),Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u109 (R u93 Z3147 93) 109),Z6909,(R u65 Z71 65)⟩,⟨(R u93 Z1293 93),(R Z4046 u72 72),(R (R Z7767 u64 64) u128 128),(R u93 Z1293 93)⟩,⟨Z1963,(R Z4810 u72 72),Z1963,Z1963⟩,⟨(R u49 Z2531 49),Z5814,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z302,Z3452,Z7097,Z302⟩,⟨(R u84 Z1454 84),Z4163,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨Z2146,(R (R Z4962 u12 12) u76 76),Z2146,Z2146⟩,⟨(R u113 Z2713 113),(R (R Z6166 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3674,(R (R Z7264 u64 64) u128 128),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1590 93),Z4430,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2247,(R (R Z5043 u12 12) u76 76),Z2247,Z2247⟩,⟨(R (R Z2862 u24 24) u64 64),Z6570,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),Z3855,Z7525,(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1832,Z4660,Z1832,Z1832⟩,⟨(R u109 Z2362 109),(R Z5296 u79 79),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3005,Z6744,Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3232 u64 64),(R (R Z7000 u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z1354,(R (R Z4070 u12 12) u76 76),Z7798,Z1354⟩,⟨(R u39 Z1996 39),(R Z4846 u72 72),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u49 Z2578 49),Z5992,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z366,Z3496,Z7126,Z366⟩,⟨(R u93 Z1486 93),(R Z4210 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2171,(R (R Z4979 u12 12) u76 76),Z2171,Z2171⟩,⟨Z2762,Z6252,Z2762,Z2762⟩⟩,⟨⟨(R Z747 u16 16),Z3716,Z7322,(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4507,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2274,Z5092,Z2274,Z2274⟩,⟨Z2916,Z6606,Z2916,Z2916⟩⟩,⟨⟨Z1114,Z3883,(R (R Z7565 u64 64) u128 128),Z1114⟩,⟨Z1853,Z4704,Z1853,Z1853⟩,⟨(R u109 Z2411 109),Z5478,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3031,Z6795,Z3031,Z3031⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3037,Z6809,(R u1 Z5 1)⟩,⟨(R u88 Z1122 88),(R (R (R Z3973 u12 12) u72 72) u76 76),Z7597,(R u88 Z1122 88)⟩,⟨Z1858,Z4715,Z1858,Z1858⟩,⟨(R (R Z2458 u16 16) u64 64),Z5506,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z141,Z3254,Z7014,Z141⟩,⟨Z1359,(R (R Z4076 u12 12) u76 76),(R (R Z7807 u64 64) u128 128),Z1359⟩,⟨(R u39 Z2003 39),(R Z4873 u72 72),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u49 Z2589 49),Z6002,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3506,Z7131,(R u1 Z408 1)⟩,⟨(R u93 Z1491 93),(R Z4218 u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2178,(R (R Z4985 u12 12) u76 76),Z2178,Z2178⟩,⟨Z2771,Z6276,Z2771,Z2771⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),Z3725,Z7327,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4518,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2285,Z5101,Z2285,Z2285⟩,⟨(R u113 Z2934 113),(R (R Z6626 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3061,Z6850,(R u65 Z26 65)⟩,⟨(R Z1172 u24 24),(R Z3998 u72 72),Z7706,(R Z1172 u24 24)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R (R Z4739 u12 12) u72 72) u76 76),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u49 Z2497 49),Z5595,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3331,Z7046,(R u65 Z227 65)⟩,⟨Z1395,(R (R Z4104 u12 12) u76 76),(R (R Z7841 u64 64) u128 128),Z1395⟩,⟨Z2046,(R (R Z4915 u12 12) u76 76),Z2046,Z2046⟩,⟨Z2634,Z6060,Z2634,Z2634⟩⟩,⟨⟨Z502,Z3585,Z7150,Z502⟩,⟨(R u29 Z1507 29),Z4318,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2209,(R (R Z5005 u12 12) u76 76),Z2209,Z2209⟩,⟨Z2789,Z6440,Z2789,Z2789⟩⟩,⟨⟨(R u84 Z924 84),Z3764,Z7366,(R u84 Z924 84)⟩,⟨Z1763,Z4574,Z1763,Z1763⟩,⟨(R u109 Z2318 109),Z5182,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2972,(R (R Z6670 u64 64) u128 128),Z2972,Z2972⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3098,(R (R Z6877 u64 64) u128 128),(R u1 Z43 1)⟩,⟨(R u88 Z1236 88),(R Z4028 u72 72),Z7743,(R u88 Z1236 88)⟩,⟨Z1947,(R (R Z4769 u72 72) u79 79),Z1947,Z1947⟩,⟨(R u113 Z2519 113),Z5759,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z282,Z3393,Z7084,Z282⟩,⟨Z1420,(R Z4124 u79 79),Z1420,Z1420⟩,⟨(R u109 Z2110 109),(R (R (R Z4935 u12 12) u76 76) u79 79),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u84 Z2667 84),Z6132,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R Z536 u12 12),Z3639,(R (R Z7187 u64 64) u128 128),(R Z536 u12 12)⟩,⟨(R u29 Z1555 29),Z4379,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2235,(R (R Z5023 u12 12) u76 76),Z2235,Z2235⟩,⟨Z2831,Z6538,Z2831,Z2831⟩⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),Z3829,Z7495,(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1821,Z4610,Z1821,Z1821⟩,⟨(R u45 Z2335 45),(R Z5234 u79 79),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z2992,Z6715,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3180 u64 64),Z6950,(R u1 Z92 1)⟩,⟨Z1310,(R (R Z4052 u12 12) u76 76),(R (R Z7775 u64 64) u128 128),Z1310⟩,⟨Z1971,(R Z4819 u72 72),Z1971,Z1971⟩,⟨(R u113 Z2552 113),Z5857,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z314,Z3460,Z7102,Z314⟩,⟨(R u29 Z1470 29),Z4180,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2153,(R (R Z4967 u12 12) u76 76),Z2153,Z2153⟩,⟨Z2731,Z6192,Z2731,Z2731⟩⟩,⟨⟨Z671,Z3682,(R (R Z7277 u64 64) u128 128),Z671⟩,⟨(R (R Z1627 u16 16) u24 24),Z4448,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2256,(R (R Z5049 u12 12) u76 76),Z2256,Z2256⟩,⟨(R u88 Z2870 88),Z6580,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u29 Z1044 29),Z3868,Z7536,(R u29 Z1044 29)⟩,⟨Z1837,Z4671,Z1837,Z1837⟩,⟨(R u45 Z2383 45),(R Z5308 u79 79),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3017,Z6755,Z3017,Z3017⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3044,Z6831,(R u1 Z11 1)⟩,⟨(R u88 Z1136 88),(R Z3978 u72 72),Z7613,(R u88 Z1136 88)⟩,⟨Z1862,Z4723,Z1862,Z1862⟩,⟨(R u80 Z2468 80),Z5531,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨(R Z163 u12 12),(R Z3260 u128 128),Z7020,(R Z163 u12 12)⟩,⟨Z1368,(R (R Z4082 u12 12) u76 76),(R (R Z7814 u64 64) u128 128),Z1368⟩,⟨(R u39 Z2033 39),(R Z4900 u72 72),(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨(R u113 Z2603 113),Z6012,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3533,Z7137,(R u65 Z441 65)⟩,⟨(R u93 Z1495 93),(R Z4231 u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2183,(R (R Z4990 u12 12) u76 76),Z2183,Z2183⟩,⟨Z2776,(R (R Z6290 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z3735,(R (R Z7331 u64 64) u128 128),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1730,Z4535,Z1730,Z1730⟩,⟨(R Z2293 u76 76),Z5109,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2947,Z6636,Z2947,Z2947⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3068,Z6857,(R u65 Z30 65)⟩,⟨(R u88 Z1179 88),(R Z4006 u72 72),(R (R Z7722 u64 64) u128 128),(R u88 Z1179 88)⟩,⟨(R Z1920 u103 103),(R (R (R Z4744 u12 12) u72 72) u76 76),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2507 113),Z5666,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z244,Z3339,Z7055,Z244⟩,⟨Z1403,(R (R Z4108 u12 12) u76 76),(R (R Z7848 u64 64) u128 128),Z1403⟩,⟨Z2067,(R (R (R Z4922 u12 12) u76 76) u79 79),Z2067,Z2067⟩,⟨(R Z2650 u20 20),Z6070,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R Z507 u76 76),Z3596,Z7154,(R Z507 u76 76)⟩,⟨(R u93 Z1527 93),Z4336,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2217,(R (R Z5009 u12 12) u76 76),Z2217,Z2217⟩,⟨(R u39 Z2797 39),Z6496,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z936,Z3774,Z7372,Z936⟩,⟨(R u39 Z1783 39),Z4584,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u109 Z2322 109),(R Z5210 u79 79),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2978,(R (R Z6685 u64 64) u128 128),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3103 u128 128),Z6884,(R u65 Z63 65)⟩,⟨(R u88 (R u84 Z1245 84) 88),(R Z4035 u72 72),Z7749,(R u88 (R u84 Z1245 84) 88)⟩,⟨Z1953,(R (R Z4774 u72 72) u79 79),Z1953,Z1953⟩,⟨(R u49 Z2524 49),Z5778,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3401,Z7088,(R Z294 u72 72)⟩,⟨(R (R Z1439 u12 12) u20 20),Z4144,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u109 Z2122 109),(R (R Z4954 u12 12) u76 76),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u84 Z2672 84),Z6140,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z3647,Z7213,(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1565 29),Z4394,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2239,(R (R Z5028 u12 12) u76 76),Z2239,Z2239⟩,⟨(R Z2838 u103 103),Z6552,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u84 Z1024 84),Z3833,Z7515,(R u84 Z1024 84)⟩,⟨Z1825,Z4618,Z1825,Z1825⟩,⟨(R u45 Z2339 45),(R Z5254 u79 79),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z2996,Z6729,Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3202,(R (R Z6958 u64 64) u128 128),(R u1 Z103 1)⟩,⟨Z1327,(R (R Z4062 u12 12) u76 76),Z7782,Z1327⟩,⟨Z1975,(R Z4824 u72 72),Z1975,Z1975⟩,⟨(R u113 Z2556 113),(R (R Z5950 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3465,(R (R Z7106 u64 64) u128 128),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u29 Z1474 29),Z4188,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2158,(R (R Z4972 u12 12) u76 76),Z2158,Z2158⟩,⟨Z2746,Z6212,Z2746,Z2746⟩⟩,⟨⟨Z696,Z3694,(R (R Z7292 u64 64) u128 128),Z696⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z4467,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R Z2266 u12 12),(R (R Z5053 u12 12) u76 76),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u88 Z2879 88),Z6592,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u93 Z1077 93),Z3876,Z7550,(R u93 Z1077 93)⟩,⟨Z1846,Z4684,Z1846,Z1846⟩,⟨(R u45 (R u39 Z2393 39) 45),Z5429,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3022,Z6766,Z3022,Z3022⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3049,Z6840,(R u1 Z18 1)⟩,⟨Z1160,(R (R Z3983 u72 72) u79 79),(R (R Z7629 u64 64) u128 128),Z1160⟩,⟨Z1866,Z4730,Z1866,Z1866⟩,⟨(R u80 Z2476 80),Z5573,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3318,(R (R Z7026 u64 64) u128 128),(R (R Z167 u12 12) u20 20)⟩,⟨Z1376,(R (R Z4087 u12 12) u76 76),(R (R Z7822 u64 64) u128 128),Z1376⟩,⟨(R u39 Z2037 39),(R (R (R Z4904 u12 12) u76 76) u79 79),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u113 Z2613 113),(R (R Z6025 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z465,Z3540,Z7141,Z465⟩,⟨(R u93 Z1499 93),(R Z4240 u79 79),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2187,(R (R Z4995 u12 12) u76 76),Z2187,Z2187⟩,⟨Z2780,Z6408,Z2780,Z2780⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3741,(R (R Z7352 u64 64) u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1749,Z4544,Z1749,Z1749⟩,⟨(R u45 Z2299 45),Z5121,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2958,(R (R Z6649 u64 64) u128 128),Z2958,Z2958⟩⟩⟩,⟨⟨⟨Z35,Z3081,Z6863,Z35⟩,⟨(R u88 Z1184 88),(R Z4011 u72 72),(R (R Z7732 u64 64) u128 128),(R u88 Z1184 88)⟩,⟨Z1934,(R (R (R Z4748 u12 12) u72 72) u76 76),Z1934,Z1934⟩,⟨(R u113 Z2511 113),Z5695,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z260,Z3353,Z7060,Z260⟩,⟨Z1408,(R (R Z4113 u12 12) u76 76),Z1408,Z1408⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R (R Z4926 u12 12) u76 76) u79 79),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R Z2654 u20 20),Z6096,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R Z511 u76 76),Z3617,Z7161,(R Z511 u76 76)⟩,⟨(R u93 Z1531 93),Z4358,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2224,(R (R Z5014 u12 12) u76 76),Z2224,Z2224⟩,⟨(R u39 Z2807 39),Z6512,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z962,Z3799,Z7383,Z962⟩,⟨(R Z1812 u103 103),Z4595,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u109 Z2326 109),(R Z5220 u79 79),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2984,Z6696,Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u45 (R u29 Z3121 29) 45),Z6898,(R u65 Z68 65)⟩,⟨(R u93 Z1286 93),(R Z4042 u72 72),(R (R Z7758 u64 64) u128 128),(R u93 Z1286 93)⟩,⟨Z1960,(R (R Z4783 u72 72) u79 79),Z1960,Z1960⟩,⟨(R u49 Z2528 49),Z5804,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z298,Z3427,Z7093,Z298⟩,⟨Z1446,Z4154,Z1446,Z1446⟩,⟨Z2138,(R (R Z4959 u12 12) u76 76),Z2138,Z2138⟩,⟨(R u49 Z2682 49),Z6154,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z564 u79 79),Z3656,Z7251,(R Z564 u79 79)⟩,⟨(R u29 Z1569 29),Z4416,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2243,(R (R Z5040 u12 12) u76 76),Z2243,Z2243⟩,⟨Z2843,(R (R Z6566 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),Z3849,(R (R Z7521 u64 64) u128 128),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1829,Z4655,Z1829,Z1829⟩,⟨(R u109 Z2359 109),(R Z5279 u79 79),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3000,Z6737,Z3000,Z3000⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3208 u128 128),(R (R Z6991 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1345,(R (R Z4066 u12 12) u76 76),(R (R Z7795 u64 64) u128 128),Z1345⟩,⟨(R u39 Z1984 39),(R Z4836 u72 72),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2575,Z5968,Z2575,Z2575⟩⟩,⟨⟨Z354,Z3491,Z7121,Z354⟩,⟨(R u29 Z1483 29),(R Z4200 u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2165,(R (R Z4976 u12 12) u76 76),Z2165,Z2165⟩,⟨Z2754,Z6228,Z2754,Z2754⟩⟩,⟨⟨Z722,Z3710,Z7314,Z722⟩,⟨(R u88 (R u80 Z1649 80) 88),Z4494,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨Z2270,(R Z5059 u79 79),Z2270,Z2270⟩,⟨Z2893,(R (R Z6599 u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨Z1095,Z3880,Z7555,Z1095⟩,⟨Z1850,Z4700,Z1850,Z1850⟩,⟨(R u45 (R u39 Z2397 39) 45),Z5448,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3028,Z6773,Z3028,Z3028⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3054,Z6846,(R u65 Z22 65)⟩,⟨Z1167,(R Z3992 u72 72),Z7691,Z1167⟩,⟨Z1870,(R (R (R (R Z4734 u12 12) u72 72) u76 76) u79 79),Z1870,Z1870⟩,⟨(R u49 Z2492 49),Z5583,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3325,(R (R Z7036 u64 64) u128 128),(R u1 Z195 1)⟩,⟨Z1390,(R (R Z4096 u12 12) u76 76),(R (R Z7832 u64 64) u128 128),Z1390⟩,⟨Z2042,(R (R Z4910 u12 12) u76 76),Z2042,Z2042⟩,⟨(R u113 Z2617 113),Z6030,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z478,Z3575,Z7146,Z478⟩,⟨(R u29 Z1503 29),(R Z4248 u79 79),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2197,(R (R Z5000 u12 12) u76 76),Z2197,Z2197⟩,⟨Z2784,Z6424,Z2784,Z2784⟩⟩,⟨⟨(R Z907 u20 20),Z3760,(R (R Z7361 u64 64) u128 128),(R Z907 u20 20)⟩,⟨Z1759,Z4550,Z1759,Z1759⟩,⟨(R u109 Z2314 109),Z5162,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2965,Z6656,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3088,Z6872,(R u1 Z39 1)⟩,⟨(R u88 Z1229 88),(R Z4016 u72 72),Z7739,(R u88 Z1229 88)⟩,⟨Z1942,(R Z4757 u72 72),Z1942,Z1942⟩,⟨(R u113 Z2515 113),Z5705,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z267,Z3372,Z7064,Z267⟩,⟨Z1412,(R (R Z4118 u12 12) u76 76),Z1412,Z1412⟩,⟨(R Z2082 u72 72),(R (R (R Z4931 u12 12) u76 76) u79 79),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u84 Z2663 84),Z6104,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z529,Z3632,(R (R Z7169 u64 64) u128 128),Z529⟩,⟨(R u93 Z1535 93),Z4367,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2231,(R (R Z5018 u12 12) u76 76),Z2231,Z2231⟩,⟨Z2818,Z6528,Z2818,Z2818⟩⟩,⟨⟨(R u84 Z972 84),Z3818,(R (R Z7396 u64 64) u128 128),(R u84 Z972 84)⟩,⟨(R Z1817 u103 103),Z4603,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u45 Z2331 45),(R Z5229 u79 79),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2988,Z6704,Z2988,Z2988⟩⟩⟩,⟨⟨⟨Z88,(R u109 (R u93 Z3150 93) 109),Z6915,Z88⟩,⟨(R u93 Z1299 93),(R Z4047 u72 72),(R (R Z7768 u64 64) u128 128),(R u93 Z1299 93)⟩,⟨Z1966,(R Z4811 u72 72),Z1966,Z1966⟩,⟨(R u49 Z2532 49),Z5848,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u39 Z307 39),Z3454,Z7098,(R u39 Z307 39)⟩,⟨(R u84 Z1457 84),Z4165,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨Z2147,(R (R Z4963 u12 12) u76 76),Z2147,Z2147⟩,⟨(R u113 Z2714 113),(R (R Z6167 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3675,Z7266,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1592 93),Z4432,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2248,(R (R Z5044 u12 12) u76 76),Z2248,Z2248⟩,⟨(R (R Z2864 u24 24) u64 64),Z6572,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),Z3857,(R (R Z7530 u64 64) u128 128),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1833,Z4663,Z1833,Z1833⟩,⟨(R u109 Z2363 109),(R Z5297 u79 79),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3006,Z6745,Z3006,Z3006⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3233 u64 64),Z7003,(R u65 Z128 65)⟩,⟨Z1355,(R (R Z4071 u12 12) u76 76),Z7801,Z1355⟩,⟨(R u39 Z1998 39),(R Z4848 u72 72),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u49 Z2579 49),Z5994,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3498,(R (R Z7127 u64 64) u128 128),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1487 93),(R Z4211 u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2174,(R (R Z4980 u12 12) u76 76),Z2174,Z2174⟩,⟨Z2763,Z6256,Z2763,Z2763⟩⟩,⟨⟨(R Z748 u16 16),Z3718,Z7323,(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4508,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2276,Z5093,Z2276,Z2276⟩,⟨(R u113 Z2921 113),Z6612,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z1116 u24 24),Z3884,Z7583,(R Z1116 u24 24)⟩,⟨Z1854,Z4707,Z1854,Z1854⟩,⟨(R u109 Z2420 109),Z5492,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3032,Z6799,Z3032,Z3032⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3038,Z6813,(R u1 Z7 1)⟩,⟨(R u88 Z1125 88),(R (R (R Z3974 u12 12) u72 72) u76 76),(R (R Z7604 u64 64) u128 128),(R u88 Z1125 88)⟩,⟨Z1859,Z4716,Z1859,Z1859⟩,⟨(R (R Z2459 u16 16) u64 64),Z5522,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z148,Z3255,(R (R Z7015 u64 64) u128 128),Z148⟩,⟨Z1360,(R (R Z4078 u12 12) u76 76),Z7808,Z1360⟩,⟨Z2030,(R Z4886 u72 72),Z2030,Z2030⟩,⟨(R u49 Z2590 49),Z6004,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z429,Z3527,Z7133,Z429⟩,⟨(R u93 Z1492 93),(R Z4220 u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2179,(R (R Z4987 u12 12) u76 76),Z2179,Z2179⟩,⟨Z2772,Z6280,Z2772,Z2772⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z3726,Z7328,(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4519,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2290 u76 76),Z5102,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u113 Z2939 113),(R (R Z6628 u64 64) u128 128),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3062,Z6851,(R u65 Z27 65)⟩,⟨(R Z1173 u24 24),(R Z4000 u72 72),Z7710,(R Z1173 u24 24)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R (R Z4740 u12 12) u72 72) u76 76),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u49 Z2502 49),Z5611,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3333,Z7047,(R u65 Z232 65)⟩,⟨Z1396,(R (R Z4105 u12 12) u76 76),(R (R Z7842 u64 64) u128 128),Z1396⟩,⟨Z2049,(R (R Z4917 u12 12) u76 76),Z2049,Z2049⟩,⟨Z2639,Z6062,Z2639,Z2639⟩⟩,⟨⟨Z503,Z3589,(R (R Z7151 u64 64) u128 128),Z503⟩,⟨(R u29 Z1508 29),Z4326,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2210,(R (R Z5006 u12 12) u76 76),Z2210,Z2210⟩,⟨(R u39 Z2793 39),Z6444,(R u39 Z2793 39),(R u39 Z2793 39)⟩⟩,⟨⟨Z926,Z3765,Z7368,Z926⟩,⟨Z1765,Z4576,Z1765,Z1765⟩,⟨(R u109 Z2319 109),Z5188,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2973,(R (R Z6672 u64 64) u128 128),Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3099 u128 128),(R (R Z6880 u64 64) u128 128),(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1238 84) 88),(R Z4030 u72 72),Z7746,(R u88 (R u84 Z1238 84) 88)⟩,⟨Z1948,(R (R Z4770 u72 72) u79 79),Z1948,Z1948⟩,⟨(R u113 Z2521 113),Z5768,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z291,Z3395,Z7085,Z291⟩,⟨Z1426,Z4130,Z1426,Z1426⟩,⟨(R u109 Z2115 109),(R (R (R Z4936 u12 12) u76 76) u79 79),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u84 Z2669 84),Z6134,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R Z537 u12 12),Z3641,Z7204,(R Z537 u12 12)⟩,⟨(R u29 Z1556 29),Z4382,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2236,(R (R Z5025 u12 12) u76 76),Z2236,Z2236⟩,⟨(R Z2834 u103 103),Z6540,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),Z3830,(R (R Z7500 u64 64) u128 128),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1822,Z4612,Z1822,Z1822⟩,⟨(R u45 Z2336 45),(R Z5241 u79 79),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z2993,Z6720,Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3181 u64 64),Z6952,(R u1 Z99 1)⟩,⟨Z1321,(R (R (R Z4054 u12 12) u76 76) u79 79),Z7776,Z1321⟩,⟨Z1972,(R Z4821 u72 72),Z1972,Z1972⟩,⟨(R u113 Z2553 113),Z5859,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u39 Z315 39),Z3462,Z7103,(R u39 Z315 39)⟩,⟨(R u29 Z1471 29),Z4183,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2154,(R (R Z4968 u12 12) u76 76),Z2154,Z2154⟩,⟨Z2734,Z6200,Z2734,Z2734⟩⟩,⟨⟨(R Z692 u16 16),Z3684,Z7278,(R Z692 u16 16)⟩,⟨(R (R Z1628 u24 24) u64 64),Z4454,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2259,(R (R Z5050 u12 12) u76 76),Z2259,Z2259⟩,⟨Z2872,Z6584,Z2872,Z2872⟩⟩,⟨⟨(R u29 Z1056 29),Z3873,(R (R Z7538 u64 64) u128 128),(R u29 Z1056 29)⟩,⟨Z1838,Z4675,Z1838,Z1838⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z5309 u79 79),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3018,Z6756,Z3018,Z3018⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3046,Z6833,(R u1 Z12 1)⟩,⟨(R u88 Z1137 88),(R Z3979 u72 72),(R (R Z7617 u64 64) u128 128),(R u88 Z1137 88)⟩,⟨Z1863,Z4724,Z1863,Z1863⟩,⟨(R u80 Z2470 80),Z5553,(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨(R Z164 u20 20),(R Z3261 u128 128),(R (R Z7021 u64 64) u128 128),(R Z164 u20 20)⟩,⟨Z1369,(R (R Z4083 u12 12) u76 76),(R (R Z7816 u64 64) u128 128),Z1369⟩,⟨(R u39 Z2034 39),(R Z4901 u72 72),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u113 Z2604 113),Z6016,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3534,Z7138,(R u65 Z446 65)⟩,⟨(R u93 Z1496 93),(R Z4232 u79 79),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2184,(R (R Z4991 u12 12) u76 76),Z2184,Z2184⟩,⟨Z2777,(R (R Z6292 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3737,Z7344,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1735,Z4538,Z1735,Z1735⟩,⟨(R Z2294 u76 76),Z5111,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2950,Z6640,Z2950,Z2950⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3072,Z6858,(R u65 Z31 65)⟩,⟨(R u88 Z1180 88),(R Z4007 u72 72),(R (R Z7726 u64 64) u128 128),(R u88 Z1180 88)⟩,⟨Z1924,(R (R (R Z4745 u12 12) u72 72) u76 76),Z1924,Z1924⟩,⟨(R u113 Z2508 113),Z5670,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z247,Z3341,Z7057,Z247⟩,⟨Z1404,(R (R Z4110 u12 12) u76 76),(R (R Z7851 u64 64) u128 128),Z1404⟩,⟨Z2068,(R (R (R Z4923 u12 12) u76 76) u79 79),Z2068,Z2068⟩,⟨(R Z2651 u20 20),Z6072,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z508 u76 76),Z3613,Z7156,(R Z508 u76 76)⟩,⟨(R u93 Z1528 93),Z4344,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2218,(R (R Z5010 u12 12) u76 76),Z2218,Z2218⟩,⟨(R u39 Z2801 39),Z6500,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R Z957 u20 20),Z3793,(R (R Z7376 u64 64) u128 128),(R Z957 u20 20)⟩,⟨(R u39 Z1784 39),Z4586,(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u109 Z2323 109),(R Z5216 u79 79),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2979,(R (R Z6686 u64 64) u128 128),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3104 u128 128),Z6887,(R u65 Z65 65)⟩,⟨(R u88 (R Z1251 u72 72) 88),(R Z4036 u72 72),(R (R Z7753 u64 64) u128 128),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z1954,(R (R Z4775 u72 72) u79 79),Z1954,Z1954⟩,⟨(R u49 Z2525 49),Z5786,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3413,Z7089,(R Z295 u72 72)⟩,⟨Z1440,Z4146,Z1440,Z1440⟩,⟨(R u109 Z2128 109),(R (R Z4955 u12 12) u76 76),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u84 Z2673 84),Z6144,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z3649,(R (R Z7247 u64 64) u128 128),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1566 29),Z4402,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2240,(R (R Z5036 u12 12) u76 76),Z2240,Z2240⟩,⟨(R Z2839 u103 103),Z6556,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u84 Z1025 84),Z3843,Z7516,(R u84 Z1025 84)⟩,⟨Z1826,Z4619,Z1826,Z1826⟩,⟨(R u109 Z2356 109),(R Z5255 u79 79),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z2997,(R (R Z6730 u64 64) u128 128),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3205 u128 128),Z6969,(R u1 Z104 1)⟩,⟨Z1330,(R (R Z4063 u12 12) u76 76),(R (R Z7786 u64 64) u128 128),Z1330⟩,⟨Z1976,(R Z4825 u72 72),Z1976,Z1976⟩,⟨(R u113 Z2557 113),Z5954,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3467,Z7118,(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1475 29),(R Z4194 u79 79),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2159,(R (R Z4973 u12 12) u76 76),Z2159,Z2159⟩,⟨Z2748,Z6216,Z2748,Z2748⟩⟩,⟨⟨(R u80 Z708 80),Z3696,Z7307,(R u80 Z708 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z4468,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R Z2267 u12 12),(R (R Z5054 u12 12) u76 76),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u88 Z2882 88),Z6596,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u93 Z1082 93),Z3877,(R (R Z7551 u64 64) u128 128),(R u93 Z1082 93)⟩,⟨Z1847,Z4687,Z1847,Z1847⟩,⟨(R u45 Z2394 45),Z5430,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3023,Z6769,Z3023,Z3023⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3050,Z6841,(R u65 Z19 65)⟩,⟨Z1161,(R (R Z3984 u72 72) u79 79),(R (R Z7631 u64 64) u128 128),Z1161⟩,⟨Z1867,Z4731,Z1867,Z1867⟩,⟨(R u80 Z2479 80),Z5574,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨(R u84 Z177 84),Z3319,(R (R Z7030 u64 64) u128 128),(R u84 Z177 84)⟩,⟨Z1380,(R (R Z4088 u12 12) u76 76),(R (R Z7826 u64 64) u128 128),Z1380⟩,⟨(R u39 Z2038 39),(R (R Z4906 u12 12) u76 76),(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨(R u113 Z2614 113),(R (R Z6026 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z466,Z3542,Z7143,Z466⟩,⟨Z1500,(R Z4242 u79 79),Z1500,Z1500⟩,⟨Z2188,(R (R Z4996 u12 12) u76 76),Z2188,Z2188⟩,⟨Z2781,Z6412,Z2781,Z2781⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3756,Z7353,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1750,Z4546,Z1750,Z1750⟩,⟨(R u45 Z2303 45),Z5132,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2959,(R (R Z6650 u64 64) u128 128),Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3082,Z6864,(R u1 Z36 1)⟩,⟨Z1187,(R Z4012 u72 72),Z7733,Z1187⟩,⟨Z1936,(R (R (R Z4749 u12 12) u72 72) u76 76),Z1936,Z1936⟩,⟨(R u113 Z2512 113),Z5696,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z261,Z3355,Z7061,Z261⟩,⟨Z1409,(R (R Z4114 u12 12) u76 76),Z1409,Z1409⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R (R Z4927 u12 12) u76 76) u79 79),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2660,(R (R Z6098 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨Z512,Z3618,(R (R Z7162 u64 64) u128 128),Z512⟩,⟨(R u93 Z1532 93),Z4362,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2225,(R (R Z5015 u12 12) u76 76),Z2225,Z2225⟩,⟨Z2809,Z6516,Z2809,Z2809⟩⟩,⟨⟨(R u84 Z967 84),Z3800,(R (R Z7387 u64 64) u128 128),(R u84 Z967 84)⟩,⟨(R Z1813 u103 103),Z4596,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u109 Z2328 109),(R Z5221 u79 79),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2985,(R (R Z6697 u64 64) u128 128),Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u45 (R u29 Z3124 29) 45),(R (R Z6900 u64 64) u128 128),(R u65 Z69 65)⟩,⟨(R u93 Z1287 93),(R Z4043 u72 72),(R (R Z7762 u64 64) u128 128),(R u93 Z1287 93)⟩,⟨Z1961,(R Z4799 u72 72),Z1961,Z1961⟩,⟨(R u49 Z2529 49),Z5806,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3430,(R (R Z7094 u64 64) u128 128),(R Z299 u72 72)⟩,⟨(R u84 Z1448 84),Z4155,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2144,(R (R Z4960 u12 12) u76 76),Z2144,Z2144⟩,⟨(R u49 Z2693 49),Z6156,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3671,Z7257,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1580 93),Z4418,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2244,(R (R Z5041 u12 12) u76 76),Z2244,Z2244⟩,⟨Z2846,(R (R Z6567 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u84 Z1031 84),Z3852,Z7522,(R u84 Z1031 84)⟩,⟨Z1830,Z4656,Z1830,Z1830⟩,⟨(R u109 Z2360 109),(R Z5292 u79 79),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3002,Z6741,Z3002,Z3002⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3209,Z6993,(R u65 Z118 65)⟩,⟨Z1349,(R (R Z4067 u12 12) u76 76),(R (R Z7796 u64 64) u128 128),Z1349⟩,⟨(R u39 Z1987 39),(R Z4839 u72 72),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u49 Z2576 49),Z5980,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z357,Z3493,Z7122,Z357⟩,⟨(R u93 Z1484 93),(R Z4202 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2166,(R (R Z4977 u12 12) u76 76),Z2166,Z2166⟩,⟨Z2757,(R (R Z6232 u64 64) u128 128),Z2757,Z2757⟩⟩,⟨⟨(R Z745 u16 16),Z3712,(R (R Z7319 u64 64) u128 128),(R Z745 u16 16)⟩,⟨Z1659,Z4498,Z1659,Z1659⟩,⟨Z2271,(R Z5067 u79 79),Z2271,Z2271⟩,⟨(R u49 Z2895 49),(R (R Z6600 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z1101,Z3881,(R (R Z7556 u64 64) u128 128),Z1101⟩,⟨Z1851,Z4702,Z1851,Z1851⟩,⟨(R u45 Z2398 45),Z5458,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3029,Z6774,Z3029,Z3029⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3055,(R (R Z6847 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R Z1169 u24 24),(R Z3994 u72 72),(R (R Z7696 u64 64) u128 128),(R Z1169 u24 24)⟩,⟨Z1871,(R (R (R Z4736 u12 12) u72 72) u76 76),Z1871,Z1871⟩,⟨(R u49 Z2493 49),Z5585,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3326,Z7039,(R u1 Z200 1)⟩,⟨Z1392,(R (R Z4099 u12 12) u76 76),Z7834,Z1392⟩,⟨Z2043,(R (R Z4911 u12 12) u76 76),Z2043,Z2043⟩,⟨Z2626,Z6034,Z2626,Z2626⟩⟩,⟨⟨(R Z483 u12 12),Z3579,Z7147,(R Z483 u12 12)⟩,⟨(R u29 Z1504 29),(R Z4250 u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2198,(R (R Z5001 u12 12) u76 76),Z2198,Z2198⟩,⟨Z2785,Z6428,Z2785,Z2785⟩⟩,⟨⟨Z908,Z3761,Z7362,Z908⟩,⟨Z1760,Z4556,Z1760,Z1760⟩,⟨(R u109 Z2315 109),Z5163,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2968,Z6660,Z2968,Z2968⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3092,(R (R Z6873 u64 64) u128 128),(R u1 Z40 1)⟩,⟨(R u88 Z1231 88),(R Z4022 u72 72),(R (R Z7740 u64 64) u128 128),(R u88 Z1231 88)⟩,⟨Z1943,(R Z4758 u72 72),Z1943,Z1943⟩,⟨(R u113 Z2516 113),Z5719,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z269,Z3373,Z7066,Z269⟩,⟨Z1413,(R (R Z4119 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2083,(R (R (R Z4932 u12 12) u76 76) u79 79),Z2083,Z2083⟩,⟨(R u84 Z2664 84),Z6118,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z530,Z3633,(R (R Z7171 u64 64) u128 128),Z530⟩,⟨(R u93 Z1536 93),Z4374,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2232,(R (R Z5019 u12 12) u76 76),Z2232,Z2232⟩,⟨Z2820,(R (R Z6530 u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨Z980,Z3823,(R (R Z7397 u64 64) u128 128),Z980⟩,⟨Z1818,Z4604,Z1818,Z1818⟩,⟨(R u45 Z2332 45),(R Z5231 u79 79),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2989,(R (R Z6706 u64 64) u128 128),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u109 (R u93 Z3151 93) 109),Z6921,(R u1 Z89 1)⟩,⟨Z1304,(R Z4048 u72 72),Z7769,Z1304⟩,⟨Z1967,(R Z4812 u72 72),Z1967,Z1967⟩,⟨(R u113 Z2549 113),Z5849,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z308,Z3455,Z7099,Z308⟩,⟨(R Z1462 u76 76),Z4175,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2150,(R (R Z4964 u12 12) u76 76),Z2150,Z2150⟩,⟨(R u113 Z2719 113),(R (R Z6168 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3677,Z7267,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1594 93),Z4434,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2250,(R (R Z5045 u12 12) u76 76),Z2250,Z2250⟩,⟨(R (R Z2865 u24 24) u64 64),Z6574,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u84 Z1035 84),Z3860,Z7532,(R u84 Z1035 84)⟩,⟨Z1834,Z4664,Z1834,Z1834⟩,⟨(R u109 Z2364 109),(R Z5300 u79 79),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3009,Z6746,Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3234 u64 64),(R (R Z7008 u64 64) u128 128),(R u65 Z129 65)⟩,⟨Z1356,(R (R Z4072 u12 12) u76 76),(R (R Z7802 u64 64) u128 128),Z1356⟩,⟨(R u39 Z1999 39),(R Z4858 u72 72),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u49 Z2586 49),Z5996,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3500,Z7128,(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1488 93),(R Z4214 u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2175,(R (R Z4981 u12 12) u76 76),Z2175,Z2175⟩,⟨Z2768,Z6260,Z2768,Z2768⟩⟩,⟨⟨Z750,Z3719,Z7324,Z750⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4510,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2279,Z5096,Z2279,Z2279⟩,⟨(R u113 Z2927 113),Z6614,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z1118 u24 24),Z3885,(R (R Z7587 u64 64) u128 128),(R Z1118 u24 24)⟩,⟨Z1855,Z4710,Z1855,Z1855⟩,⟨Z2435,Z5496,Z2435,Z2435⟩,⟨Z3033,Z6801,Z3033,Z3033⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3042,(R (R Z6817 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R u88 Z1133 88),(R (R (R Z3975 u12 12) u72 72) u76 76),Z7607,(R u88 Z1133 88)⟩,⟨Z1860,Z4718,Z1860,Z1860⟩,⟨(R (R Z2460 u16 16) u64 64),Z5526,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z154,(R Z3258 u128 128),Z7016,Z154⟩,⟨Z1362,(R (R Z4079 u12 12) u76 76),Z7809,Z1362⟩,⟨(R u39 Z2031 39),(R Z4887 u72 72),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u49 Z2591 49),Z6006,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3528,Z7135,(R u65 Z434 65)⟩,⟨(R u93 Z1493 93),(R Z4226 u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2180,(R (R Z4988 u12 12) u76 76),Z2180,Z2180⟩,⟨Z2774,Z6284,Z2774,Z2774⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),Z3729,Z7329,(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨Z1712,Z4527,Z1712,Z1712⟩,⟨(R Z2291 u76 76),Z5103,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z2942,Z6630,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3066,(R (R Z6855 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u88 Z1175 88),(R Z4002 u72 72),(R (R Z7711 u64 64) u128 128),(R u88 Z1175 88)⟩,⟨(R u109 Z1905 109),(R (R (R Z4741 u12 12) u72 72) u76 76),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2505 49),Z5614,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3335,(R (R Z7052 u64 64) u128 128),(R u65 Z233 65)⟩,⟨Z1400,(R (R Z4106 u12 12) u76 76),(R (R Z7845 u64 64) u128 128),Z1400⟩,⟨Z2050,(R (R Z4919 u12 12) u76 76),Z2050,Z2050⟩,⟨Z2645,Z6064,Z2645,Z2645⟩⟩,⟨⟨Z504,Z3591,Z7152,Z504⟩,⟨(R u29 Z1509 29),Z4332,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2211,(R (R Z5007 u12 12) u76 76),Z2211,Z2211⟩,⟨(R u39 Z2795 39),(R (R Z6446 u64 64) u128 128),(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨Z927,Z3767,(R (R Z7369 u64 64) u128 128),Z927⟩,⟨(R u39 Z1770 39),Z4580,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u109 Z2320 109),Z5189,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2975,Z6676,Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3100 u128 128),(R (R Z6882 u64 64) u128 128),(R u1 Z45 1)⟩,⟨(R u88 (R u84 Z1240 84) 88),(R Z4032 u72 72),(R (R Z7747 u64 64) u128 128),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z1950,(R (R Z4772 u72 72) u79 79),Z1950,Z1950⟩,⟨Z2522,Z5776,Z2522,Z2522⟩⟩,⟨⟨Z292,Z3397,Z7086,Z292⟩,⟨(R (R Z1437 u12 12) u20 20),Z4132,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u109 Z2116 109),(R (R Z4952 u12 12) u76 76),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u84 Z2670 84),Z6136,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z558,Z3642,Z7206,Z558⟩,⟨(R u29 Z1557 29),Z4384,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2237,(R (R Z5026 u12 12) u76 76),Z2237,Z2237⟩,⟨(R Z2836 u103 103),Z6544,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),Z3831,Z7512,(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1823,Z4615,Z1823,Z1823⟩,⟨(R u45 Z2337 45),(R Z5248 u79 79),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z2994,Z6724,Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3182 u64 64),Z6953,(R u1 Z100 1)⟩,⟨Z1322,(R (R (R Z4055 u12 12) u76 76) u79 79),Z7778,Z1322⟩,⟨Z1973,(R Z4822 u72 72),Z1973,Z1973⟩,⟨(R u113 Z2554 113),Z5870,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u39 Z320 39),Z3463,Z7104,(R u39 Z320 39)⟩,⟨(R u29 Z1472 29),Z4184,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2156,(R (R Z4969 u12 12) u76 76),Z2156,Z2156⟩,⟨Z2736,Z6204,Z2736,Z2736⟩⟩,⟨⟨(R Z694 u16 16),Z3688,(R (R Z7282 u64 64) u128 128),(R Z694 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z4458,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R Z2264 u12 12),(R (R Z5051 u12 12) u76 76),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u88 Z2873 88),Z6586,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u93 Z1070 93),Z3874,(R (R Z7545 u64 64) u128 128),(R u93 Z1070 93)⟩,⟨Z1839,Z4679,Z1839,Z1839⟩,⟨(R u45 Z2385 45),(R Z5310 u79 79),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3020,Z6759,Z3020,Z3020⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3047,(R (R Z6838 u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z1146,(R Z3980 u72 72),Z7618,Z1146⟩,⟨Z1864,Z4727,Z1864,Z1864⟩,⟨Z2472,Z5557,Z2472,Z2472⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3263,Z7022,(R (R Z165 u12 12) u20 20)⟩,⟨Z1370,(R (R Z4084 u12 12) u76 76),(R (R Z7817 u64 64) u128 128),Z1370⟩,⟨(R u39 Z2035 39),(R Z4902 u72 72),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u113 Z2605 113),Z6020,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z455,Z3536,Z7139,Z455⟩,⟨(R u93 Z1497 93),(R Z4234 u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2185,(R (R Z4992 u12 12) u76 76),Z2185,Z2185⟩,⟨Z2778,(R (R Z6398 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3738,Z7348,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1736,Z4539,Z1736,Z1736⟩,⟨(R u45 Z2297 45),Z5113,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2952,Z6644,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3075 u64 64),Z6861,(R u65 Z32 65)⟩,⟨(R u88 Z1181 88),(R Z4008 u72 72),(R (R Z7729 u64 64) u128 128),(R u88 Z1181 88)⟩,⟨Z1930,(R (R (R Z4746 u12 12) u72 72) u76 76),Z1930,Z1930⟩,⟨(R u113 Z2509 113),Z5671,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z249,Z3351,Z7058,Z249⟩,⟨Z1406,(R (R Z4111 u12 12) u76 76),(R (R Z7852 u64 64) u128 128),Z1406⟩,⟨Z2070,(R (R (R Z4924 u12 12) u76 76) u79 79),Z2070,Z2070⟩,⟨(R Z2652 u20 20),Z6084,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R Z509 u76 76),Z3614,(R (R Z7157 u64 64) u128 128),(R Z509 u76 76)⟩,⟨(R u93 Z1529 93),Z4347,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2220,(R (R Z5011 u12 12) u76 76),Z2220,Z2220⟩,⟨(R u39 Z2803 39),Z6504,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R Z959 u20 20),Z3794,Z7378,(R Z959 u20 20)⟩,⟨Z1789,Z4587,Z1789,Z1789⟩,⟨(R u109 Z2324 109),(R Z5218 u79 79),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2982,(R (R Z6688 u64 64) u128 128),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3105,Z6890,(R u65 Z66 65)⟩,⟨(R u29 Z1255 29),(R Z4038 u72 72),Z7754,(R u29 Z1255 29)⟩,⟨Z1956,(R (R Z4781 u72 72) u79 79),Z1956,Z1956⟩,⟨(R u49 Z2526 49),Z5787,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3417,Z7091,(R Z296 u72 72)⟩,⟨(R u84 Z1441 84),Z4147,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2133,(R (R Z4956 u12 12) u76 76),Z2133,Z2133⟩,⟨(R u84 Z2674 84),Z6148,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R Z562 u76 76),Z3651,Z7248,(R Z562 u76 76)⟩,⟨(R u29 Z1567 29),Z4414,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2241,(R (R Z5038 u12 12) u76 76),Z2241,Z2241⟩,⟨Z2840,Z6564,Z2840,Z2840⟩⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),Z3847,Z7519,(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1827,Z4620,Z1827,Z1827⟩,⟨(R u109 Z2357 109),(R Z5256 u79 79),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z2998,Z6731,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3206 u128 128),(R (R Z6970 u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1336,(R (R Z4064 u12 12) u76 76),(R (R Z7790 u64 64) u128 128),Z1336⟩,⟨(R u39 Z1981 39),(R Z4831 u72 72),(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u113 Z2558 113),Z5958,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3488,Z7119,(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u29 Z1476 29),(R Z4198 u79 79),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2162,(R (R Z4974 u12 12) u76 76),Z2162,Z2162⟩,⟨Z2749,Z6220,Z2749,Z2749⟩⟩,⟨⟨(R u80 Z709 80),Z3707,Z7309,(R u80 Z709 80)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z4470,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R Z2268 u12 12),(R (R Z5055 u12 12) u76 76),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u88 Z2885 88),(R (R Z6597 u64 64) u128 128),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u93 Z1083 93),Z3878,Z7552,(R u93 Z1083 93)⟩,⟨Z1848,Z4688,Z1848,Z1848⟩,⟨(R u45 Z2395 45),Z5437,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3024,Z6770,Z3024,Z3024⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3051,Z6842,(R u65 Z20 65)⟩,⟨Z1164,(R Z3990 u72 72),Z7688,Z1164⟩,⟨Z1868,Z4732,Z1868,Z1868⟩,⟨(R Z2482 u128 128),Z5576,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u84 Z183 84),Z3320,(R (R Z7033 u64 64) u128 128),(R u84 Z183 84)⟩,⟨Z1383,(R (R Z4094 u12 12) u76 76),(R (R Z7829 u64 64) u128 128),Z1383⟩,⟨(R u39 Z2039 39),(R (R Z4907 u12 12) u76 76),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u113 Z2615 113),(R (R Z6027 u64 64) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z476,Z3543,(R (R Z7144 u64 64) u128 128),Z476⟩,⟨(R u29 Z1501 29),(R Z4246 u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2189,(R (R Z4998 u12 12) u76 76),Z2189,Z2189⟩,⟨Z2782,Z6416,Z2782,Z2782⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3758,Z7354,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1751,Z4547,Z1751,Z1751⟩,⟨(R u45 Z2312 45),Z5148,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2961,(R (R Z6651 u64 64) u128 128),Z2961,Z2961⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3086,(R (R Z6868 u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z1200,(R Z4014 u72 72),Z7734,Z1200⟩,⟨Z1937,(R (R (R Z4750 u12 12) u72 72) u76 76),Z1937,Z1937⟩,⟨(R u113 Z2513 113),Z5702,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z262,Z3357,Z7062,Z262⟩,⟨Z1410,(R (R Z4115 u12 12) u76 76),Z1410,Z1410⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R (R Z4928 u12 12) u76 76) u79 79),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u84 Z2661 84),(R (R Z6100 u64 64) u128 128),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z524,Z3619,(R (R Z7166 u64 64) u128 128),Z524⟩,⟨(R u93 Z1533 93),Z4364,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2229,(R (R Z5016 u12 12) u76 76),Z2229,Z2229⟩,⟨Z2815,Z6520,Z2815,Z2815⟩⟩,⟨⟨(R u84 Z970 84),Z3811,(R (R Z7391 u64 64) u128 128),(R u84 Z970 84)⟩,⟨(R Z1814 u103 103),Z4599,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2329,(R Z5223 u79 79),Z2329,Z2329⟩,⟨Z2986,(R (R Z6699 u64 64) u128 128),Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u109 (R u93 Z3141 93) 109),Z6903,(R u65 Z70 65)⟩,⟨(R u93 Z1292 93),(R Z4044 u72 72),(R (R Z7765 u64 64) u128 128),(R u93 Z1292 93)⟩,⟨Z1962,(R Z4803 u72 72),Z1962,Z1962⟩,⟨(R u49 Z2530 49),Z5811,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z300,Z3451,Z7096,Z300⟩,⟨Z1452,Z4156,Z1452,Z1452⟩,⟨Z2145,(R (R Z4961 u12 12) u76 76),Z2145,Z2145⟩,⟨(R u113 Z2708 113),Z6164,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3672,Z7259,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1583 93),Z4422,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2245,(R (R Z5042 u12 12) u76 76),Z2245,Z2245⟩,⟨Z2852,(R (R Z6568 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),Z3854,Z7524,(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1831,Z4659,Z1831,Z1831⟩,⟨(R u109 Z2361 109),(R Z5294 u79 79),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3003,Z6743,Z3003,Z3003⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3211,Z6995,(R u65 Z125 65)⟩,⟨Z1353,(R (R Z4068 u12 12) u76 76),Z7797,Z1353⟩,⟨(R u39 Z1993 39),(R Z4842 u72 72),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u49 Z2577 49),Z5988,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z360,Z3495,Z7125,Z360⟩,⟨(R u93 Z1485 93),(R Z4206 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2170,(R (R Z4978 u12 12) u76 76),Z2170,Z2170⟩,⟨Z2759,Z6244,Z2759,Z2759⟩⟩,⟨⟨(R Z746 u16 16),Z3715,Z7321,(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4506,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2273,Z5088,Z2273,Z2273⟩,⟨(R u49 Z2901 49),Z6602,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z1102,Z3882,(R (R Z7563 u64 64) u128 128),Z1102⟩,⟨Z1852,Z4703,Z1852,Z1852⟩,⟨(R u109 Z2409 109),Z5464,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3030,(R (R Z6778 u64 64) u128 128),Z3030,Z3030⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3056,Z6848,(R u65 Z24 65)⟩,⟨(R Z1170 u24 24),(R Z3995 u72 72),(R (R Z7704 u64 64) u128 128),(R Z1170 u24 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R (R Z4737 u12 12) u72 72) u76 76),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2494 49),Z5586,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3327,Z7044,(R u65 Z221 65)⟩,⟨Z1393,(R (R Z4100 u12 12) u76 76),(R (R Z7836 u64 64) u128 128),Z1393⟩,⟨Z2044,(R (R Z4912 u12 12) u76 76),Z2044,Z2044⟩,⟨Z2628,Z6036,Z2628,Z2628⟩⟩,⟨⟨Z491,Z3581,Z7148,Z491⟩,⟨(R u29 Z1505 29),(R Z4251 u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2199,(R (R Z5002 u12 12) u76 76),Z2199,Z2199⟩,⟨Z2786,Z6432,Z2786,Z2786⟩⟩,⟨⟨(R u84 Z920 84),Z3762,Z7364,(R u84 Z920 84)⟩,⟨Z1761,Z4563,Z1761,Z1761⟩,⟨(R u109 Z2316 109),Z5164,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2969,Z6664,Z2969,Z2969⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3093,Z6874,(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1232 84) 88),(R Z4023 u72 72),Z7741,(R u88 (R u84 Z1232 84) 88)⟩,⟨Z1945,(R Z4765 u72 72),Z1945,Z1945⟩,⟨(R u113 Z2517 113),Z5742,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z270,Z3375,(R (R Z7067 u64 64) u128 128),Z270⟩,⟨Z1414,(R (R Z4120 u12 12) u76 76),Z1414,Z1414⟩,⟨(R u45 Z2084 45),(R (R (R Z4933 u12 12) u76 76) u79 79),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2665,Z6120,Z2665,Z2665⟩⟩,⟨⟨Z531,Z3635,(R (R Z7172 u64 64) u128 128),Z531⟩,⟨Z1553,Z4375,Z1553,Z1553⟩,⟨Z2233,(R (R Z5020 u12 12) u76 76),Z2233,Z2233⟩,⟨Z2822,(R (R Z6532 u64 64) u128 128),Z2822,Z2822⟩⟩,⟨⟨Z988,Z3826,Z7490,Z988⟩,⟨Z1819,Z4607,Z1819,Z1819⟩,⟨(R u45 Z2333 45),(R Z5232 u79 79),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z2990,(R (R Z6708 u64 64) u128 128),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3158,(R (R Z6931 u64 64) u128 128),(R u1 Z90 1)⟩,⟨Z1307,(R (R Z4050 u12 12) u76 76),Z7770,Z1307⟩,⟨Z1968,(R Z4816 u72 72),Z1968,Z1968⟩,⟨(R u113 Z2550 113),Z5852,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u39 Z309 39),Z3456,Z7100,(R u39 Z309 39)⟩,⟨(R u29 Z1468 29),Z4176,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2151,(R (R Z4965 u12 12) u76 76),Z2151,Z2151⟩,⟨(R u113 Z2720 113),Z6172,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3679,(R (R Z7271 u64 64) u128 128),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1604 u79 79),Z4444,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2253,(R (R Z5046 u12 12) u76 76),Z2253,Z2253⟩,⟨(R (R Z2866 u24 24) u64 64),Z6576,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u84 Z1039 84),Z3861,Z7533,(R u84 Z1039 84)⟩,⟨Z1835,Z4667,Z1835,Z1835⟩,⟨(R u109 Z2365 109),(R Z5302 u79 79),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3011,(R (R Z6747 u64 64) u128 128),Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3235 u64 64),Z7009,(R u65 Z130 65)⟩,⟨Z1357,(R (R Z4074 u12 12) u76 76),Z7803,Z1357⟩,⟨(R u39 Z2001 39),(R Z4859 u72 72),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u49 Z2587 49),Z5998,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3503,Z7129,(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1489 93),(R Z4215 u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2176,(R (R Z4982 u12 12) u76 76),Z2176,Z2176⟩,⟨Z2769,Z6268,Z2769,Z2769⟩⟩,⟨⟨(R u80 Z819 80),Z3722,Z7325,(R u80 Z819 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4514,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2280,Z5098,Z2280,Z2280⟩,⟨(R u113 Z2928 113),Z6616,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z1119 u24 24),Z3886,Z7588,(R Z1119 u24 24)⟩,⟨Z1856,Z4712,Z1856,Z1856⟩,⟨(R Z2456 u64 64),Z5498,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3034,Z6803,Z3034,Z3034⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34460 ok34460)
