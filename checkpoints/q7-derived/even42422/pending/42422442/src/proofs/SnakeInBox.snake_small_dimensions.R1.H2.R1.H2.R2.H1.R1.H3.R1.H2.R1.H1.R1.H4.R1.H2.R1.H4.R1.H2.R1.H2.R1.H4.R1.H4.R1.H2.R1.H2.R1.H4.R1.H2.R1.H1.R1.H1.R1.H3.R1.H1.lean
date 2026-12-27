import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s26467 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 95667175669776) (lf 57349) (lf 57349)) (node (lf 132503030849705) (lf 10402037768) (lf 132503030849705) (lf 132503030849705)) (node (lf 46734814781461) (lf 1062977062656868360) (lf 46734814781461) (lf 46734814781461)) (lf 141303419347177)) (node (node (lf 95117487743115) (lf 116559775957036) (lf 95117487743115) (lf 95117487743115)) (node (lf 417835) (lf 16845766676) (lf 417835) (lf 417835)) (node (lf 8389402717) (lf 127555160834070) (lf 8389402717) (lf 8389402717)) (lf 2072701)) (node (node (lf 1269907) (lf 2080894) (lf 1269907) (lf 1269907)) (node (lf 2105537) (lf 127555161251944) (lf 2105537) (lf 2105537)) (node (lf 15906676933) (lf 17181311056) (lf 15906676933) (lf 15906676933)) (lf 3244303)) (node (node (lf 3154485291) (lf 116559775957036) (lf 3154485291) (lf 3154485291)) (node (lf 15570903238) (lf 1130534363923857512) (lf 15570903238) (lf 15570903238)) (lf 110016382146554406048989228) (lf 3457357))) (node (node (node (lf 4630585349) (lf 7527046280379342618640) (lf 4630585349) (lf 4630585349)) (node (lf 12282405043) (lf 16845045768) (lf 12282405043) (lf 12282405043)) (node (lf 65427317923927) (lf 96766419140620) (lf 65427317923927) (lf 65427317923927)) (lf 16577880275)) (node (node (lf 81604190059559036492267526) (lf 117659824472116) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 2056347) (lf 127553751547926) (lf 2056347) (lf 2056347)) (node (lf 15101321431) (lf 1044931881579905060) (lf 15101321431) (lf 15101321431)) (lf 115457101795695841518534718)) (node (node (lf 29140078370853) (lf 6715389554328785485864) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111747289221) (lf 138001863278660) (lf 117111747289221) (lf 117111747289221)) (node (lf 6912794663) (lf 140750642348100) (lf 6912794663) (lf 6912794663)) (lf 3473695)) (node (node (lf 11068532857727317475340) (lf 7822284278442500816950) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827885064449117683724) (lf 140754334629998) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 130307497500845) (lf 3375457))) (node (node (node (lf 1543626759) (lf 9371864802941729341456) (lf 1543626759) (lf 1543626759)) (node (lf 1098981675319574692) (lf 1130494775330652172) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 53332287348821) (lf 96766552883214) (lf 53332287348821) (lf 53332287348821)) (lf 1135041812513980628)) (node (node (lf 44531361898509) (lf 117660629778496) (lf 44531361898509) (lf 44531361898509)) (node (lf 1564735) (lf 1071946881670430756) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315920) (lf 140748494864420) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 141304224555201)) (node (node (lf 1368103) (lf 7896071247040891846696) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 108862053744710) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807456308923179341512744) (lf 130849266401360) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3391789)) (node (node (lf 8707709976289488486564) (lf 9298122889031309770816) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040681615) (lf 91265370996744) (lf 16040681615) (lf 16040681615)) (lf 13503584177088541573166) (lf 3195245))) (node (node (node (lf 9740205152083120300038) (lf 138549069316126) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 12953510069) (lf 85221680775182) (lf 12953510069) (lf 12953510069)) (node (lf 1810635) (lf 11811815444) (lf 1810635) (lf 1810635)) (lf 140204310323383)) (node (node (lf 115460667555987) (lf 138552156323916) (lf 115460667555987) (lf 115460667555987)) (node (lf 17114325175) (lf 1062940781927301158) (lf 17114325175) (lf 17114325175)) (node (lf 1876069) (lf 140748629082150) (lf 1876069) (lf 1876069)) (lf 3350935)) (node (node (lf 57727112241189) (lf 8855392010868080934952) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259986953) (lf 138004682096720) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 1108015258624950360) (lf 16040960235) (lf 16040960235)) (lf 3506497)) (node (node (lf 96218744414351) (lf 8855392030659290234956) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750363153) (lf 140750642249736) (lf 53331750363153) (lf 53331750363153)) (lf 16040911023) (lf 3449251)))) (node (node (node (node (lf 1161938600137375748) (lf 112159850332176) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 132503030833321) (lf 90170355646472) (lf 132503030833321) (lf 132503030833321)) (node (lf 64327135043605) (lf 1108015258624950280) (lf 64327135043605) (lf 64327135043605)) (lf 1153054011731837160)) (node (node (lf 112709673787525) (lf 138550008840236) (lf 112709673787525) (lf 112709673787525)) (node (lf 1548459) (lf 127553751547924) (lf 1548459) (lf 1548459)) (node (lf 15101305037) (lf 135247849717782) (lf 15101305037) (lf 15101305037)) (lf 141304224719069)) (node (node (lf 10551960982613777399830) (lf 92369580261406) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11953940565911115726917) (lf 130853696135278) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 15369543845) (lf 134152230699096) (lf 15369543845) (lf 15369543845)) (lf 3522833)) (node (node (lf 11745468587) (lf 7084369475098456277038) (lf 11745468587) (lf 11745468587)) (node (lf 15772262603) (lf 1130538761970434152) (lf 15772262603) (lf 15772262603)) (lf 132507057873069) (lf 3244369))) (node (node (node (lf 2483200005) (lf 7379562399781945344016) (lf 2483200005) (lf 2483200005)) (node (lf 16308953267) (lf 138004547862536) (lf 16308953267) (lf 16308953267)) (node (lf 65426781003799) (lf 140749300662284) (lf 65426781003799) (lf 65426781003799)) (lf 2007157)) (node (node (lf 96216999387271) (lf 139650057355316) (lf 96216999387271) (lf 96216999387271)) (node (lf 4362575917) (lf 17181925398) (lf 4362575917) (lf 4362575917)) (node (lf 17114587351) (lf 1107982276363206692) (lf 17114587351) (lf 17114587351)) (lf 9445881521099734106334)) (node (node (lf 10773348923201055662084) (lf 7895981175048344272936) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 954875284611965060) (lf 1130531062973005892) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15638257831) (lf 9076861041537218084932) (lf 15638257831) (lf 15638257831)) (lf 3227941)) (node (node (lf 97318390292621) (lf 7896161326730020814902) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 1098955282677071880) (lf 112713566560397) (lf 112713566560397)) (lf 8855504637150434525356) (lf 3514795))) (node (node (node (lf 4764917767) (lf 131951059927056) (lf 4764917767) (lf 4764917767)) (node (lf 65425170161703) (lf 1130511268005314572) (lf 65425170161703) (lf 65425170161703)) (node (lf 1549287205854937160) (lf 882802293517877262) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 9298262528114529304756)) (node (node (lf 1225023080250851340) (lf 139650862661696) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 8523358271) (lf 140754334023716) (lf 8523358271) (lf 8523358271)) (node (lf 140752589668572) (lf 9076843009546522525732) (lf 140752589668572) (lf 140752589668572)) (lf 9482770506746634698944)) (node (node (lf 10847144912192706764806) (lf 7822320299542938452008) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 15503777927) (lf 1062958374113345606) (lf 15503777927) (lf 15503777927)) (node (lf 132506789404873) (lf 1062977062656868432) (lf 132506789404873) (lf 132506789404873)) (lf 3457327)) (node (node (lf 8707709976289488437388) (lf 7822338331533634011208) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122059348295822) (lf 11811815432) (lf 122059348295822) (lf 122059348295822)) (lf 132507192090799) (lf 3211631))) (node (node (node (lf 2885804043) (lf 109962437656616) (lf 2885804043) (lf 2885804043)) (node (lf 1499305) (lf 138000521609230) (lf 1499305) (lf 1499305)) (node (lf 1827019) (lf 5906235412) (lf 1827019) (lf 1827019)) (lf 1144050111280365750)) (node (node (lf 30238650327059) (lf 1736788) (lf 30238650327059) (lf 30238650327059)) (node (lf 9371810785588483047582) (lf 1098969578946330662) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7047258149) (lf 1153049059096592422) (lf 7047258149) (lf 7047258149)) (lf 3514795)) (node (node (lf 1333122667058069512) (lf 131952670539816) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 57730333745221) (lf 17181925456) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943787) (lf 9076870070726705397868) (lf 16040943787) (lf 16040943787)) (lf 3195205)) (node (node (lf 7010555477762724118670) (lf 139651667968076) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12396644407632368042000) (lf 1062958370958917640) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 62129856946281) (lf 3391869)))) (node (node (node (node (lf 1138823) (lf 138548129792016) (lf 1138823) (lf 1138823)) (node (lf 7084346957107568115856) (lf 11812429832) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 120960574963908) (lf 96766418665484) (lf 120960574963908) (lf 120960574963908)) (lf 1153054011731804336)) (node (node (lf 918813498284261508) (lf 117659421818926) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1564843) (lf 134150821412884) (lf 1564843) (lf 1564843)) (node (lf 16980353229) (lf 747687703466000420) (lf 16980353229) (lf 16980353229)) (lf 9445872513900345131228)) (node (node (lf 1302673) (lf 9371729702649489375262) (lf 1302673) (lf 1302673)) (node (lf 11953940565911115702276) (lf 138005085290612) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7986815079) (lf 1071986465498316908) (lf 7986815079) (lf 7986815079)) (lf 3162391)) (node (node (lf 15772016811) (lf 7896071250339426730030) (lf 15772016811) (lf 15772016811)) (node (lf 15772246155) (lf 1130537662727225452) (lf 15772246155) (lf 15772246155)) (lf 139104396091621) (lf 3178841))) (node (node (node (lf 13221601413) (lf 7527172381168909221904) (lf 13221601413) (lf 13221601413)) (node (lf 29140480991253) (lf 135250333057032) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116164807) (lf 1044912086343876620) (lf 135804116164807) (lf 135804116164807)) (lf 13724904574675183108148)) (node (node (lf 10671480971) (lf 116560447045686) (lf 10671480971) (lf 10671480971)) (node (lf 8389107757) (lf 138000521789476) (lf 8389107757) (lf 8389107757)) (node (lf 17114587295) (lf 891802891542118436) (lf 17114587295) (lf 17114587295)) (lf 9408965512754617893054)) (node (node (lf 125905692598437) (lf 7379481348182792060968) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 1130534361507938372) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 1107994367903793222) (lf 16577781959) (lf 16577781959)) (lf 3162407)) (node (node (lf 103915728511141) (lf 9298059838636526469184) (lf 103915728511141) (lf 103915728511141)) (node (lf 1062970472097464516) (lf 127550328324104) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1957999) (lf 3309923))) (node (node (node (lf 13356032135) (lf 98966650126366) (lf 13356032135) (lf 13356032135)) (node (lf 12282388647) (lf 1044920335097200652) (lf 12282388647) (lf 12282388647)) (node (lf 761939) (lf 1098975075632054286) (lf 761939) (lf 761939)) (lf 65428660084791)) (node (node (lf 97316511015053) (lf 131954818023496) (lf 97316511015053) (lf 97316511015053)) (node (lf 4228243487) (lf 1130511269750145062) (lf 4228243487) (lf 4228243487)) (node (lf 1594336947366314084) (lf 96768163971110) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3187075)) (node (node (lf 100617059360903) (lf 9298059825442386935848) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166964805) (lf 1130538759688732742) (lf 48933166964805) (lf 48933166964805)) (node (lf 132506789159081) (lf 1108015258624950352) (lf 132506789159081) (lf 132506789159081)) (lf 3391803)) (node (node (lf 61026049777679) (lf 9371864833728054919240) (lf 61026049777679) (lf 61026049777679)) (node (lf 1071978770662473870) (lf 134152230699016) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 17114734831) (lf 3375473))) (node (node (node (lf 11476787339) (lf 138549740404776) (lf 11476787339) (lf 11476787339)) (node (lf 1581225) (lf 1044920335231418382) (lf 1581225) (lf 1581225)) (node (lf 2056403) (lf 1108015258624950292) (lf 2056403) (lf 2056403)) (lf 9372058511608756486326)) (node (node (lf 10256632915856606773254) (lf 1753174) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 175926223028284) (lf 107763951951940) (lf 175926223028284) (lf 175926223028284)) (node (lf 7852564549) (lf 108863462965318) (lf 7852564549) (lf 7852564549)) (lf 3211529)) (node (node (lf 128104984289447) (lf 7084360466799689891884) (lf 128104984289447) (lf 128104984289447)) (node (lf 48933703852041) (lf 138004547862616) (lf 48933703852041) (lf 48933703852041)) (lf 68726792478797) (lf 3342661)) (node (node (lf 8781505959783715618958) (lf 139652339056726) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430150867) (lf 129749620490248) (lf 14430150867) (lf 14430150867)) (lf 1657386792662171728) (lf 3539325)))) (node (node (node (node (lf 1089541) (lf 86871082516496) (lf 1089541) (lf 1089541)) (node (lf 8855301943827363070096) (lf 138001997414408) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 134155184283844) (lf 792724803277864972) (lf 134155184283844) (lf 134155184283844)) (lf 7986896947)) (node (node (lf 918828891648401540) (lf 139649654702126) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1466523) (lf 137999849668630) (lf 1466523) (lf 1466523)) (node (lf 6510338079) (lf 882802294994272292) (lf 6510338079) (lf 6510338079)) (lf 9335178535360133824700)) (node (node (lf 1843345) (lf 116558836432926) (lf 1843345) (lf 1843345)) (node (lf 125908377215173) (lf 17181925552) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927751) (lf 891820484265033796) (lf 7449927751) (lf 7449927751)) (lf 3326231)) (node (node (lf 59926403915789) (lf 9298023803242437673012) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162629) (lf 1130538762238869612) (lf 59928820162629) (lf 59928820162629)) (lf 139104396091565) (lf 3359067))) (node (node (node (lf 1006706695) (lf 9298059812248247402512) (lf 1006706695) (lf 1006706695)) (node (lf 134702322573477) (lf 1130481581190922252) (lf 134702322573477) (lf 134702322573477)) (node (lf 135254830145746) (lf 1098955282677694476) (lf 135254830145746) (lf 135254830145746)) (lf 139104664461525)) (node (node (lf 11745353871) (lf 138550679928886) (lf 11745353871) (lf 11745353871)) (node (lf 12685058221) (lf 1044925283906158628) (lf 12685058221) (lf 12685058221)) (node (lf 12986944728738600517712) (lf 1062939679261327396) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141304358904033)) (node (node (lf 1026919682631073957) (lf 7822239234749645635624) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1468229559387742214) (lf 1130538759554515012) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 1908841) (lf 140750776631366) (lf 1908841) (lf 1908841)) (lf 3309863)) (node (node (lf 130304007577741) (lf 9298077853035035983936) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854107422429315212) (lf 1098968476816801800) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 69826438291503) (lf 3228009))) (node (node (node (lf 9740061023700435124228) (lf 112160789856286) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16577388711) (lf 1071941932861472780) (lf 16577388711) (lf 16577388711)) (node (lf 778315) (lf 9076861011850404134926) (lf 778315) (lf 778315)) (lf 140204310421719)) (node (node (lf 1204243) (lf 116561923440716) (lf 1204243) (lf 1204243)) (node (lf 12953575583) (lf 91269867700262) (lf 12953575583) (lf 12953575583)) (node (lf 1925351) (lf 1098975077242667046) (lf 1925351) (lf 1925351)) (lf 3260675)) (node (node (lf 1035927981128999046) (lf 112161460944936) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 57729796874311) (lf 127553751547984) (lf 57729796874311) (lf 57729796874311)) (node (lf 1049465172316979368) (lf 140753863868496) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3375425)) (node (node (lf 105015240155303) (lf 9372026963314640552008) (lf 105015240155303) (lf 105015240155303)) (node (lf 62128917192781) (lf 107757508788232) (lf 62128917192781) (lf 62128917192781)) (lf 140203773485231) (lf 3309941))) (node (node (node (lf 42332338626571) (lf 100067101294636) (lf 42332338626571) (lf 42332338626571)) (node (lf 499755) (lf 1098963530759962638) (lf 499755) (lf 499755)) (node (lf 9224371956932425629850) (lf 91264834125846) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2072827)) (node (node (lf 10256777044239291965446) (lf 1835104) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1581247) (lf 11812429904) (lf 1581247) (lf 1581247)) (node (lf 16443580645) (lf 129754184122448) (lf 16443580645) (lf 16443580645)) (lf 3326217)) (node (node (lf 15637749925) (lf 7527091331768779194412) (lf 15637749925) (lf 15637749925)) (node (lf 128106595147973) (lf 138005084799064) (lf 128106595147973) (lf 128106595147973)) (lf 62129722466349) (lf 3293511)) (node (node (lf 97318524526737) (lf 85221546491912) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430134419) (lf 127550328864776) (lf 14430134419) (lf 14430134419)) (lf 132507192107185) (lf 3506559))))) (node (node (node (node (node (lf 155653) (lf 98965710602256) (lf 155653) (lf 155653)) (node (lf 106114751783057) (lf 16844488712) (lf 106114751783057) (lf 106114751783057)) (node (lf 64327403610181) (lf 1099005860212703240) (lf 64327403610181) (lf 64327403610181)) (lf 132507057856689)) (node (node (lf 112709673787531) (lf 117659287601196) (lf 112709673787531) (lf 112709673787531)) (node (lf 94905178124558540946620442) (lf 107762541953044) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369941) (lf 17181310998) (lf 8389369941) (lf 8389369941)) (lf 14020088513050675216444)) (node (node (lf 1269899) (lf 139654889193596) (lf 1269899) (lf 1269899)) (node (lf 17248559281) (lf 138004279984232) (lf 17248559281) (lf 17248559281)) (node (lf 15906676901) (lf 127555160834136) (lf 15906676901) (lf 15906676901)) (lf 3326223)) (node (node (lf 3020251147) (lf 117659287601196) (lf 3020251147) (lf 3020251147)) (node (lf 15570903236) (lf 1099005862830047336) (lf 15570903236) (lf 15570903236)) (lf 110016824868412175078228012) (lf 3539277))) (node (node (node (lf 1409392645) (lf 95667175669776) (lf 1409392645) (lf 1409392645)) (node (lf 12148170899) (lf 127553751547912) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254343) (lf 96766419206156) (lf 65426915254343) (lf 65426915254343)) (lf 16577880243)) (node (node (lf 9961448974183116652550) (lf 131953475846196) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9224227824150015983770) (lf 129752774836246) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843423) (lf 1062946280089419812) (lf 1843423) (lf 1843423)) (lf 141304358953199)) (node (node (lf 29140078338053) (lf 7084324435803647606824) (lf 29140078338053) (lf 29140078338053)) (node (lf 125907840311429) (lf 107762542116932) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040927463) (lf 1044942872669519940) (lf 16040927463) (lf 16040927463)) (lf 3490079)) (node (node (lf 11068532865973856059404) (lf 105565330604086) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100344827939109294114947084) (lf 140754334679156) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104127393965) (lf 3408225))) (node (node (node (lf 2617368583) (lf 116557896908816) (lf 2617368583) (lf 2617368583)) (node (lf 1499191) (lf 96767426265100) (lf 1499191) (lf 1499191)) (node (lf 53332287348809) (lf 78070694461454) (lf 53332287348809) (lf 53332287348809)) (lf 1135041812513980596)) (node (node (lf 44531361898505) (lf 131954281152576) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362592311) (lf 1130534359360454692) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401323098192) (lf 1044925280483475492) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 141303419248833)) (node (node (lf 30239724216359) (lf 105564391079976) (lf 30239724216359) (lf 30239724216359)) (node (lf 118210990497927) (lf 138001997561926) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282128667113555558440) (lf 134148203937872) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3457325)) (node (node (lf 8707655931444491223180) (lf 9298239982621621616704) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966907023) (lf 1098969576328445960) (lf 14966907023) (lf 14966907023)) (lf 13503584177088541540398) (lf 3244397))) (node (node (node (lf 9740205152083120300036) (lf 139648580960286) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1499317) (lf 747682759824424974) (lf 1499317) (lf 1499317)) (node (lf 2056413) (lf 11811880980) (lf 2056413) (lf 2056413)) (lf 140204310192311)) (node (node (lf 1243022085866012676) (lf 139651667968076) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 12819226783) (lf 1130533259983028262) (lf 12819226783) (lf 12819226783)) (node (lf 7315726437) (lf 1044926379995103270) (lf 7315726437) (lf 7315726437)) (lf 3416479)) (node (node (lf 57727112241161) (lf 116559507521576) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933703852101) (lf 138005084799056) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726091) (lf 140753863868504) (lf 15906726091) (lf 15906726091)) (lf 3522881)) (node (node (lf 131403384971431) (lf 9298113888429124780108) (lf 131403384971431) (lf 131403384971431)) (node (lf 62127843385361) (lf 108857020432392) (lf 62127843385361) (lf 62127843385361)) (lf 17114718383) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 116557896908816) (lf 1106053) (lf 1106053)) (node (lf 132504104607917) (lf 137999715434504) (lf 132504104607917) (lf 132504104607917)) (node (lf 134704470319301) (lf 792711609138135052) (lf 134704470319301) (lf 134704470319301)) (lf 9445818464107210014896)) (node (node (lf 112711552868493) (lf 139649520484396) (lf 112711552868493) (lf 112711552868493)) (node (lf 1548443) (lf 129752774836244) (lf 1548443) (lf 1548443)) (node (lf 16980386013) (lf 17180524566) (lf 16980386013) (lf 16980386013)) (lf 141304224719037)) (node (node (lf 10551960982613777399822) (lf 9371702681051725103134) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11953868503918762827780) (lf 130853695873134) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 9003074085041038983332) (lf 17181311064) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3195157)) (node (node (lf 11611234443) (lf 7379517380278345973806) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 140754334580840) (lf 13758980235) (lf 13758980235)) (lf 139104127639757) (lf 3359063))) (node (node (node (lf 4630683653) (lf 7527136352371890192400) (lf 4630683653) (lf 4630683653)) (node (lf 16308920467) (lf 130852286480392) (lf 16308920467) (lf 16308920467)) (node (lf 65426780905495) (lf 882782498147827724) (lf 65426780905495) (lf 65426780905495)) (lf 68727329415221)) (node (node (lf 9731956871) (lf 105565330604086) (lf 9731956871) (lf 9731956871)) (node (lf 8389140541) (lf 747687708499165220) (lf 8389140541) (lf 8389140541)) (node (lf 14967038111) (lf 140749300858916) (lf 14967038111) (lf 14967038111)) (lf 9445881521099734106302)) (node (node (lf 10773348927599102173188) (lf 94569274638376) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1026932878649892996) (lf 1062957274601717828) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16577847527) (lf 108857557385286) (lf 16577847527) (lf 16577847527)) (lf 3260709)) (node (node (lf 95119232770189) (lf 116560447045686) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306960629957) (lf 96766552817672) (lf 130306960629957) (lf 130306960629957)) (lf 9298240007368015970476) (lf 3539297))) (node (node (node (lf 4765048839) (lf 92369580261406) (lf 4765048839) (lf 4765048839)) (node (lf 65424633159703) (lf 85221547048972) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549291054346977352) (lf 96766553358350) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 1135041811574325428)) (node (node (lf 1225023080250851336) (lf 112163608428616) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 4228309039) (lf 96768164585510) (lf 4228309039) (lf 4228309039)) (node (lf 843877) (lf 1153049058962374692) (lf 843877) (lf 843877)) (lf 1157564758318907584)) (node (node (lf 10847144912193109417990) (lf 7896107275837910876200) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1035945575462789254) (lf 1130533262130511942) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 132506789388489) (lf 1099005860212703312) (lf 132506789388489) (lf 132506789388489)) (lf 3359031)) (node (node (lf 1433647) (lf 8855355999663247949896) (lf 1433647) (lf 1433647)) (node (lf 130855441318030) (lf 11811880968) (lf 130855441318030) (lf 130855441318030)) (lf 140203907735783) (lf 3285391))) (node (node (node (lf 5033287691) (lf 112161460944936) (lf 5033287691) (lf 5033287691)) (node (lf 12953493673) (lf 882790748645785614) (lf 12953493673) (lf 12953493673)) (node (lf 2056415) (lf 135247849717780) (lf 2056415) (lf 2056415)) (lf 1144050111280234678)) (node (node (lf 47830836371475) (lf 138552693194836) (lf 47830836371475) (lf 47830836371475)) (node (lf 1581121) (lf 1130537658029604902) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 9076861025044543668262) (lf 7852630117) (lf 7852630117)) (lf 3547567)) (node (node (lf 97318121824421) (lf 138549740404776) (lf 97318121824421) (lf 97318121824421)) (node (lf 48933166948361) (lf 127553751547992) (lf 48933166948361) (lf 48933166948361)) (node (lf 9224444023324234301610) (lf 9076897092324469669996) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3227973)) (node (node (lf 8781505959783715651750) (lf 138552693194836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396716465226405969936) (lf 140750776483848) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 62129856946257) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 139647641436176) (lf 1204359) (lf 1204359)) (node (lf 8855301943827497320616) (lf 16845766664) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 134155184283858) (lf 792723703766220812) (lf 134155184283858) (lf 134155184283858)) (lf 1153054011597586608)) (node (node (lf 7527046280383705464964) (lf 131953073193006) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1564827) (lf 135250333057044) (lf 1564827) (lf 1564827)) (node (lf 1135030266232471756) (lf 747687704002871332) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 9445872513900345131196)) (node (node (lf 1581215) (lf 105563719991326) (lf 1581215) (lf 1581215)) (node (lf 117111747322053) (lf 135251742646390) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274567) (lf 1108015262517346412) (lf 7047274567) (lf 7047274567)) (lf 3211543)) (node (node (lf 15771984011) (lf 7527172397661583638574) (lf 15771984011) (lf 15771984011)) (node (lf 1679437) (lf 1108015258624950299) (lf 1679437) (lf 1679437)) (lf 132507057823949) (lf 3211609))) (node (node (node (lf 13221798021) (lf 7896107262643771342864) (lf 13221798021) (lf 13221798021)) (node (lf 64324987297813) (lf 138005219033096) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804653068487) (lf 1071933684510752780) (lf 135804653068487) (lf 135804653068487)) (lf 139104664576213)) (node (node (lf 11745222795) (lf 117659958689846) (lf 11745222795) (lf 11745222795)) (node (lf 12953559221) (lf 1130512369127571492) (lf 12953559221) (lf 12953559221)) (node (lf 1843297) (lf 891802892078989348) (lf 1843297) (lf 1843297)) (lf 141304359002353)) (node (node (lf 99517413499013) (lf 7379508369780556333096) (lf 99517413499013) (lf 99517413499013)) (node (lf 1468220762355195910) (lf 1098986071620747332) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16577781927) (lf 140750776565830) (lf 16577781927) (lf 16577781927)) (lf 3211559)) (node (node (lf 97318390243469) (lf 9371846814931498893376) (lf 97318390243469) (lf 97318390243469)) (node (lf 990904631520952460) (lf 96768029392904) (lf 990904631520952460) (lf 990904631520952460)) (lf 62129856929839) (lf 3342691))) (node (node (node (lf 22541129293831) (lf 100066161770526) (lf 22541129293831) (lf 22541129293831)) (node (lf 16577388723) (lf 1130531059214909452) (lf 16577388723) (lf 16577388723)) (node (lf 761931) (lf 140749300678670) (lf 761931) (lf 761931)) (lf 69826975162455)) (node (node (lf 11879456911) (lf 1638472) (lf 11879456911) (lf 11879456911)) (node (lf 8523341871) (lf 1130512369261789222) (lf 8523341871) (lf 8523341871)) (node (lf 1892581) (lf 96768164036646) (lf 1892581) (lf 1892581)) (lf 3195139)) (node (node (lf 819750800968704134) (lf 9371846801737359360040) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 57729259987013) (lf 140754334302278) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080992019110461640) (lf 140753326932048) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3473723)) (node (node (lf 11142112669538808283150) (lf 117661166649416) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 53331750395977) (lf 135251742343176) (lf 53331750395977) (lf 53331750395977)) (lf 140203907735727) (lf 3457393))) (node (node (node (lf 13624270987) (lf 139649252048936) (lf 13624270987) (lf 13624270987)) (node (lf 105565331554472) (lf 1130531059349127182) (lf 105565331554472) (lf 105565331554472)) (node (lf 1728667) (lf 96768029392918) (lf 1728667) (lf 1728667)) (lf 2056315)) (node (node (lf 10256777031044682629126) (lf 138552827412566) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 175926223028284) (lf 138001864065092) (lf 175926223028284) (lf 175926223028284)) (node (lf 7852564517) (lf 108863463030854) (lf 7852564517) (lf 7852564517)) (lf 3227913)) (node (node (lf 15637749927) (lf 8855247897879028072492) (lf 15637749927) (lf 15637749927)) (node (lf 57729796874249) (lf 130852286480472) (lf 57729796874249) (lf 57729796874249)) (lf 68726792478765) (lf 3162439)) (node (node (lf 8781505959233624260750) (lf 139654889193596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309199059) (lf 134148203872264) (lf 16309199059) (lf 16309199059)) (lf 1657386792527921232) (lf 3359103)))) (node (node (node (node (lf 872488965) (lf 7379454313390888255504) (lf 872488965) (lf 872488965)) (node (lf 3691421747) (lf 10402529288) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 747674509326467084) (lf 1761367) (lf 1761367)) (lf 16577896691)) (node (node (lf 1171471) (lf 109963242962996) (lf 1171471) (lf 1171471)) (node (lf 2056371) (lf 11812429846) (lf 2056371) (lf 2056371)) (node (lf 8523604055) (lf 891809494249029668) (lf 8523604055) (lf 8523604055)) (lf 2089087)) (node (node (lf 1843393) (lf 117658348077086) (lf 1843393) (lf 1843393)) (node (lf 117111478853765) (lf 891820488761327684) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449927719) (lf 107758045757508) (lf 7449927719) (lf 7449927719)) (lf 3359007)) (node (node (lf 59927477723149) (lf 109963242962996) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535388872717) (lf 140753327317100) (lf 44535388872717) (lf 44535388872717)) (lf 132507057627309) (lf 3391835))) (node (node (node (lf 1543577607) (lf 8265060158517142978576) (lf 1543577607) (lf 1543577607)) (node (lf 12685058213) (lf 85221546557452) (lf 12685058213) (lf 12685058213)) (node (lf 135254360342726) (lf 9003056020057410568204) (lf 135254360342726) (lf 135254360342726)) (lf 139104664461493)) (node (node (lf 6420178585566483398790) (lf 139650191573046) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16980091061) (lf 1130531060825522212) (lf 16980091061) (lf 16980091061)) (node (lf 12986944728738600517712) (lf 1071946878650286116) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141304358904001)) (node (node (lf 1026915284316102788) (lf 7379562412976084877352) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 14430052551) (lf 140754334285892) (lf 14430052551) (lf 14430052551)) (node (lf 62129453998121) (lf 9076861042636729712710) (lf 62129453998121) (lf 62129453998121)) (lf 3326247)) (node (node (lf 103915460010125) (lf 116561118134336) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062970472097415308) (lf 140748494503944) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 13503584177088541573222) (lf 3309929))) (node (node (node (lf 9740205138888510980100) (lf 117658348077086) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 135801968418983) (lf 1098963530625744908) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608356753915930) (lf 96768029392916) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 140204310421687)) (node (node (lf 1543675923) (lf 117661435084876) (lf 1543675923) (lf 1543675923)) (node (lf 17114341567) (lf 137999850078246) (lf 17114341567) (lf 17114341567)) (node (lf 1990887) (lf 140749300875302) (lf 1990887) (lf 1990887)) (lf 3293443)) (node (node (lf 1035927981531652230) (lf 9298077839840896450600) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535120453641) (lf 138004279394384) (lf 44535120453641) (lf 44535120453641)) (node (lf 1080992019110232232) (lf 1062977062656868440) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3408193)) (node (node (lf 97318524477583) (lf 138551887888456) (lf 97318524477583) (lf 97318524477583)) (node (lf 53331750395921) (lf 107758045659144) (lf 53331750395921) (lf 53331750395921)) (lf 16040943791) (lf 3252619))) (node (node (node (lf 24740152582149) (lf 105564659515436) (lf 24740152582149) (lf 24740152582149)) (node (lf 499739) (lf 10402054164) (lf 499739) (lf 499739)) (node (lf 1810525) (lf 1044926379994693654) (lf 1810525) (lf 1810525)) (lf 2089211)) (node (node (lf 1269787) (lf 1966192) (lf 1269787) (lf 1269787)) (node (lf 12953559217) (lf 16845766736) (lf 12953559217) (lf 12953559217)) (node (lf 15638241477) (lf 130853695766608) (lf 15638241477) (lf 15638241477)) (lf 3195149)) (node (node (lf 15637815465) (lf 7896071249239915102252) (lf 15637815465) (lf 15637815465)) (node (lf 127556839325892) (lf 17181925464) (lf 127556839325892) (lf 127556839325892)) (lf 68726792429645) (lf 3342663)) (node (node (lf 132503030849709) (lf 137998104625160) (lf 132503030849709) (lf 132503030849709)) (node (lf 16309182611) (lf 129749620555784) (lf 16309182611) (lf 16309182611)) (lf 141303419363561) (lf 3539327))))) (node (node (node (node (node (lf 155655) (lf 105562780467216) (lf 155655) (lf 155655)) (node (lf 132504104607919) (lf 10402054152) (lf 132504104607919) (lf 132504104607919)) (node (lf 48933972254741) (lf 1108013059601661960) (lf 48933972254741) (lf 48933972254741)) (lf 141303419347121)) (node (node (lf 112711552835723) (lf 131952938975276) (lf 112711552835723) (lf 112711552835723)) (node (lf 1564861) (lf 16844980244) (lf 1564861) (lf 1564861)) (node (lf 8389369933) (lf 108857020432406) (lf 8389369933) (lf 8389369933)) (lf 14020088513050138345532)) (node (node (lf 1302559) (lf 6346436652957855711262) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 129754184507500) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 129754184122456) (lf 16443547845) (lf 16443547845)) (lf 3457297)) (node (node (lf 7181017131) (lf 131952938975276) (lf 7181017131) (lf 7181017131)) (node (lf 1663051) (lf 1130537662458789992) (lf 1663051) (lf 1663051)) (lf 139104396091627) (lf 3178833))) (node (node (node (lf 2483134469) (lf 98965710602256) (lf 2483134469) (lf 2483134469)) (node (lf 16308936883) (lf 138004279394312) (lf 16308936883) (lf 16308936883)) (node (lf 48934106488855) (lf 1098975075497836556) (lf 48934106488855) (lf 48934106488855)) (lf 16309182643)) (node (node (lf 96216999387275) (lf 1474612) (lf 96216999387275) (lf 96216999387275)) (node (lf 1548349) (lf 134150821412886) (lf 1548349) (lf 1548349)) (node (lf 17114603743) (lf 1071953479344177188) (lf 17114603743) (lf 17114603743)) (lf 141304358953183)) (node (node (lf 55528894341157) (lf 7379472340983537303592) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182341) (lf 138001863344196) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577798375) (lf 1062957271447437380) (lf 16577798375) (lf 16577798375)) (lf 3178789)) (node (node (lf 11068532865973856010252) (lf 7896107283534492270646) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100344827939109294114897932) (lf 140754334695542) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 9298240007368016167116) (lf 3473761))) (node (node (node (lf 4764852231) (lf 117657408552976) (lf 4764852231) (lf 4764852231)) (node (lf 65424633258023) (lf 138000521592844) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287332425) (lf 738668409583337486) (lf 53332287332425) (lf 53332287332425)) (lf 1135041812513849524)) (node (node (lf 44531361882121) (lf 1572928) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362592303) (lf 1130537657895387172) (lf 4362592303) (lf 4362592303)) (node (lf 17248821471) (lf 1071946878650351652) (lf 17248821471) (lf 17248821471)) (lf 1157564759124345024)) (node (node (lf 10846928735012546469894) (lf 9298023796645367906344) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 15503909063) (lf 1044943975603830854) (lf 15503909063) (lf 15503909063)) (node (lf 13282160193960348811304) (lf 135247849783376) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3522861)) (node (node (lf 8707709976289488486540) (lf 138551351017536) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040648847) (lf 140748628738056) (lf 16040648847) (lf 16040648847)) (lf 140203907735787) (lf 3309933))) (node (node (node (lf 1138699) (lf 98967321215016) (lf 1138699) (lf 1138699)) (node (lf 12953510057) (lf 1130494775464869902) (lf 12953510057) (lf 12953510057)) (node (lf 1810587) (lf 127555160834068) (lf 1810587) (lf 1810587)) (lf 135805189939383)) (node (node (lf 1243039678052057092) (lf 117661971955796) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 17114325167) (lf 1071947981182058534) (lf 17114325167) (lf 17114325167)) (node (lf 7852597349) (lf 9003056034351061729318) (lf 7852597349) (lf 7852597349)) (lf 3449251)) (node (node (lf 57727112224777) (lf 9298113868637915480104) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874309) (lf 138005219033168) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726059) (lf 9076861061328427384936) (lf 15906726059) (lf 15906726059)) (lf 3547567)) (node (node (lf 131403384971407) (lf 9298167931624653324364) (lf 131403384971407) (lf 131403384971407)) (node (lf 62128917192721) (lf 108857557303304) (lf 62128917192721) (lf 62128917192721)) (lf 9372026984762366017710) (lf 3219847)))) (node (node (node (node (lf 1138821) (lf 131951059927056) (lf 1138821) (lf 1138821)) (node (lf 132503030833297) (lf 91269867290632) (lf 132503030833297) (lf 132503030833297)) (node (lf 134705007206597) (lf 96766418649100) (lf 134705007206597) (lf 134705007206597)) (lf 1085498367919587504)) (node (node (lf 112711552835717) (lf 109962840309806) (lf 112711552835717) (lf 112711552835717)) (node (lf 2056381) (lf 138004547862548) (lf 2056381) (lf 2056381)) (node (lf 14832804045) (lf 1108015258624950294) (lf 14832804045) (lf 14832804045)) (lf 141304224653533)) (node (node (lf 12819095695) (lf 94568603549726) (lf 12819095695) (lf 12819095695)) (node (lf 11953940561512800755716) (lf 138004682637422) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1892455) (lf 1062977067220303976) (lf 1892455) (lf 1892455)) (lf 3277077)) (node (node (lf 15772000427) (lf 9371765740242601426990) (lf 15772000427) (lf 15772000427)) (node (lf 1925323) (lf 1071986464089030764) (lf 1925323) (lf 1925323)) (lf 139104127639725) (lf 3424599))) (node (node (node (lf 4630814725) (lf 8855301925681393827856) (lf 4630814725) (lf 4630814725)) (node (lf 1089971177462849682) (lf 138004682096648) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 103367511432038939215151174) (lf 1153029266142167052) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 68727329300533)) (node (node (lf 10671497359) (lf 109963377180726) (lf 10671497359) (lf 10671497359)) (node (lf 4094074925) (lf 1130494776941264932) (lf 4094074925) (lf 4094074925)) (node (lf 2089183) (lf 882795692287361060) (lf 2089183) (lf 2089183)) (lf 9445881521099733975230)) (node (node (lf 99517413531813) (lf 9371720700947792756776) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026937276696404100) (lf 1130533261996294212) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16040911047) (lf 1044943972181082182) (lf 16040911047) (lf 16040911047)) (lf 3309861)) (node (node (lf 130303739125925) (lf 7527172407557188288576) (lf 130303739125925) (lf 130303739125925)) (node (lf 121509793800333) (lf 11811323912) (lf 121509793800333) (lf 121509793800333)) (lf 9298226494919463764140) (lf 3162467))) (node (node (node (lf 11208351879) (lf 94568603549726) (lf 11208351879) (lf 11208351879)) (node (lf 11437512784544503578662) (lf 137998105182220) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1549291054346960968) (lf 96766553423886) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 2023543)) (node (node (lf 1225023080250834952) (lf 116561655005256) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 4228309023) (lf 138000521805862) (lf 4228309023) (lf 4228309023)) (node (lf 942181) (lf 9076861023945032040484) (lf 942181) (lf 942181)) (lf 1157563658807279808)) (node (node (lf 100617059377319) (lf 8855337967672552390696) (lf 100617059377319) (lf 100617059377319)) (node (lf 1646665) (lf 1130534361642156102) (lf 1646665) (lf 1646665)) (node (lf 132506789388457) (lf 1108013059601662032) (lf 132506789388457) (lf 132506789388457)) (lf 3424567)) (node (node (lf 25841409253391) (lf 112163608428616) (lf 25841409253391) (lf 25841409253391)) (node (lf 130856783528078) (lf 127555160834056) (lf 130856783528078) (lf 130856783528078)) (lf 16175194343) (lf 3309935))) (node (node (node (lf 9597722763) (lf 116559507521576) (lf 9597722763) (lf 9597722763)) (node (lf 1581237) (lf 1130511268139532302) (lf 1581237) (lf 1581237)) (node (lf 1826971) (lf 17180524564) (lf 1826971) (lf 1826971)) (lf 1112522164304265398)) (node (node (lf 47830836371463) (lf 139652204838996) (lf 47830836371463) (lf 47830836371463)) (node (lf 175926223028284) (lf 1130538757541249062) (lf 175926223028284) (lf 175926223028284)) (node (lf 7315693637) (lf 107763951337540) (lf 7315693637) (lf 7315693637)) (lf 3383707)) (node (node (lf 11342766245) (lf 139649252048936) (lf 11342766245) (lf 11342766245)) (node (lf 57729259970569) (lf 138004279394392) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 1153056760375722092) (lf 1941613) (lf 1941613)) (lf 3260741)) (node (node (lf 8781442908838841073806) (lf 139652204838996) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728595) (lf 5906235400) (lf 1728595) (lf 1728595)) (lf 62129856913489) (lf 3473789)))) (node (node (node (node (lf 1204363) (lf 7379409277394614468624) (lf 1204363) (lf 1204363)) (node (lf 8855301943827497320592) (lf 107762541953032) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 134154714497220) (lf 738667310071709708) (lf 134154714497220) (lf 134154714497220)) (lf 1990771)) (node (node (lf 918828891648401546) (lf 1425454) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 2056383) (lf 17181925396) (lf 2056383) (lf 2056383)) (node (lf 6510338135) (lf 9002758795676143108132) (lf 6510338135) (lf 6510338135)) (lf 9445872513900345000124)) (node (node (lf 1843359) (lf 112160789856286) (lf 1843359) (lf 1843359)) (node (lf 125907840344261) (lf 138005219508342) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274535) (lf 140753461706862) (lf 7047274535) (lf 7047274535)) (lf 3277079)) (node (node (lf 1053937981860438154) (lf 9371846805035894243374) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 59928820162635) (lf 1108015261108060268) (lf 59928820162635) (lf 59928820162635)) (lf 132507057823917) (lf 3277145))) (node (node (node (lf 107763146522757) (lf 8855337954478412857360) (lf 107763146522757) (lf 107763146522757)) (node (lf 12148170917) (lf 17181925384) (lf 12148170917) (lf 12148170917)) (node (lf 1108007568553951430) (lf 1098955282677628940) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 139104664576181)) (node (node (lf 10671480967) (lf 131953610063926) (lf 10671480967) (lf 10671480967)) (node (lf 12953559213) (lf 90170356006948) (lf 12953559213) (lf 12953559213)) (node (lf 53332690018385) (lf 90165859713060) (lf 53332690018385) (lf 53332690018385)) (lf 141304359002337)) (node (node (lf 125906229502117) (lf 98967321215016) (lf 125906229502117) (lf 125906229502117)) (node (lf 1468229558448218118) (lf 1130537660042870852) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 15503777959) (lf 1044943972181147718) (lf 15503777959) (lf 15503777959)) (lf 3227943)) (node (node (lf 130304007577765) (lf 8855355995265201438784) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062962225558880396) (lf 90165322481672) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 69826572574767) (lf 3178857))) (node (node (node (lf 22541129293829) (lf 105563719991326) (lf 22541129293829) (lf 22541129293829)) (node (lf 12819292327) (lf 1062934733606715404) (lf 12819292327) (lf 12819292327)) (node (lf 1007709) (lf 78071231807502) (lf 1007709) (lf 1007709)) (lf 69826975031351)) (node (node (lf 11879456909) (lf 138551887888456) (lf 11879456909) (lf 11879456909)) (node (lf 8523341855) (lf 91269867634726) (lf 8523341855) (lf 8523341855)) (node (lf 1925349) (lf 1044931881714122790) (lf 1925349) (lf 1925349)) (lf 3219847)) (node (node (lf 1035927981531660455) (lf 7822338313941447966760) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 40136939708425) (lf 10402594896) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080992019110461608) (lf 140753461166160) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3506491)) (node (node (lf 11142328850567594852366) (lf 9298122893429356281928) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62127843418185) (lf 17181310984) (lf 62127843418185) (lf 62127843418185)) (lf 16175194287) (lf 3482023))) (node (node (node (lf 7453250302387237781643) (lf 95669054717996) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 516157) (lf 1062934733740933134) (lf 516157) (lf 516157)) (node (lf 2056395) (lf 90165322481686) (lf 2056395) (lf 2056395)) (lf 1024123)) (node (node (lf 10256777044239291965458) (lf 139652339056726) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 21475369022) (lf 108863463579718) (lf 21475369022) (lf 21475369022)) (node (lf 6778560549) (lf 11811881040) (lf 6778560549) (lf 6778560549)) (lf 3260681)) (node (node (lf 11879653541) (lf 9297969755648862617644) (lf 11879653541) (lf 11879653541)) (node (lf 57730333745161) (lf 138004682096728) (lf 57730333745161) (lf 57730333745161)) (lf 68727060930637) (lf 3211591)) (node (node (lf 97318524526761) (lf 129752774959212) (lf 97318524526761) (lf 97318524526761)) (node (lf 14295916691) (lf 135247849717768) (lf 14295916691) (lf 14295916691)) (lf 132507192107241) (lf 3383707)))) (node (node (node (node (lf 1409359877) (lf 7527028265980833103888) (lf 1409359877) (lf 1409359877)) (node (lf 3557187603) (lf 16844980232) (lf 3557187603) (lf 3557187603)) (node (lf 65426915254355) (lf 882802293383659532) (lf 65426915254355) (lf 65426915254355)) (lf 16443662547)) (node (node (lf 25840603766799) (lf 112162266251316) (lf 25840603766799) (lf 25840603766799)) (node (lf 1400987) (lf 107762541953046) (lf 1400987) (lf 1400987)) (node (lf 6376054815) (lf 96768029753380) (lf 6376054815) (lf 6376054815)) (lf 14093884496544902398014)) (node (node (lf 123158188507280) (lf 9371909846634584522782) (lf 123158188507280) (lf 123158188507280)) (node (lf 125907571875973) (lf 1130512371275055172) (lf 125907571875973) (lf 125907571875973)) (node (lf 7986798663) (lf 1044942872669454404) (lf 7986798663) (lf 7986798663)) (lf 3408159)) (node (node (lf 11068316684945203691532) (lf 116560312827956) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 59928820162573) (lf 1099009161364930670) (lf 59928820162573) (lf 59928820162573)) (lf 139104127590605) (lf 3490139))) (node (node (node (lf 2617319431) (lf 8855355968876922372112) (lf 2617319431) (lf 2617319431)) (node (lf 16443220149) (lf 137998104690700) (lf 16443220149) (lf 16443220149)) (node (lf 135254830145734) (lf 9076861010750892507148) (lf 135254830145734) (lf 135254830145734)) (lf 139104664330421)) (node (node (lf 1187857) (lf 109964048269376) (lf 1187857) (lf 1187857)) (node (lf 16980091053) (lf 1062939682415673380) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457348696) (lf 1098968476817162276) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 141304224686305)) (node (node (lf 1026919682362613892) (lf 7527136365566029725736) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 15503794375) (lf 108862053679174) (lf 15503794375) (lf 15503794375)) (node (lf 13282160193960349040712) (lf 127550328864848) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3457321)) (node (node (lf 130303739076749) (lf 9298113881832055013440) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040681671) (lf 96768163627016) (lf 16040681671) (lf 16040681671)) (lf 110621361578709332567834670) (lf 3342697))) (node (node (node (lf 79791760605864921497911300) (lf 131951999451166) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 135802505322663) (lf 1130537656284774412) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827037) (lf 90165322481684) (lf 1827037) (lf 1827037)) (lf 135805995245751)) (node (node (lf 3422740499) (lf 131955086458956) (lf 3422740499) (lf 3422740499)) (node (lf 12819292335) (lf 1044926383417786406) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 91265371340838) (lf 1990891) (lf 1990891)) (lf 3318163)) (node (node (lf 1384489) (lf 9371864816135868874792) (lf 1384489) (lf 1384489)) (node (lf 57730333745223) (lf 129752774836304) (lf 57730333745223) (lf 57730333745223)) (node (lf 1080992018976014504) (lf 1099005860212703320) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3440961)) (node (node (lf 131403519221927) (lf 139651399532616) (lf 131403519221927) (lf 131403519221927)) (node (lf 62127843418129) (lf 1044942872669356040) (lf 62127843418129) (lf 62127843418129)) (lf 17114718439) (lf 3277175))) (node (node (node (lf 42334217707533) (lf 109962706092076) (lf 42334217707533) (lf 42334217707533)) (node (lf 1007677) (lf 91269867290644) (lf 1007677) (lf 1007677)) (node (lf 6510321749) (lf 11811815446) (lf 6510321749) (lf 6510321749)) (lf 2056435)) (node (node (lf 253979) (lf 138554572243056) (lf 253979) (lf 253979)) (node (lf 1581233) (lf 11812429912) (lf 1581233) (lf 1581233)) (node (lf 15638241445) (lf 134152230699088) (lf 15638241445) (lf 15638241445)) (lf 3244301)) (node (node (lf 1044931881915957412) (lf 9371846803936382615596) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 13490503876) (lf 1062977065811017832) (lf 13490503876) (lf 13490503876)) (lf 68726792233005) (lf 3457353)) (node (node (lf 106114751783081) (lf 85221680726024) (lf 106114751783081) (lf 106114751783081)) (node (lf 1089988771796639890) (lf 134148203937800) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 132507192074417) (lf 86871082516496))))) (node (node (node (node (node (lf 155659) (lf 109960827043856) (lf 155659) (lf 155659)) (node (lf 132503030849681) (lf 16844505096) (lf 132503030849681) (lf 132503030849681)) (node (lf 64327403610133) (lf 140753058463752) (lf 64327403610133) (lf 64327403610133)) (lf 141303419314353)) (node (node (lf 95117487743109) (lf 1409068) (lf 95117487743109) (lf 95117487743109)) (node (lf 1548467) (lf 10402594836) (lf 1548467) (lf 1548467)) (node (lf 15101305045) (lf 5906235414) (lf 15101305045) (lf 15101305045)) (lf 141304224719085)) (node (node (lf 34636696838159) (lf 7379454321087469649950) (lf 34636696838159) (lf 34636696838159)) (node (lf 46734412161093) (lf 138004548419692) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547813) (lf 130853695766616) (lf 16443547813) (lf 16443547813)) (lf 3490065)) (node (node (lf 7181033515) (lf 139649520484396) (lf 7181033515) (lf 7181033515)) (node (lf 1679563) (lf 1108013062084804712) (lf 1679563) (lf 1679563)) (lf 132507057873101) (lf 3211601))) (node (node (node (lf 4630618117) (lf 7084369458605781860368) (lf 4630618117) (lf 4630618117)) (node (lf 12282388627) (lf 129752774836232) (lf 12282388627) (lf 12282388627)) (node (lf 65426915254295) (lf 1107982274752593932) (lf 65426915254295) (lf 65426915254295)) (lf 9224480056519836713138)) (node (node (lf 9731956875) (lf 138550545711156) (lf 9731956875) (lf 9731956875)) (node (lf 4362575925) (lf 135250333057046) (lf 4362575925) (lf 4362575925)) (node (lf 1827031) (lf 1098975077108449316) (lf 1827031) (lf 1827031)) (lf 141304358953151)) (node (node (lf 10773132750418941878276) (lf 7527046293573482151976) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1026937276964864197) (lf 1044942876092203076) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 15638257863) (lf 140750642413636) (lf 15638257863) (lf 15638257863)) (lf 3195173)) (node (node (lf 97318390292645) (lf 109963377180726) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871749) (lf 96766418583560) (lf 130305886871749) (lf 130305886871749)) (lf 9298240007368016167084) (lf 3490145))) (node (node (node (lf 2617434119) (lf 123154966773776) (lf 2617434119) (lf 2617434119)) (node (lf 65424633258007) (lf 882790748511567884) (lf 65424633258007) (lf 65424633258007)) (node (lf 12691792317210438565960) (lf 792724803412082702) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 1103514964915290292)) (node (node (lf 1224988445433233416) (lf 138551351017536) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 4362592287) (lf 1130538757407031332) (lf 4362592287) (lf 4362592287)) (node (lf 17248821469) (lf 9003056033251550101540) (lf 17248821469) (lf 17248821469)) (lf 1157564759124213952)) (node (node (lf 10847144907794660253702) (lf 7527172394363048755240) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14430036103) (lf 1130531063107223622) (lf 14430036103) (lf 14430036103)) (node (lf 13282160193960214593576) (lf 17180590160) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3359023)) (node (node (lf 8707709974640019669132) (lf 139650862661696) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130856783528134) (lf 107763951239176) (lf 130856783528134) (lf 130856783528134)) (lf 16175194347) (lf 3162479))) (node (node (node (lf 1006739467) (lf 105564391079976) (lf 1006739467) (lf 1006739467)) (node (lf 1581239) (lf 96767426281486) (lf 1581239) (lf 1581239)) (node (lf 1827027) (lf 129754184122388) (lf 1827027) (lf 1827027)) (lf 1144050111280365782)) (node (node (lf 10182981059645083369476) (lf 131955623329876) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 17114325151) (lf 1130534359494672422) (lf 17114325151) (lf 17114325151)) (node (lf 7047258181) (lf 9076843010646034153510) (lf 7047258181) (lf 7047258181)) (lf 3482023)) (node (node (lf 1333122667058085924) (lf 117659019165736) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 44535120437257) (lf 17181139024) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943819) (lf 1153055660595642472) (lf 16040943819) (lf 16040943819)) (lf 3178821)) (node (node (lf 131403384938639) (lf 131955086458956) (lf 131403384938639) (lf 131403384938639)) (node (lf 12396716473473078755400) (lf 1044943972181000200) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 1974385) (lf 3375485)))) (node (node (node (node (lf 1204357) (lf 1179664) (lf 1204357) (lf 1204357)) (node (lf 132503030800529) (lf 137999849668616) (lf 132503030800529) (lf 132503030800529)) (node (lf 1098999269653364932) (lf 76971182817292) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1153054011731837104)) (node (node (lf 774698310208405636) (lf 112161863598126) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1564851) (lf 130852286480404) (lf 1564851) (lf 1564851)) (node (lf 16980353237) (lf 792724804888477732) (lf 16980353237) (lf 16980353237)) (lf 141304224653501)) (node (node (lf 999903581552459918) (lf 6715398556030482104350) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11953940565910847266820) (lf 134152231018612) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7449944167) (lf 1071984266475061352) (lf 7449944167) (lf 7449944167)) (lf 3326229)) (node (node (lf 11745452171) (lf 7379562416274619760686) (lf 11745452171) (lf 11745452171)) (node (lf 1663115) (lf 1130534364192292972) (lf 1663115) (lf 1663115)) (lf 130307900154029) (lf 3490135))) (node (node (node (lf 11074117765) (lf 105562780467216) (lf 11074117765) (lf 11074117765)) (node (lf 1482805) (lf 138005084798984) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 76971720179724) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 68727329169461)) (node (node (lf 11745239183) (lf 112162400469046) (lf 11745239183) (lf 11745239183)) (node (lf 8389107765) (lf 96768030367780) (lf 8389107765) (lf 8389107765)) (node (lf 1826975) (lf 882795692824231972) (lf 1826975) (lf 1826975)) (lf 9445881521099197104318)) (node (node (lf 95119098552453) (lf 7084333443002902364200) (lf 95119098552453) (lf 95119098552453)) (node (lf 1026937276964839556) (lf 1071964473856475204) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16040911015) (lf 1062958370958999622) (lf 16040911015) (lf 16040911015)) (lf 3326245)) (node (node (lf 130303739125901) (lf 109964048269376) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886822541) (lf 11811340296) (lf 130305886822541) (lf 130305886822541)) (lf 9298240007367613317292) (lf 3195235))) (node (node (node (lf 13355835527) (lf 95668115193886) (lf 13355835527) (lf 13355835527)) (node (lf 11437512784544503578646) (lf 85221547114508) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 778333) (lf 1044931880103510030) (lf 778333) (lf 778333)) (lf 69826975260727)) (node (node (lf 9731956877) (lf 117661166649416) (lf 9731956877) (lf 9731956877)) (node (lf 8523341879) (lf 882796796832153638) (lf 8523341879) (lf 8523341879)) (node (lf 876647) (lf 882802295128490022) (lf 876647) (lf 876647)) (lf 3162371)) (node (node (lf 127005338443943) (lf 109962437656616) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535120453701) (lf 1130537660177088582) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108474212521) (lf 140753058463824) (lf 128108474212521) (lf 128108474212521)) (lf 3359035)) (node (node (lf 34637770711055) (lf 9298077857433082495048) (lf 34637770711055) (lf 34637770711055)) (node (lf 130856783495310) (lf 129754184122376) (lf 130856783495310) (lf 130856783495310)) (lf 132507192058031) (lf 3342703))) (node (node (node (lf 11476770955) (lf 1376296) (lf 11476770955) (lf 11476770955)) (node (lf 1482921) (lf 85221681332238) (lf 1482921) (lf 1482921)) (node (lf 1728715) (lf 127550328864788) (lf 1728715) (lf 1728715)) (lf 1144050110474928310)) (node (node (lf 47832447049751) (lf 131955757547606) (lf 47832447049751) (lf 47832447049751)) (node (lf 175926223028284) (lf 140754334040102) (lf 175926223028284) (lf 175926223028284)) (node (lf 7315693605) (lf 107763951403076) (lf 7315693605) (lf 7315693605)) (lf 3178761)) (node (node (lf 11879653543) (lf 9372080988917983051816) (lf 11879653543) (lf 11879653543)) (node (lf 57730333810761) (lf 129752774836312) (lf 57730333810761) (lf 57730333810761)) (lf 68727060930667) (lf 3293509)) (node (node (lf 8781505959783715651726) (lf 138552827412566) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5839167571) (lf 127550328799240) (lf 5839167571) (lf 5839167571)) (lf 62129722695761) (lf 3506557)))) (node (node (node (node (lf 80273610948740) (lf 7526983229984559317008) (lf 80273610948740) (lf 80273610948740)) (node (lf 8855301943827497287824) (lf 138001863180296) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1098999269653364932) (lf 1153011673955860492) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 7986913395)) (node (node (lf 918828891447050372) (lf 138550143057966) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1466539) (lf 91269867290646) (lf 1466539) (lf 1466539)) (node (lf 8523620447) (lf 1153012775078117412) (lf 8523620447) (lf 8523620447)) (lf 9445872513899808129212)) (node (node (lf 1581201) (lf 7896161313535881281566) (lf 1581201) (lf 1581201)) (node (lf 112713432342661) (lf 17181311131) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986864231) (lf 891820483728162884) (lf 7986864231) (lf 7986864231)) (lf 3293463)) (node (node (lf 1417261) (lf 105565196386356) (lf 1417261) (lf 1417261)) (node (lf 51132727140421) (lf 1108015258960576620) (lf 51132727140421) (lf 51132727140421)) (lf 139104396091597) (lf 3342681))) (node (node (node (lf 1105927) (lf 109960827043856) (lf 1105927) (lf 1105927)) (node (lf 16443154611) (lf 698136016963354636) (lf 16443154611) (lf 16443154611)) (node (lf 122060220809414) (lf 140746884251660) (lf 122060220809414) (lf 122060220809414)) (lf 134706483601589)) (node (node (lf 11745222791) (lf 1490998) (lf 11745222791) (lf 11745222791)) (node (lf 16980123837) (lf 137999715794980) (lf 16980123837) (lf 16980123837)) (node (lf 53332555800657) (lf 1044925280483409956) (lf 53332555800657) (lf 53332555800657)) (lf 141304359002305)) (node (node (lf 810742502202318980) (lf 7084369471799921393704) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12027736550504451858438) (lf 1107993270875504708) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 9076870068535266164902) (lf 1062958370959065158) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260711)) (node (node (lf 103915728511117) (lf 112163071557696) (lf 103915728511117) (lf 103915728511117)) (node (lf 1062970472097464460) (lf 90165859352584) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 69826438324271) (lf 3211625))) (node (node (node (lf 40134926016521) (lf 109961766567966) (lf 40134926016521) (lf 40134926016521)) (node (lf 16577454263) (lf 1130533258238197772) (lf 16577454263) (lf 16577454263)) (node (lf 761883) (lf 1098956382189322254) (lf 761883) (lf 761883)) (lf 13798700558169410289718)) (node (node (lf 96766755192972) (lf 139651399532616) (lf 96766755192972) (lf 96766755192972)) (node (lf 12953575599) (lf 137999850012710) (lf 12953575599) (lf 12953575599)) (node (lf 1990885) (lf 1062946280223637542) (lf 1990885) (lf 1990885)) (lf 3227907)) (node (node (lf 1035923583082487942) (lf 8855355982071061905448) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 48933703852103) (lf 16845045840) (lf 48933703852103) (lf 48933703852103)) (node (lf 8855486620552901755048) (lf 1108019656671526992) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3350935)) (node (node (lf 97318524510375) (lf 9298239987019668127816) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535388905489) (lf 891820483057057800) (lf 44535388905489) (lf 44535388905489)) (lf 17114718443) (lf 3277173))) (node (node (node (lf 1155085) (lf 98967589650476) (lf 1155085) (lf 1155085)) (node (lf 499763) (lf 1130533258372415502) (lf 499763) (lf 499763)) (node (lf 1663131) (lf 1044925280483049494) (lf 1663131) (lf 1663131)) (lf 1040507)) (node (node (lf 10256777044238822162438) (lf 131956428636256) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 21475369020) (lf 138001998282822) (lf 21475369020) (lf 21475369020)) (node (lf 15906709733) (lf 127555160834128) (lf 15906709733) (lf 15906709733)) (lf 3293449)) (node (node (lf 128104984289445) (lf 7084369473998944649260) (lf 128104984289445) (lf 128104984289445)) (node (lf 99135754527527676485877768) (lf 134150821412952) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 68727060930605) (lf 3260743)) (node (node (lf 106114751783085) (lf 138004682096667) (lf 106114751783085) (lf 106114751783085)) (node (lf 16309215443) (lf 17180524552) (lf 16309215443) (lf 16309215443)) (lf 141303419363565) (lf 3408255)))) (node (node (node (node (lf 2483101701) (lf 92368640737296) (lf 2483101701) (lf 2483101701)) (node (lf 7717953587) (lf 10402594824) (lf 7717953587) (lf 7717953587)) (node (lf 48934106587159) (lf 891809492638416908) (lf 48934106587159) (lf 48934106587159)) (lf 16443662515)) (node (node (lf 25840603750411) (lf 116560312827956) (lf 25840603750411) (lf 25840603750411)) (node (lf 2056363) (lf 10402594838) (lf 2056363) (lf 2056363)) (node (lf 8523603999) (lf 96768029818916) (lf 8523603999) (lf 8523603999)) (lf 14093884496544365527102)) (node (node (lf 1351717) (lf 138549069316126) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 107762542051396) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986798631) (lf 1062957271447371844) (lf 7986798631) (lf 7986798631)) (lf 3440927)) (node (node (lf 11068532865973856059428) (lf 7527136373262611120182) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 59928551661581) (lf 1108016360619688046) (lf 59928551661581) (lf 59928551661581)) (lf 139104127590573) (lf 3318163))) (node (node (node (lf 4764803079) (lf 112159850332176) (lf 4764803079) (lf 4764803079)) (node (lf 16443154597) (lf 747682759690207244) (lf 16443154597) (lf 16443154597)) (node (lf 1108007568553951430) (lf 96766552866830) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 134705544077493)) (node (node (lf 9346855575561) (lf 116561118134336) (lf 9346855575561) (lf 9346855575561)) (node (lf 1135012671898681516) (lf 1130533259848810532) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1585320401457348688) (lf 1107975676206120996) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 141304224686273)) (node (node (lf 1026919682631049348) (lf 7822284270745919422504) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 13490512007) (lf 138001997496390) (lf 13490512007) (lf 13490512007)) (node (lf 13282160193960349040680) (lf 129749620555856) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3375405)) (node (node (lf 6936768500368374268044) (lf 117660629778496) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13624729743) (lf 91264834125832) (lf 13624729743) (lf 13624729743)) (lf 13503521126143666995246) (lf 3178861))) (node (node (node (lf 9740205152082650513412) (lf 1294366) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1107989974220161190) (lf 1107970729880502284) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810643) (lf 96768163627028) (lf 1810643) (lf 1810643)) (lf 140204310323415)) (node (node (lf 14161436819) (lf 1671244) (lf 14161436819) (lf 14161436819)) (node (lf 12819292319) (lf 1130531060959739942) (lf 12819292319) (lf 12819292319)) (node (lf 133056612319460) (lf 1044926379995037734) (lf 133056612319460) (lf 133056612319460)) (lf 3326211)) (node (node (lf 22542605918217) (lf 7896161319033439420456) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166964745) (lf 138004547862608) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449976939) (lf 140753058463832) (lf 7449976939) (lf 7449976939)) (lf 3473729)) (node (node (lf 131403519221903) (lf 9372081006510169096264) (lf 131403519221903) (lf 131403519221903)) (node (lf 62128917192777) (lf 1062957271447273480) (lf 62128917192777) (lf 62128917192777)) (lf 140203773452463) (lf 3342711))) (node (node (node (lf 81000834017446539126980612) (lf 112161729380396) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 516139) (lf 11812429844) (lf 516139) (lf 516139)) (node (lf 6510321741) (lf 11811880982) (lf 6510321741) (lf 6510321741)) (lf 2056427)) (node (node (lf 1302683) (lf 2064508) (lf 1302683) (lf 1302683)) (node (lf 17248559281) (lf 16845766744) (lf 17248559281) (lf 17248559281)) (node (lf 16443613413) (lf 135251742343248) (lf 16443613413) (lf 16443613413)) (lf 3162383)) (node (node (lf 1400875) (lf 7822338316140471222316) (lf 1400875) (lf 1400875)) (node (lf 127556839325892) (lf 1130533264412213352) (lf 127556839325892) (lf 127556839325892)) (lf 110016824881924623630630956) (lf 3391821)) (node (node (lf 97318524493969) (lf 137998238859272) (lf 97318524493969) (lf 97318524493969)) (node (lf 1744981) (lf 17180590088) (lf 1744981) (lf 1744981)) (lf 141303419363505) (lf 92368640737296))))))
set_option maxRecDepth 524288 in
private def p26467 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1be43ab877b1d8e31d2764c51d08460cda763c42506653b160ee8df89d6b2ed465c80bd1d6a05740b18057193a324417e8ec500a232c42898c75006e32d421283370ef21e7c3dd853c9d8b179c2f4821703ba32ea75aceb51d870dd465a4eb5997200dc7618051192231d428a8c5d003a017c37c86f70eae1e7c3de87390a82179c2f48cbb1d6a3302761cebd1962144c01b8ec19d46017a75fc7e30dde017a75ec01d18b906a60db81a905453aee65a8c5d084a101419b830f1d7336e43ba4eb78f3e1ce275ac1491d2e051c1218cbf03963ace29586a31caa3ac626e85e4812706e40498393075e32b4010830c9d5f002c00884e31972139c0dc8cad075e024a756c4e30a853aae71787b49d53169c26e86409d4f13c4201830e9d4b05c464e4ea38df21d5c3bd8334887b1ddc199443b8876119c21e4ea187e210e274fc61b0a0a137a74ec405061d3a6e01d80f70006017a74cc02100bd3a5e1258e809d2b007c00d8c149d270cdc0798e7d0eed3a4628e842b066d3a3e3dd805f1d1b1e7c37b4e8b89f21562744c04100ce0022743c641044a16ba39ac7350e031f6c3804e859c8a017a741c415080e26a2740c515008e052273fc61b0cd91cde39b8e7d8f961c5273dc4a7067610d26dbc0511b6d371e2558438933312b42e886a892eb0b946e3497192ea2664158897092eb0aac15382a912e939e601781369cef0b1c24c8e1c8c970e1c1e446458c5e23a22d7c64b09ae19122d5c5af09aa16aa3f6c675090a01f470a857d03461fb43a1c7d50e851d163b287449ceb144c2a14e7383020752738c509027d39be036808e9cdb186c3214e6b8c3614143214e6984ae094c1514e6789a613542f24e658a020ebc2d74e638eae1ef2730c5011b49397e3f187730669397601281990251396e03680ba9cb301b40494e578cf619e4363466f8c36191a335c66b09b619ba67dccf919f617a467b47e18a66056a1d2c2d707491d363f0874c9cab14ac3518668831707040e4818b0121394e03680909ca3040c0484e4f87e6189a726c18b002d38fe01f8e3e9c97148419a4e4980960cda3ebc72b0f961f5a723c52f09bd391639886ee8e4f01743938e438fca1bc2720c7310f6938fe19a8e3d80ba38ee3b987e30ddd38e61b98359143138de0c481e89c6b137c33e862108f138ce29185549c630a0c3ac87f50e9d1fa616282ee8dc71fa437187a3097938be3f187729c5b119423b83b29c5319f47144e2b89ce0d941864e298c3a11e2713c4e706d2150a712c18900e202ea711c63d0d293886255810e9c3f12c417386ae812b025400680989c3b383c25e4e1b891a0c4c1d94e198cf612a433186ac9be30b146f84e178c7218cc26f4e15856215f43424e138556120424a8e11897e383e17984538f4e1ea43b043a5831207dc0f743a18742114c1d24e0d88fa111425c46e585b61aba217c42f0dca1c7a34bc4910d2d382e1c6867f095a175c35782910ad5382633c86950d2e186c27f84de8dab002436a86d29c0f12fc34f8e059ae61e82701c2e50d61380627d83269bff1e5437a4c7989d204a2621c03b188600fc0628c849887031401d803d007200dc63e8c79188614d40b781569bfb102c20684789bf712cc08e4df98a5205c40ab4df780e2078405d44cd8cae13342a14df584520a8a6f9c48d076d37c615582f29bbf1b546ef4def91be01f44434ded8daa1da418746b18cf61ac26f5c033002d37a61f884789bcf14041d583269bcb14041d5832e9bc7123423c47d98fca1c2a3e3c7e30f8d1b7636e87d89bc31424019832a9bbf1c2c0714ddd8f3e1dba397c7e50e4d1b86370872e8e1f1b843874075820601d20ecc1d903ae0a8a6e1cdc3061d03963f2870b01c91e563e587949887310c0ed8c789bb712246e8c38707651c6e6e8871a9bb316c40f746ed8e361bb43d084be9baf120446a4dd58cf6056c29785330d61374e05c81ee9ba31fd43d04dcf89ba190a6e6c48d0821372e3c784be9b93044c4314dc78cf612b42f186ae9b8b14d40ad46fd8ed61f6c37e4d959b2a1f1a6e1c0e71b831db46dfc7cb0e191f0e3ed87c29b7b186c3204dbb8cf21a5a6dcc7e50ed136de29a81589b6b1f0c3ed876a8f171fd43c547418fd61d023c7cd7d0f451e363d4878e8dcb1b943c64db390c6044c4644db18ede1e7c3964daf89220ee26d6c2b51b2d36ae3b487e50f2535c62688d710ecd1aae33d86aa9b531da43f287b6931f0b24169898e9b4f04846504da58ac2169a3e8c7d10be1368e0c481ea9b4314942a94d9f8312168409881c09b3b13e432184db0aa5157626986688ab7156c269855c8fe714ac33447d18fe61fd43e847d386421062373c6e70fa5366e12f8d99852e07ca6cbc189038936563f187669b270a240f94d918cf20af42d186989b1f1b9c38280c88e0f361417746e98dd21c1a6c6c3ef085d362e1108d869b130aac46a4d8783120ae41514d859afa1d6a4c5c2c50586262a6c1c5050659360639287318fc61cc23d6c2f504e91d8e17786eb8dd61d8a368c6d10f5a13423a4c7d50e911d1e3fa87469aff0fc42094d7d8fd61fa26bdc0fd058e0bcc0858d798eb235de3fa871a9aeb1fe4391c7a90e4535ce3fa87f29ae31f8c3d642f785e60bd63f987f50eb109d617b827505e9130e07e8499058e0422260c4c3089e13026b7c38d078d) (q (ReplayFast.packedGroup 6 0x75c60a80bf1e2a32746228c9105fa1c342938f05195a32d46e182430f8a32fc28f8ebb0396077c0a58cbb0e6635c43f285550ed2180c186839f19713aee10b860319720e7c1868db51d751f160ae8efb1dbe32e43b7839f0f3e1f1439c8ebb0396077c0a5851b19753aee10b82110bce17f40cb8cbb1bbf157c2c0470d83ae305464e80031e2a324417e805500a6057405e8cb10a421c341218ddf0396052c39d87570ef63c4a6efc2fd1d951c36139822f196a317463a842501b60cdc6ef877483af000c02a805302ba02f40eb8c9d1d761c3476e4d7189f213dc65e8cb90c2e3a9c2af8d709dbb32d46488cbf0a3e3c1465682fd1b86090c76581cb02961ccc3f287691db9370e139822f196a317463a80db080a370a765cee9042d1c36001815d1d763c14656852703ae324464e805500a602f455b8ab51df632e465a8edf0ede1db43cf87cb0f621ce43e6870d1e2e311417e85bd0aaa086427c8cbd08063b2c139822f18ba3c0463a4ecb84a6095c0d445bd8bce17f465d851b03a2157c765814b0b7a090c78c4f17817a3c5a78cc69b0cd13c5e65a8f05195a2adc55a82fd1e2e072c0ef8cbb0a36052c1218273045e317463a80db080a039a78bc2fd0a4e396c10b8211021a0f1430381a91c3e094c31186689d77000c0eb805500a602f46588c910a4232740ae8cb518ba31d406d84251d760cdc65687750ef21ddc27d80310fca1e7c3e587af0ed21b4c3e68715001203dc03282430496024c65f8cb90a4a3b2c2aa8ef70cd13c4606d80f69e03036c07341d78006057405e852902ae056416e8c9d03ae2adc55a82fd04a20a8c0db8ee904313b3e7628cbb0a5205740ab81cb19623c0476785191e2232e274ac7cd0b7d000e001803d00723a54648409982f63ba42ad4003800632fc04c8c9118ea3af428f824b0a3b3a140a440999d7a3c5460a8099196202f428e4f15817e3a5664e825b1889147664e805f02e23c146568df90a4e1bc43f28cb50ed23a9c1868cbd072613e42aa81fb0129096e0ed8df8813302f428e825b0032008474a8cad193a0ebc0dc80989e2700fc725451d807e000c65f8cb90a3a324463a8f0984963a447698eb79d6e1de212dc003197e00fc12d8f088a3b000c65f851d007e0cc42948c9d1bf205c476281cb1d9e32ec788c7790abe1e7c3e685bf0bce3c362aa855b09f60df2784c51d06693bb627b803106f23b5e1d7832a9d9b00ec02f4003800632447668cb11dae149455b8ab50032008474a8cad09f60de41a5832b086210cc1d6c3ad075211e276bccb5007a3b5a771c4fb1dd93b6e21884789daf3b8c02f4ecd8006324401e8ecd007a3b5675e805e9d7f129c23c443d8e2a1f2c21e4ea59c96096e75f87728007149455b8ab5000632c465a8ea502ae0564782825b195a31d4010803b00be1bc43f287691dae3a9c1878cbd07fe327427c861b0c820aec0ec40038a4a00fc7528159048631d476d805f000632d421280f70e2a1f2c3bb8ed49db700fc37c87570ef63b5664e8ecf9d8a32ec763c5190669018e65b8ec71d9e05742708c9d00c6149c7828555195a180c2768cb880c7018c7678ed5192232740ae8cb1197e00f427084cb1dde148c65d8cb51d921de43cf87391db63ba47844edb997e092c63a40639d9e3b54648803d02ba138426585251df6156465c84eb09da32f46568379196a32c40318e7f08363b6c19b4ed59d9e14a476a8cb49df300fc7644ecf9e1a0184767425d84b6097415145bb8dee3be42dd4f0f899638fa786ccb909da32b47678f039dc23c12767ccb1007e32d400084cb0df21d5c3bd8337084a31d2763ccb71d9e3b1a779c3790aad3b9e01d8f029d9f3b3c27b815d1de6149c7734f0b8eae1f7a779cecf1df632fc7798cb09e13052c0e581d1188a0bf406982169e0f1f943d784d09e0313dc0ae8ee69df713dc0ae85251dcd1b7636e876e9d9f3b3c293815d196a3c1465680211e0e324401e8efb0aaa13e47808cbc9e0f3b3c65a85271da93c16293837909f6156276ac15d02ae32740ed8c4500723b5427d84f9195a32f4781c0211e033a9c77fce4300b53b5676a8cc09dfb156c77dcee919393be63cf87cc9d9f32c47678525197e3bce01f8cb51d923b6e3b987e30dde3be2767ccb9196a057464e803f1de63b6c648852100c600fc7678ef99d7a016a77bc69b0bce17f465d8ef58abe16ea767c6f10df21f943ab87af0ef63b2c767833680c7090c0318c749de732fc76487730fc61bbc02d8021195a13ec7774063807e109403183369de31dd47254eef8aaa3ba63038cc09d97135c30a855509a217f47654edb807e14a40ac8c750486096465f8e910856018e3b987770fc61f2c377871500b6000c07b40619db6149c27b8ee88003018400080629ddb0de42a94eeb84b20562774cee10aa93b9e76d85549dcb186c34386409db718046604ec7996e3b1c65a8edb192200f40308ee38de21f943b48ee306f23b7c6564ee38a4e3b7c65684fb0ab23b860bd8c9c9dbf008476ec30f080a317276dccb50a4e05cc63a81590076090c12c8061197e1bbc21387e30e2203dc06d8c5c9c87390c3b44ed980423a9a76bc021061e3a9c1ff8cbd09f219ba76ac52902e2181c2aa4ed38a420522768c51d1c7d3b3e20d866c9d9b1be43ab877b1c953b2e2af8cba9d8f32c401f8cb500c2) (ReplayFast.packedGroup 6 0x19d470a47a78cf2388a3cfc48d0fa5042e07e810a821303f408446a18cee1a8234ec6770d391e760fa8d9e8d0719d434146858cea1a1234fc6770d3d1d961b487bc8e131d9438447538f521d4a3abc7a90f4d1b7e3ab86de8e071d5c38146f98eae1be236dc79f0db51de63cf87788e2f1e7c38b47818faa1e023bec7d50ef91cf63ea873c8e0b1f5438247518fd61d4236cc7eb0db11dfe3f5877e88b71fd422d474b8fea1d2a3cdc7cb0fb91e263ed87888df71f9437d46cf8fc61b3a268c7b309a11e663d884d088b71e6422d47538f3a116a3a8c79b08b50a0e3a982828db31d4414140098db2002236bc6d700111b3e36780088db71b6c00446df8dbe002265ec68709fe3aa265cc4dd0b4d32d60228ec69963012c7694cad86be3be264ec67d1c9d32462778e5c933319ec4cc4c758096392a62ec0ff1c411a5e33c86968dcb19ec3724c45809a37da070c10101c1189e33e86268d5319ec35446ad8cf61ab2357c67b0d5d15ae33f856a8d2b19e434a46938cf21a4a348c6790d21043e07f810e8d3319e434c47c9895a1f2212dc04d04b530561708e18976b19ec70f4ab780a2371211ec4911b2107261b4823c8387070c14481c8956b11841e647df8baa18323e2c5e90a791cee22d82830e761e7239bc0471e221cdc740477386d21dca3dec02b0ee51da62b085a483af14040eb475585ba362a39dc7a90ea91c663ab873a8e2b117c21a471184a20a8a345c387076d19267208540847b00ac7138da90ee506e632b8f0b0e31024e755854080072ed47648c5d037205745da800302c6324404980511cc632fc65a8c75084e0dd464e85350a2236dc1218ab5156e106478887c50e3232b43ab87970fbe32ec2248657197a0ffc30a8505047a19243458cc08def072c051409398ea024c62e46d3895e13361c383c6883305640ab825103b1024e0018bb5196206e40b18c9102ba327420c804d012632fc12c85331dc20552049c003176a06e40b18c91009a311400583611d2210ac3ba8dc30fca02fc3b48093182910665da80db000632c41b081b902c632440ae8c9d1cc632fc748842b0eee1f2c38a80f704863b7c0ac41b9976a000c7618bb5099a324401e8c5d18ea32745da8cb51d9e10642668c91000614547328cad1dae1be43ab87bd0a8a179c20d8797197632f47568cb90372305437b879f0e72051c0e586ef0fc61c4437887e50da6007406d800901e63a240328105188a3b960278edb81a602ea266c4191d9e106c65a8c9d176a05bc2664ed58a0a3b9434383ff1cd608bc073477389ce3a7220ccecf08362ed40018cb10a2600fc19b87730fc61bbc76a41b9883206e2767cc751db632445da8cb500763b5400185150df21bdc3ab879f0f7a1ce42a18e9709ca32fc7678cbc9db732d464e80030a7205bc76d8cb1070210944a54ecf80063ba464885150df21bdc3ab879f0ef61ce474082431cfe14c47678cb09dd314cc12c8e7e9ccb00847478e26837306e47324ee7895e0472771c409061d3b860ee83ca9dbf054c29781db07953ad62898ea29d5f02fc02e4093817a32745da800300223abc0498eb49dbb13fc7724e9b8a260cd2266c00306ea36dc12184cd18ea1d5c37c87191d3513363ef87bd0006090c12c8cbf0a22133276dcdb704b232fc21389669daf007402f40b38166005a767c425066d3b2e12c8db69d9300ec63a4e638a663baa703c56308f135c637c8e630a8132de73186f88f93178c701443388663b6a001c003196e1f241a68efc8f933b8465b47c1878611e23d7c55f0edf16fc26887c90fca1eba3a7c48d0825001e00380a28dff125c70345bd8fca1f021e7c38708f10f2e1e58469079d095e27884090c61094e05180f18fc61bfa071c00701e102663fa874f0505000e65b800301c6013c6228bb518ea01446488527006e32d464e817b1e0a32b404c834304a632fc12584271dde13840318c5c84a705ec1298603197213b476f876f0ed21f943cf87330f921ec42de425382f62adc55a855509ae35c433680bd017e094c12b8c1503520bf410c4e958a4e3b8a749c0db080a00ac0734cbb880e1122071ccb701c6000a385c4a30991038e65d8c91006e31d45da8cb10a4232d421283370ee61f8c3778e930eee1f2c38a87750fca1c2c62e801d01b603dc1218c9d05fa09cc11780e29d27057476a4cbb806e01346228c7502e614a46588cb51e1a10942f38ec9193a17f43018cbb1972317428c8ec70abe036c3bc8e930f3e027474a4ec998ea2ed465a842518ba370e00e8dc300b53af62b085f50b513aee26583349b871be43ab877b066535c627d84f9195a3b9c65e400380062ed220cc6871981105620a845f08311f3636e86308f8b036c20280f708921c643ab87968f2714942aa470d88de11a421a414b8ed21f940258ef080c700ac20280db061e03dc3b380618fc61c42001ccb700c6052c0018061197213b47818cac83af00c476b414b8296075c6488cb1007e32d43868cbf1d92108c3bb8c5d18ea1f2c06d824b0e2a03da386cc9d02ba00fc00184e10996149477d8555197213ac65e861b18ea109419b87790eee1e7c3e587cd0e2a31d42928ef718ba19a406d824301ed075e658814b193a00fc767414b99623af401f800309963b0202ac3870799014e3b484050fca1e4c2264003817a000c0ae805300aa))) (q (q (ReplayFast.packedGroup 6 0x31402e86f11b720e242008d28871313d46e141b1981201ac61e801b00fe1bdc0d8850d0a4e34ec0938ec1181106c66a883891a5206c427e8c0900d630f403f80c507360ed440e820d0aa90e2637b81b109fa01ac61e807f1ad230241c48d51018a0e5c200c3791a760bee28c82fa872f155c106881a87131bdc0358c3d00fe302428685271a76354417dc01b018a38fa0ecc3890ad506c627e8c0900d630f400d813b001606c467586f703b106c627e813b006635a428d8d2900d630f4093807f181206c43778731028e074462c8d51076a03140dbc39b01a620720d8cc0900361bec02f4127981200f401c8ceb04b63162073c72b01cd01ae0bd82fd1aa21bdc6b48c0917322e5403581b3036e333400f812719d614a412d825318b234ec0618cb4824f30246a886f700d606cc666801f032e01fc6b4803d0a36017c604803d003e1bc4377872f0e62049c0a4822f048609ca083c52706f23a2a035c06b03620bec73c810719d50bee6048019003e04ec66641b18dee01ac03f8d6918122e645ca84d309fa333400f81b11a76094c67580e318b20344793425380a21062118c4fb1a5101ae604806b026e333400f810705f633aa083c07f1ad2302401e851b01c63164068821103963a140a340e38a3600f406181d100ba39140a3406b854a01fc604800b003200c40178d29199a31c427a81b11a76149c0358ceb007a3aac02f406b89ea30245c98b9704b637e40ac8c590396090c64680390186036c02f86f10dde36e439786d500c2038c186830f025601ac03480f7093a041c1cb840104621cea0d8c07f1ad2302401f85191c7e0cd405e80c30ef6084462c87190396096c0a38cea80ff35a4604807f003206c46b286f704a630f4018802f1a523334638815f09ea33ac689825b18b200e46a880c300b63aae3788db91d3a358237dc36b1ac1094e68981b11aca00640058c0903b233ac0af8ccd006634a463881d919d6302412980c51aa1094e604803d00b61bc46dc8d5107363aac6b041d99812096c6fc8c59039600e403380bf00b6094c37741b18032002c6048165199a00cc0178d2918e230f41b681b11e5a34ea0d8c4e718120db40b28ccd1a26058c675815d17322e54798853518b2106401c80bf036208ec02d81390de2141c6dc8ee31ad501fe6b481d9187a01fc37bcd6118120dc46a8407f9812006c0ae8b99172a3cb469d8f3318b200e405f805b0de21bbc37d80f100fe35940b1816519d6344c66680510a6a106409bc1b1047604da03fcc09017e019c01c807f199a057c6758d1300a21bdc6fc407f9812006c0ae84fd0276065c03f83931e6a34a41cd8d509e6b0de41954f339812006c0ae8f311aca344c6a8825b018a33ac0af803d199a016c27e86f1027a36e411f8d6b1e0a34a47538d609e63013c0ae8c0902c633ac68981db1e5f14d40ab4f2d98123c946a84f2b827a04ec11d8f29834e0a8a792c519007e006c0628f25066907666b48c0917322e540ec8ccd02ca057c00f8d6519d6344c12d852918b23ca40db841900a234ec7958cb501863542795cc0906b6354265ac03919693ca660481d9199a057c6758d1302ca35940ae82fb9cf20bec06a8f27843235b63038d6c9cf314a45cc8b950832096c02883ca83b3057460481d919d6058c6898d6503663c6a0ecc15d17322e5468981bb837606cc09d8e7909a6135411a841903b200440aa819504aa0a8a65accb51e4b38ec02d41bb847606ea791c39b128d3ae61c983351d720c32790c30d1b52150278fc50702793c7622e84389e3713f409d4f1987e23afa071c04101e2018407180a09e2f1dc4370812a837706ec09b46d78a461b5a78ac15902ae04f43aa813a9e27142409e4f0d8a1204ea785c4251ac13c260d9813a9e0700ac06d80091d253c0625380548e5736fc39546fd8dfa01fa77ec51502c6051a1ddc03d02c63b5a1dac3b508c20eea755c02b1d55211e42288470882210a77dc59b0c193be60f3852f02b51f6e0f387da9b2336443f6479b87f6188c07046578c2e3a9c32b879b0ed93b260d78d9f8aca3b223c3c02707360fac3c387851b7238bc6cf4ef78bda3292778c53302ad3bbe0c884de9dd7119c23783cc9dd3038400b4ee188da11dc1e44edf89b21692769c4af021d3b3e2b48ec980de0652763cda90a793b0e29184f70bea155275dc4f70aa93ade1cc8e2a889310142244ead8bfa38ca755c40506153aa627c87929d230e1c1d84e898606332a732c2ff0bfe085a72ec48b0d211d9627185ef0a79014e02987649c9f121c20840eb81d61b52049c3350bda024a725c7b51c5e31d2713c48907611fb601387ec9c4713c41874e21993e109c6544e1f895e0b7c0874e19850a097a2a2c5450145385627d832a9bef14942ac47018446038236bc5fb0aa5151e11380e08a8b1c0436b44cb8a8e132c2a249d38a021a2a4d3c9d301de269a6f6c4b1021d37161c580749b370b746cd4dc387360c326cfcebb061936466d48cc09b173304273802b1bda1eda660c4e70a8132fe296834a8feb3adc65847ed873638aa3f1c7e318e91fae280832a8fcb119c23783c88e6b028c39a81468fc71dec38c81468fbb07743edc52f02ad1ef622e87bc8fab128c32540099b7e00223e9c53506951f2e293834a8f7b11841e4441982de10623d9c2b10fd91ec60258f088f53) (ReplayFast.packedGroup 6 0x11b42398c9102ba057c5658e63162610e454d8427110532467b48c909ed7290c582847708ca11cc182839f077229fc57e8411080a23627b4c72d1d1a01fa5a0cf69167a0dc45a04f6986b60d7c5aa4a15942a00cc5044f6789323d1a7b2c03b1e213d8e16382f09ec3040408180169ebf181c525837314a11e9e24782bb0f4d1c6629a80510e313d7611f81389eb7111441b45878b0e164c26f4f598a0213fc2074f57890235b23aec74d0eb9159e33f856708f13d5618b83829ea7063c0f74f518b22161426f4f4f8c6a18ec26f4f4d89b6134c3234f4b89820324384c7090f553d26237846908713d1e08581a58e3612f20d0c1a504f206827a2cd731aee0b5478a810b0b62026c1e84f4387e23d06253833b086d3cfe055834707953cf626984d903e316b430641ed83e20a440f64f3b894e10e279cc0af0baa081c0f74f378d723cd62e982e50d5d3cce17a869c9e6306043d94f2d87f20382795c2b71b753ca622f843882a701340a94f279b6e0f2a791c5b51e2b0b5424f869e9e17140c09d4eb189b63ac277cc4850d093bce31083fc9bb3026c6ec4ee38a0604e23d4c4850f513b162ea80af07991b6e36d87989d83196c3308eaf8b2a162426f4eab85921a72752c3dd0be139e6157862f0d05397e24582bd094a1ad41708dbb0d5a1abc2c68d508103021c0404e3b831207e405785e305ca07ba711c5b50d3d020604080169bf314041964d718e0e1a0a6b6c2ef1ad736143424d69828209326b2c74d0e3d05560aa8ab70bba0f2a6b0c52f02a935462958e089a7735cc34f4d2987ea038266ac15f19a9344e1f8843699d70d1426f4ccd82860932646c04d002d31c62cc8dba8fdf1fbc3ab84b898b3022c0e247d18fa21a7a621c2d50d3a35d40854c3d84820a5c0e04c098caa1a725ccc21b01311e363c687f88fb7141c09c47c189fa04e22e1c7050e41073e01e835f0a42017c71d8336826f13ec779406b9812170c0358137078a34ec6048d5106b6344c3ed813704b633ac3e081cf00d630241e28ea51a751f0603581370f8230223edc13700d630243ed87c1807e1f023edc13700d61f0460485c3181235941b085131d461f6a5cac04d1df11f6e0e7805f18110b2e274801f0de21bbc397873118f204ac77e82ad03020a0a03fc07f00bd0a0e28a803d1dfa052410d82cb03aa1d2414147c1878a34ea3b9c01d1dae390c3b9473f8812388a0e7c13700d630240ae873b19d6057c0e78ccc8e7701343ed41cf82ba01ac60481631aca344c27e8eac839b13a400f851500721bc4377872f0e6231e40958efd0292086c15681cd039e026439f81a28aaf00741b58e9c826f31c42ab8d651a2604dc6758d6118120dd41dd801d0de236e43b98d290e76155c6b2813719d630246b0837507763a343dd851502c6150a39dc4e109d213946668d6b00662e4a37bc5090f81155e09b8ceb18122e54666815f003a316401c85570dee017a2abc55702f6344a2abcd130dee01ac2fe86f11b723584604801d0aae138427d873a972b01ac27e81791d5a344a39dce9d1a51187e151861f04591c6628480331e291bf60188328826f04dc68945c18a1200cc197456989d21c62109c01b1c7d05c60ca82a2826f01ac2978c5918122e645ca81dd02e205740ab81550022002c10985fd1aca0594666825504a204dc15181a7046315a40ca421380d60774297815d02ae014469d815518122e645ca85c109aa179425682e10d5a1cec6b2823109fa13ec6668d29003e094417f8e65042602f40cb81a91aa230f41cd80670dfa0e2239dc06b03ba14bc0ae8157001605546048b99172a0594666825105fe04dc79482128b8301ac0ee852f02ba055c005815518122e645ca85c11aca0594666825504a23caa2e0c15d0aaf38cc035417180d614bc62c85c11aca3b140b885fd00a234ec646823118861bbc7178d3b1812316401c8f0b066508c6604834d06aa08c42ab45c198b2302439d85c11887302401c86f3187a310c6668cb5803e017a621cc0902d606cc017813b0a123a64694473b9812316401c873a972f137426a86468e7730243778e2f00d60774297816f02ae014469d83611d3501ae0358c8c8de7006c01c8eae8377034c181821680ff310c000406b8de630240dd8c3d003601fc01d805f0e7633340358d650de236e40dd8c3d1aa21fb46948033181235a403f86f300761cac2728d6b09c208fc09e81751a252e4e0ba823f02791f06019832c8e77302401d86f3037630f46b4806b1aca01fc2748d510e57006c28780c50bda1c666b8805c8de7302403585c11ac906ee0358d65181206ec2e0c3751ac1039e073812a837730240dd803b191906ee0358d650376333427486f31ad2143c03f8c0900be3a343dd85410bda35420ddc6f300fe30242e08c590072017c2e08c590376344a2e0c0cf005e17020ddcc09007200bc0358d651ad21bbc39881bb19d61bee0e88efc83772e645ca816b03751bce60485c3803a31c22e0ce6f0366344a049c50f012501ae0358d12899f13d418681290726065c72c44199cbe1c92200c3bf0f810e5e3c486f2836313e42a941278b82133c2e1406b82f601fc0358c3d181235440938d6106e206c427d8d691e4a34ec2938d6d0aad06c66a88c3d181234a41da83671e45049e0d88ccd1aa20d34604806b187a006c093807f1ad2)) (q (ReplayFast.packedGroup 6 0x5dc05d8b2b0396077c0ed802d09ea2e34570851b144e057c01e8b1f0251066e0358a55160a03440508abd0336289c0268ae102be2d2451380a1157a007c55181cf16dd066e23b846d020603fc05d81df078d05de0358a5500620404081804f002d05ae23b846502060254047814580620ec20a0c09b079102860358a55028202840d98b04828305d458240a1805e11dc2328103012e3c341d8406b80ee01ac53a80a10a8a0504570804d1ed205ac12d4141944e0504050806b14ea05dc0ae8e4b09fa2c140cd804f16923c940a2419b814213f40358a7500ee11dc236810301fe034c17e80bb0336077c1e385270aa905de0508a27018a01ac53a847708ca01dc1db810102060b2c5be83371ed237ac0bb81b716550cde00d803d00ba1bbc717873101fe013c5a48aa30a4232c419b817901de212a165ca27018a006c01e805d0de236e4050806b14ea11dc2328077076e040408185390fda2cac6f58de1009e0e02050ca270036031403589f501f62af40508b7d06e60594274838915c200f439582cb00b90e260358a7500ee040c07f804d1ed2076c76d425b83b601343ee8f86814301ac53a807701422b8412d804d00fd028655e80a116561514513815f0711151640b8a268713289c01e84fb003603140358a7508ee119403b83b700ba1bbc71783890656201c00580d31ed10e261bc8c7516910286513801b018a01ac53a836707122c143b8825b0df22b8401e815f00b901ae513809b08ee01dc236806b014201fc02883c8814301ac04d847708da0f340b7809b08ee11b40ee8f2f079101ae00d80390182019c5708aa300d6392c0af8b05157a13f454586cf01b61512035c8170de6391403380c100722b8439a8b8d1546006c37986f10dde36e471780a118ea2d24582806b1d0220ec5be406b8396006c23b846500ee0edc121824b00d620ec5be87ed1656249c55e85690bce3acc5cd492788ca11cc01985090b8221065c98412907714b42fe817b026e155459584e11b85205e1b88b6e8e6b074428d87348d9f05740e881459d5a2e32050c0f10e62051405080e90d9d15a60af83730a2a15a20cdcf7b053a0a2c0cd807f038a01344938af883372c6c0e581db0336292c56a8f850c0e2d645aa8a1b06ea006c01e81631d0a3bf20cdc19b0c0e3e120cdcb1b03b6081c0fd81df0396026c23b84651ef60edc2f38609167a013c51f819b13f2288c5068a27073a21ac1ce8101020614540b0887f002e01ec5158a150abe3adc6ca85be833711dc2328f7b076e27e451380ff073a2084415881703360b1c17887591aee042c24c849f10761ae44204a3f9ef628fc0628f88947f179c52a8a59147e3d7c528851b007a3bf47208b449f133dec3ff8e4b073a2022772c49f0215392e570816316f92cf658d81df0cdd2c6e7bd829d05163b9459e8b1b03892cf677283c50e763dec2f38f8916ba286c59e8e4b0bfa2be2725cad50a422d641b08e4b16893e26772873b1ef6249c58dc5ff1f09249e03f804f148611dc23283b7142201fc005892716362c141ce8199155e3c6c7868f7f1f070dfc4a3492788ee11941db8a1100fe002c5828acb073a3e244938aaf1e363dfa772cf83020603fc772866e9f1306640af8926968b138c0b1854096370d341b9836706b62d1470a8b1a9f0f11dc2368f2f078d3dee2fc86051ef63e16236846501fe034c264811c8bf33dec2fc8f8380fe013c3374f819af20bc27becb0106c22bd2797c0511e5d1d0e3a1875e9ef717e47bd4b4181fe04722fccb410bf217dc236846501fe132406b811c968317e47ba807f0bea013c0268a111efe0e045a08f7d10353dfe565816316013df67bc807e9ef711dc23683cc9ef302ac06b41cf884a073a7bbc01d14753dd65218a11018a2be27b9c6010aa93b5614e8293020603fc05d83c503d538f65978a8f0e7e3d745ce439780760fac1cb805a9887127c6214dcf9b9e169a543c73f1db22a1a58fcd81028d1f6601f8e3d19591dde1b68373163d19be23b846d078d11262b08e4680ff3d8457e87771602290c7b4846d08e63b54565866f16262a6c21c807f069a0d743e98af480ff109c03f8a111ede04040818165155e37ac5788a7f0aae36ac224407f9ede01fc7b8466f9ede00642998a1106ea19bc57887d915353b5676a837514213b5676a85151ede290c2a1807f80321eec746807f14213b560b18a108cdf398c0ae816d00fe2abc3788db90e5e3a9c187812b161e0ffc11784ff0cdd1f6601d83751ede0064236829300662abc53f816501b63b5c3788e8d0fb21cbc3dd812b04662c3c7b88b130c36096476a8e9f0cd215843574f718a22150a7b7c4e709d22bc40198aae9ed704cc0df4ebd80762a6a3bbc1010206005c3bb815d1ed23af4788c4f71cfb39f42aa4ebd88ee11b42918527078d1dde3bb8af115fa11942398a7f006a1044202817910d91dde7b48a43053a0a2c01981bf155e284453f87771422006457e8ebd1e2214a4293852515962bd45898423039d3af650884f7069a0c5c1bc8af915ea3c9475e8b089e2313dc58b86010aa539f63008b168eef11b4239815d02be2b2c731852902b22c4c54d824300762bf421c84271e2239f43bb8cad15ea0de43e54f69853a0a2c0e28f61160a290c7b58af114222bf47b48f6d86e22be27b4ca1115fa00cc55781990032) (ReplayFast.packedGroup 6 0x84c1d780971ca2065c0de80bd155e0174378872f1e1e04a2033c35b15f100060008f6d15f9000657e8343009e299c09e838915362b2c01e800901fe06c47ba8a430002006c03386f101ae0d1c19f883301d620520d8c343027a0e240278acb007a00dc293806b0012084c776805f15e21bc43778db90e623a9c1308b0f161217d419f81b086873d8409ec00b00fe00c4578813d06d62bf209ec03700d6155c20c8af5001601fc00c8037001201ac5658af9027a2c24071834314cd04f6293800b00fe0a74149813d078a07a220cc00b00fe01ac01b8009007e155c56585690a4604f40e584188ad30cc433745578a5205cc78844198a421f8a1a1c0cf1da904f627b828b08ca15842fa84df0bca155c2d2808d0b4d00de035813d006e0d340eb8342806f00dc580419b805e005a01bcaf9027a066c20c8037006200245788a7f0ad2299c01c877315f915a6067800900d60f14584850f0bda33043db8db90e5e17e42b48094806f04f420c85fd0d9e002432b80368d9f01ac08180bd011e15a46d885f8806f00dc02e465780d61bc46dc85f8806f04040818037002d17f60cd8389083204f40048103012e39440cb80bd0bfa31e43968e8d00ba00f401c80cf14c517f60358103012e06f45574419827a084c035419b827a01ac3378561001201ac0818af5007e144c20c821300ba1bc47468db90e5e1eec2b485f9012e00c47b78af114fe1504187873f0bce0ffc5878cbd033517e61c983af15f238ac5784569801201ac0cb81bd18f22aba109c1030425106601f806b020602f420c8019004202441d78af0883302f4004806b02061064048808f07260ebc57c8197037a2bc47158aaf0ee21b8463c4419817a144c004802f155e10640188af11ede144c75c4419812a065c20c8c7884270064010801f15e22abc1d781bd012d04f603f8213009a2b2c09e8f7d160215a428a8f75001238fc57a45698036290a109c13d04262bd22abc25b0a8a382212dc46d05260a6423986270d0e1ab2109c07f006e3dd40048b0106c2144c109851306c2002451b8ea304b515162b086a30bee17921a1cb0106da2bc2130c51b028e0744533425b80ba1bcc7bb413d852601fc027829d00a207a4004806b1596299c5808a4315362be428a801b06e6038c3798b090de21bbc74685610a5a36e439887bb0fda3a5c5788b131d3e2c3c27285410bce17943518b168273372c342400980d60574004813914223dfc12d81cd00fe014409e425b96020594557413d942204e40ae8f7d15ea2c0475e81650a262abc19a81cd0ef63dd452186f90036016a09cc25b0a4a057427b8139039a01fc005813d08da0a4c2398ec30f2637dc27885f90d5e09843358343086d096e12d829308da148c358813902ba13dc0e6807f001604f411f84730a4e3c6c2328413162e18042ad83010d8a08f419bc5c106f9073601781cc82730cdc09c44f189ee3dca19bc52904b713dc0ae8e7c82732b2c557815f142100260358139001106de343817785fe1b1209cc4f108da05dc29381390b6211dc1e341778c0613dc0ae855482730574761825b036e13dc0ae833716e62e7c0bb81b501d22a3c00c8139165e3d74117836b173a15a471e44f182ba13dc301879284b7057427b860304b506de30184f702ba06dc12dc5290aa906de30184f7140a287c506815d08da0a4c14c84730f2610e412f8a310496109c45940e9806605da004c06b02ba06dc08f850302ee06d47ae8019006604e4117800901d228545118a1f1402139c1b48e9d0eda36fc7498a0481d3096c0748aa102c62a5a12dcb6b02c62b62074c0e915122e0c59384f10bf903a60b1877714fa2ba42a28ace801301ac0db850302ba06d409c822f1eba05dc0198019001600bc08f846d08e6096c73184390012155c0748a7114de298453c8a6b0eee15162a28ed88aaf2a8454e8a7b153e2a9c55284e70aae101430b87cc81d300e40748b6b1646293c5bb8777017e3bfc54340e981d2109c5c38b371526139c2fec5570a8b370474940e981d22a4c2a28a5e81d300e420a80ff0bfa2a245488a8314761ddc2888ed90806195c0338771122e03a436f45fd8a8a294452d8a470eee3b642b4c61704ad151601c80bf00ce3c0c5938b330eee32ec6ff805a8013006450a8a1f140227e450289fd1d26036c0338041001106de0ae847708da0b2c12d81b70596057412d80511dc1001e00380f6866f2b940af8ac085970cdc1658a2284af1b7412b4337866e2b740af8ab8866f058c0b28aaa859728340b08a08839b140c0de813a83370a2c23285ab0b5213fc34a4177836a3c2a073c4f30466039a035c06b16b903ee6c0812881430a7414581030122025401781c080d7289c40b819b00d62954018833707122b8451382cb160a05dc53a80390186028455e801f13ea03ec02e80e3039a2e345be852d0bfa05ec09b43898202040c02880168337066c19bc1771dc1066e0508abd165613d4016817714ea066c05e8a2706ce00e4165805d0de236e4545855716dd0b2e0ae817701422af423b846d02be2c145708051036d066e232847707622cac0bb8a7501422af40358a55053a0a2c236816b1ca2065c0e0800b144e030c1b38039033605740af8ae1036f1f741e6419b89ea00b4393812882ef028455e806b14aa040c07f8b0501a205ac0cb819b009e)))) (q (q (q (ReplayFast.packedGroup 6 0x5c652a82a280e711d4039838d02e1388e27f84f90c1137fe2388463082137b635d8aca991b148c6464dcb831207d40e04cd58bae372a647cc8f194233545e64c8f9bda058c0b28c8e84730a5c11c81c09aa315a46a88bb49aeb19e415c8a4f0382119411f8698846b0ae411a8d749bdb2ecc0b08bbc9bb30cbc2e08031037d375629785e49ba712b435786ad0bae28fa6e5c5dd1e9d370e15c863b0b3e1a4a6e0c5b11e2936fe19e83ca9b6b166c3074db19d5e2a4e54984de94f3178c3e4853314f13656239846d086d2cde16a8b369b230f1421d4d8d9c4a0a8a6c0c143177935d60d682a28d4b19b43528d1298172eac60580c5189532ee5d58ba701822f22648c38707a1323629286b09813389472d81c4980f0cec5e2c4a7078d2eee32082408faf1f5c5e24b9f894e2a225cec5250cd12e6e1fe847895b3127416a872b01de2b625c3c2d1170d2e4e54e82230545043e2578a9d021d1a8632686a0966f06240f48da3013616c459b8ee4971b0d342a14b878b6a1ba459bcd751e292a3e1728a8e85c707ec0c482e3166d2e0e25382e10cc62d225bec7e5086d1f5e5dd8161180d18c63eb863096ef12c41738a9a96e70a5c1204b6f85561a0a5aec6630d612d262e886b0968b062415d859903f61a6411f81c0967b1d6413a4b378baa374a599c64d0e592be62d88af8965f14c426f4b2b894e1e4a547c5df0bb22a3a593c59b03852c8e19e837c885f0fbc077842e963f06445494b1b88de10da544ca89086d2c5e1c685d70ad52c4e19d837c961f12746bd4b098522071a582cf0507692b2e2e88aca960312b402a4afd8b2e1a5a3b8c4a707e21dc257cc09b00a92bd61208af19bc21052574c37907952b96018841095c30cec1e54add9b6e10ea56ccd7502112b561118d288e0f0b243834a6b9e2a376477246e9893e29aa065c6e901952b3e1558f80959712b43574ac19b1e1c8254ec0b515390bb61768d790211074e3a587470286074a55ec2d102152ae66be8684816702dc05942818202088c6c3415582a605520e9cccd0502074a557ceaf1542137a555c1c70c0a06fa553cdb50b012a96379811c94b3123452c4aa386260ed2550c54b0c192a7e3d88414953b02c400b4a9b9baa013419a4a97844a189a12bc2570e7d2a4e1c6856a9523088c00b4a8f9b0e089426f4a11891a0c4c508840e947f198451f46e98dd21d82545c6210cd92a2623783c6950f02e408e4a7983d629e40f74a8384de084253fc5310cd929f60178f1a94f701347314a79809a056253ac5d1095a0b8476086b094e30cbc1c14a6f844a0a8a535c09d02150c6618c863f0a15299e26b84d30cd9298e11282409403280412047298f861ca2530c2a3031a137a527c2b9149d297e018832e94b7188426f4a5986260ec252ac0710329294609981c2949f0704525c2350545291e25882e70d61290e2ef84de947f196c26f4a2b891a28aa51dc3f3081d28de0c681d88fe30b1c08547b38bb207623b1c2ab0f521ecc3f8827f0ec50b7e16f82a2946300bc7844a2b86263a42513c46f08212856077849d0211284623783b0941b15d477c4a098f620e0a502c3130829280614b81c693fb070c0e38189042d27e60ea87470eb127d62e385cd09bd274e25383cc8b9f06240e045c98b92173c26f4787869e1e1a37fc6770dfd06f61ba81bc81270d64049400989e600220dbc605036d249e28a8b44922f0aac7ab4025804a32423b9c3690ee5094e29a825290970d946c8405386d2014a41dc2d31c451b761c386dc8b4f12542d341b18a1e06c2419c4e51ee1205e1fc8f3a87770dd41dd481586b63c9237dc03d0df5201e0158e9c8e5b127c396472b859e1caa3f1c4a300a91f66251866e8fa7122434547cd8a0e3d723e2c4831cf104de29381368e7f00ac39f46f3895e1bca3d8c0331e191e4e02887d28ef700cc73847779ae61dc624f872d0c9a10e23b6c47f07b212fa39ac7f10dd637c2396c2d50d391cae24d8c088e4f0aa417646f385c602e408746e18a6210c41a546df892e12f236ec9d307651b3e05683348d571b344ba466f89121322217c42f0211195e24c8677097e1bfc3d085b11aee0e9404d810a8c930e1c24885a3076d17f625e85f99c0a1a722d3c4411b1915a625882e70d59155e22984be8a8b17445da451983d607bc0368c8c899f0f7406444198b461a5a1d5c6ed02150d0e17285d30d550cd61738dec85f70b0c1764261874e0eac23c4213807a3bf20dec4e71d8e3b620d8c4e30f89066e24683871e31051e5d58c4f02c6311a09ec1010206066a049c04b012503ae324814680cf0e6c43540018002284201bc4f5005a0d0a004c73f04663c5a000c037001201ac0008af500ce2be410982fb161203ac03f81b104c103ae03580eb042604f40008af500ce11dc23681d715e206f406783c8837b002403581030122023c1c98197037a2abc27a834285f701ac10980eb15f204f40008af500ce00fc00481030a320bec71f8335148602f4061877503ae023c5338db90e5e2bc40de84cf155d084e00d821314850d0e1868db10251098658982610186299c0268acb0f622a6a130ced1162503ae57c806b00022bd4033803700122bf41be80eb00fe3dd4521801b05f61f645848b130363148c58b847708da151405b83c881d701ac09e800115ea019c01f80090206) (ReplayFast.packedGroup 6 0x2e417380ff0d7619ec1318a9b0cda1854310861b04ae1804130870e8393146c0e4470f8a62013c1c1834a84af0d3404d822f0c1a2e9c2a88f0500ee39bc00c802f0012211c268825704e913465dd89be84af1d7c38280c710de095c651815f19ad095e12b8cd902be329a12bc4eb09a2317c12b8cce89a3057c6528c5b193231cc2af851b1d261c3c268400999a634245e58cef18c6327c0af80089543164c5504ba78c1a0ed42a88f04846b1aec11a8dfa9513013c298807f19e20d2a11ac4b30d66124c25685d10cf603fc5238a89057208d432f865919e23abc6b7860d09be25e627e84f9187908d607f8a8912f212b413180b90ba2291c25986b309263a745338ba705ce19ec07f8a9b148e1aec53382b904de37dc3068edd046a090414b8c49100a3e9c60f4c4999e6211c0df8077013625146244cf3983e3ec4647881a983f06fc03b809b1f62323c7a58946951325e425682630ba2291c07f84b30d66124c33d8c1f151233c62188400983f0b9c5238e9d14ce16b43068c8d155f09bc2ac49798ba2291c13184ad096625e460f833b0cbe19646b78aae983f03fc2e88a470d66124c2568e9d14ce2e9c15c85d1148e0b9c2568c1f0cda32347d74c1f844a186c1be85c104812e9e1df86d892f31744256897906762c6c6034979895a098c05c85d1148e03fc25986b3092619ec74e8a670b5a18342a4866d0c4210045238e9d14aa03fc17386b314ce16b430685490cda29bc2a88a9b012a08ec1be832f0032313c4238ba7039e0f6c0628bcf1766223c4358d81033225e20e7cc7d19a22f2467881cf00052e9e60c8c1f174e304c60881cf82be073a627ccf31a0e33d4611881517952dbe2408b6e989309d4647875f1b1e207a623cde1047e105253fc6b114de29fa620c3e1139d30fe54882a2975731347dc8c631a0e2f2c6698cf5003a038a3b9c757097d051e6208c47187e31245d58147189e011c3b94fbd908e0cec7adcf5b1085211e25988469f7711841e34d71855635c27a3cf471ecd246648d84411231243e162890e9e8f3d1c16882cd13113d2e1ed8f4a9f7333d45e5836719dd361648689771b0a1c9a7dbc7590eb635dc6be89770932042a7dacd051846066464f4fb389320b1c1d54fb19a062f2c1b08cf29f4f26ec22289ae933f09d43ac875b1aee35f43f88977922a24343d4891e904f209c4bb8fa7133d3ebe7d583bf07013eb61688f66921f0b0c487499387c20f6c4c94fab980e29fc1e34fa987b6251a7d3c3db00fa3d2a7d2c36700113e8e3d586eb04e93e86240847f08fa278a7cfc499092a246a7cec2c702163e6e6bb8b3c977711044dd4037873200da09dc13b17751fc624c87f09e8f12641638f4687a311bc1e84f9995aa2a727cbc22315393e562be8916928b0f841ed89cc8197032c13a4923928a0ac44914a6b9ae635dc0c481f905ba29aa3b8cd730ee137ce1c3808b1be517861e6847907e61782705c48f095a382c3488dbb1c2e0a142ee86ae85ef0bdc41d4f93854609440f44da589ee3692321c5070c853e461958414988b311412e413f8ef604fc28183b09f1f005400980ba94b7296c23c4f8d870e0ec41da846503513e2e1e2837a9f13188c116424f859a093a7c3cd850fd13e160b08bee8dd30b4c3744ee38fb63b8c3494cdb83a2336a7bec2a705e53dee15586848ebb0fdc23c46d98a6238d222bc181055a1b6220cc4570d090bee15e8418849b086c16182fb0eba09327aec12f1eb93dde6bc82fa9eeb0af41514f7386460ed27b7c5050c8d3db628185a49ed31a8c51b8a3e9ebf198c7504f5d811a06fa7abc62507f208b259bc2bd0b463b5411e414d83ea053416e8b36956b117455a4f3b83ea053416e8da29bd30b246f44f2787f6189a614cbd5185203146804f2587f6038278bc67d04560a8a789c015001e024214ccd771ae629aa094c299193903e61538e5081eb1cbc094400581f2001407a4f1186760e02787c62b1e0d3c3628a814883e735dc6b98ec11e2a026c0f94f0b870e07741e641f38b6207ca784c61b0cd12d761708b5c9dff149c26f4efd8922165c3454e458922165c1c38e449df31acc2a24ab98eb21c9a0f2cdf11af61d6c2278ab880e307940384d698c9a35a26e7c4ff1b9d3bb611382a29dcb129c7504edb89f61052535c2d514d528561668a149acb00cc789424f81de12741278d650211336666c815318a13b6627c86429dab07140e08c55805e3c7a0cfc2a9033d290e2ec8a42817f315461780bf17d93b4635b89749d8f127c16a81089d870aec31e848f0d313b0616a8ee49d7b175402a4eb994de137a759c34107013ab619d8b7d894e2df2753c5b1013607b2751cf2703d93a7626e84d90cd93a161898dcc9d0314cc3364de985ee1a7a65dc0b3197537061c68f188bc3176c2f084de9aa335cc6e08677059a03f46bb8d731dca091c04d809902fe07ba65dc1ed1ea6054400b4247859e127c3968247021129be33e8a6e82b307bc0f4852f02b108c62468de880e301c41184c0b9976302c05f80c318411a5e24886970b16354273ec5510c2139e61fc84789ce30bd43934ceb879a0f2c1c68cea85bf193421f422184420b7a2e1c5c3018d396e24885970d31394616482f29c9706040ce4e458d160ec4720c0311cdd38fe24683b09c7b14c43344e2b85b62b2a6f6c2db1bd9)) (q (ReplayFast.packedGroup 6 0xb1c708805b91a60f4c46f40098ba2031c0ab8009041e154449f80d680131744063815707960cec19f84ad0d661aec0048e030d62291c54482c105c2016c303820d02a908d613e827b1496215424c81a5097a1e846bb878b08b608d44bd82b1138108d621483ee82ab0e0c2e0823517260554525892282ab3e840aa405b818e055c06b85d100b624fe30686210705016e06381570ba212b400486b105c20b041e5833f1c062a24523833b069a1acc05e86bb0c023c1402d823589a208d4497c2ab11fd08d649782f280b71a6c2f3805a8013031c2e88157079612b41e6838f071a11dc35986bb0d4e00243038207041a08d21f7c42d142a0fbc4d04937934628544df4235832a0cfc544864d067612b41c185c104c629fc15281111f422edc11a492f8eb235dc48c842f898623c40778441135508d65c981d310aa24bc4a0893f126e1264168842e83a739dc0e94155921239dc4a140098d4e031c0ab86bb01ae04442e883cb06760cfc6df834d095a0f341c7847704c63a8c0aa866d044a186c11a82410572025c00c803100122ede26882750eb235dc48c88f1142a22da2ddca9b156d055e137815680b330bc69f8d4119ba34f45f6855f0a36058c01e801b0b7601625b9cd2b1a7a0d845f64a8b90ae0f4c42c4a89895a055477882e10d61055e06380d302ad14de33d8a9b03590cde15c8c3c846b00bc04b8017057206ac78b41ad880214c46788a8a82af031c2e881570c1a0cdc42580a7015602bc05684ad0d661aec0678235078e35bc23785370b5a29d40aa81ac8a6f140c5db41ad8ba2031c25686bb0d6602b405780ab014e055c19b80cf046a0f1c2378d6f0c1a15b4000867b0b5a0ae454484db0a6e190435381ad16e606fa0d6c2b9035a04cc61f4a89857215b400086b314be0a4435381bf1d5e08fc54b4a5f85721ac46de8eaf044a29bc0d68240846b12cc2e8860d109615b4000809b092612b433d899f1536100454486b1058208d2425c501064d08d62f382350a1a0d144258fa71f3e2abc13a484b9a0633d46698cef1796308c0b1884a846b3e841a583f71d5e08d47a38d0319a62f2c7dc890782c6241a19bc15709660cda310c50114bd0cde359849307021744306856d00021acc256867b077e0cec20086210d620a1414883830a020cbc6ec800f0b5a13741fe4157818e174435986bb0c02055c19b4bbb851e0a141204aaf8eb235dc0858918866f380405380ab015a026c2598493095a19ec067807f066e0f1c2378aaf09fa2ede01a8701002d2abe2ac8c8d050a0a4416081c5189e2f047d343378a4e1f2c200855907f213f401a801682af180406386b30ba21aec2a4854b02ae02b404d80cf066e070c25683c708de35bc26f8bb7155e313a5dbc6591cf52abe26882751f6e0b1c48c415786763c141df80c7015e02ac2a481570a960d3430080ad013612cc3598493095a174405e86bb0cf61a6c2f380cf00fe10045db81c30c421ac4160805b17821342310c5d1095a18845574bb79e0a12cc2498bbb176d2f067db8a4b05e12ede34d805b176e13425ddc2b9038a0a440c686d90d612ede78d8a4b001e0ff431086b105823edc179405b9a0e34146698cef1796157c28d8021007a16ec02d499f933e36da525c2a905562222063c0c709661aec19a811c933f2e0c3c941a58932069408440c78d7612cc063811c92cf01f442c491b947e1ac2392c44312cd08ee11d8a4a846b267c7d341d384ea1d843ab81a99236125425e40c7846a181c30286b30d762eec1378c1f0ba212b41e3838701720b9c33d8211034e031c19483270a0a2802063c67b095a174417380b9183e291c34d85e704c6055405c8211034e03fc1e3838708de35bc326809b086e299c06387011539031e108822f003200d403b81a9044a3a1c26f850d018e2e4c0e98bb709d204ac392872f0f8e1edc2a0881d1a823bd469f481d87c20f4c40e4bb7800633146578c931966139c04941d39a7a330c5fc8c6f1a463e946ae40c79f4e211c13a87590ebe1c1406381d297272e4c5db816102ca2f025dbcbb702c6324a5c9ccc317f2057c67141a781fe0ae40d381331725307e05c826f0ba212b41e3838708de291c108837b04c6307c30d85050c81307e2e08a01065e10dc5334a01857200c45004bbb8ba2291c11a86b3095a19ec5dd826f0ba2291c29880b905ce181435d867b04220ae460f8c49076a1bdc0e38297031a3a7c1204c4981fe02347cb81a8983f03fc33d82e705720efc2e88a470c0a12b46038c1f062a0c5c7b48a9d1f5629fc111861b034e090260fc3b51f1a02347cb4bbb8a620efc05a80ff0966124c2008cf10c420d2c557c2631f5508d635d82351bf52a6e2e884ad17060b841a586610d61095e14b8289048108d62e884ad046a0e1c1e38a470a62095c19d8a9b1df6166c5578979857225e254dc26f095a174411a8387078e291c12b86590a622a6c2c3860c95371aec05c82e7095a174411a8387078e291c12b8b8315360cec298864d013618042ac8f0509fa13e41da80771cde00643878fa704ea1d643af870503a63ef4063c0c906e2031a0e9c98b111a21a40e988ac8e1f3ee400442578ba212b411a8387078e291c29882e701fe013c1a58aa104ae0ae42cd8ba71ed219b453f82250c3606ac12042578ba208d42568387078e013c52385310696) (ReplayFast.packedGroup 6 0x2c4548801701c2117c34c823f004a3ef440f8c9f19a6057c5e540259b6e00dc0128bbd175e2eb45e38bd30496101421389a8804b00940f84037835a00dc03d8c22804b04ec01280c519f107c666880c51831009609d80c50006057c012413b983a30446068c13184e092c202815f1271047e136833b07860efc00484b30d8e0aec08f860d0ada16643468687000204ec5048240823f12cc00486c706760cf41a685e70a72180478283bf03a612cc08e810d0172098c0d7866b023d074e24883b0835f04cc6ba818d02d33d3c19b411f84c63cbc15d8019012a00d408f823f0d32117c0d68fbd09a209d43af873d03a606bc1ed80c502d221aa0d7cc6118fa334467f81af19f9074e6088c0d1832309c61281af8496109c74141ad99ea308c6828c7f179603141ce83968277088c14d8225173500de67a8d0519a6327c6778bcb02be00da063c28f048101661e9883e801309bc00486b30d7604ec06381ad0c0a181c2e884ad00aa081c10681af0d9e0f34230846f03e20f2c797838d046e02f434d85e701aa098c20986290c7e18dc67584df0a621ac41608059096e12641f7810903a627bc6b889be83a7110c4d34059846e2e4c0e9827d00b106be25683cd08c211bc1c68dbf03e20c6421741ad8ba212b409d80c7079a118423783cb001206bc0d6860d0822075c06b41ad8a4e06b42ac41af8d66002409d80c70ba212b41e683cb1b7e11bc230827b0c1a0e3402a8f590b5a035c20981af0c6e36c213dcf05082109de3d586eb04ea2152127c089002d031e09d80d30d66174409d84ad08b60f1c1c38009018e11bc2308d6f085202bc056860d1eb216b453a860d0ada09ec15c86b301361aec0678aab05221ac43268d13049e09dc48982cd134509de206890e849f08dc2dd849902161034178871f1286268c13b874d049e33344c8445b8276034c09d80cf02761744214860d0d761acc00480c7015619ec25680a70ada000429b845b0b2a162415c86a515560a5c14882410d6218dc59746a5801204ec2e880c7085202ac306867b014e15b40008537188d16ee4898917123d14de2468dd108020c841fa801688b702bc02680ad013615b462382370a6e292c647894285e31264085871d1aee35f43ac87a10d0a0bc422d4537991e250c13a87590eb635dc6be86850fe2247a22dc4bf13620f4c4dc4429818e174409d80af009a029c05684ad00121acc35d86070c02116c1e3846f08c20e1c0d6827b0ab2323414282910582070421484b595ca025a214c27b0136313c2088413065618a400c8237039e12d421484b7922635c448f445b8a4e3c142ac863f0829031e06383810a9200242e884ad018e0f1c0d6846108de35bc217c4130c6e137a214c3ef0215031e09d80a701560024063838306362b5400b40c780121804063440d893224bc6bd40c78a96174406343ef9aee1d64462892f1ec5031e78284150c6e0cf42568263018e1ac41488a9282771aec259813b023909ee6f08410846f120423f88e0846b18dc64e404d809a2a220f8c7b1082106b6230846f0c7e13ec2074195801a002c05d413b866a174425686bb0d66002409d81ad078e0e1c2378d6f032a02d405c8a8901360b9c56a82351bc207c415c8263021e00c45558297048218a421b823710d220743928b72846f2e4c11b8443108a26fc1f08057019508de11b83ef135e362413d43ef890211fc4e7427b931609ec708849513a908de25b823704f620a41ed89ac84f7262c6b8423790720f6c4e741f1842207c4280860c846b0f1c2308a2683e308440f841ad8ba2065405a80b91512291c17380ff0cf614c429b834b08f6123432c8c47035a10347cc832509be08d42c48a00846b08443068c8f0ada250c13a875b1afa292c3428870835b2b5407f84150c7e08dc0ab8095006a043a0cac4ad05ce32342ac863f1db504ee09d800882af0ae4530413b8ba2291c131813b07060c6c7cc413b8ba212b42a480c7078e1a9423784610c6e104a063c33b1e0a39fc20a400984de031c25685d10012015406780d301560e1c1e3813b1d8a1acc05686bb032a18042cd85d1095a0e1c1e38a9b0b76055402a809b035a3e9c5258157068a161c1fb86590871055e1a58f9f0a621ac41608156835b3d1c6818cd319ea2f2c1b98906832b2c143064157955e0bc209dc5d1018e12b40048387078e1acc02a80d3019e2e9c300826f0ba212b402a80d3070e0f1c0678ba7015601fc550826302750556240847d11d504ee2cd85d1095a0e1c1e380550cf60e0c5048f551bca06b4358828f050a0904714813a801309bc2e884ad018e055c1e6838d071e09ec103820d032a181c30280090796267c23b846f070a1acc35d85e704c61b3c19884ad017a03540aa41d3949635c473b886082ab1a6c0e981551726016411a827d92760f4c49e42359f42292c73b8a8a83a719ec11d82c10d4e10e40e98fa71b0a09d43ac8d77085d074e7d0823503a6215424c84bd0f4235dc49b427b82ae00242e880c70796267c36784ad079a0e3c1c684770d661aec06b827d0c1a15b442581cd04f60fbc35882c108523e9c647891712d510a65c98baa87df165435986a70a62297a13dc5d10c1a0734425899f0b5a025c27f827a84fb180470085270ab213f427c8979012e09ee00c870f02ab3e9c5258fa104ea1d6c6be89770932))) (q (q (ReplayFast.packedGroup 6 0xebc310407b82ca057c66f40718b2e36fc3b94025804a0382032cbcb19a6327c0af8baa8087064c2b5402580e210342ff807b057217dc2e385cd0baa17ec01280090bce08bc25983010d8e073c367827b1e9e1ef40ab83370e0204cc0968ed3052207140488065035e3ef40a38043128a33446768cf719fa14540de4071881a17fc03d85f70b8e17342fd8025001212cc1c183010d8e1d3403845bb8b762524220894a8b771114221895e82af055c194442f89be06346d8440d80f60024259863f022600941e5807b095e12cc00486c7004a0f341c6859908c21ca42fe82090c0e16ec5a28701047e18d431d868100aa065c2f3823919d610bc7d38fbd056609d44a2840c8bfb166430685271e9d16ee01284af00f600242598dbf079a11841c681130d8e166413d407b804a12bc03d85bb001212cc2fe47f188de1184209474d895e1b1c2ddcec30c7a123c2fb83cd08de104a03dc025095e01ec2fb80550e9a0f2c30286010de61c0413785ba8e9b17dc25783cd071a01543008dbf070614042d686870e991dce1c1874d857617045318f508e530aec34c47258ee61fe22fcc5f9097d1c7e69d87a08e1f125c75547019c3e2ada111c49705920aa4708407b86021bcc541826f0966009418080090d8e088c2e385cd0bf61bcc03d86cf0b76098c6b046cf8b8e173435dc49104f516ee04a81af18163d6a03dc2bb1da60e0c14787b100f5088e18082228a6f125c13ec2c91c21088e25980090d8e0aec01284af079a0f2c3068461071a149c11141af99ea2f2c6818cd302c614da0c5c1ed1a0e2f2c6778d03189a334c1b681d102c624c2021cbbd175e2eb45e380431e0504367d184c081c312cc2dd402586020092038c2b900e23d3c72d4071857217040e0818b052206ba012c4b3023a043403880250bfe171c2e685f7001212cc3638d751e9e0a5c25986c705721a6419b845f0266038454e4071804a17dc00484b300e23b0c13e407189660c04038811c8583323c11d8b030197284c0b18acc80e3043407f8301004a01c42ff85cd078a17ec2d8809b001212cc3638e5705763914065823b14de08e45ca866902fa10ec1c082c1191e250c15985370d4b0b2437f469b88d611d41e3463f839e17f608986c6804b12cc01285bb8602047211ac225046908861b68d1a819703fc1104025804a0024259830101961b1c0e7c5991d85032e18080b9004a0024259826f04c61b1c10881531d8618f430084150f6216ea01bc08d02ae0ed2012c301006e0ae4012800909661b1c2cc80cb070e124472d81d3076e18ec018832c834f125c25f40cb89660474259803700121b1c2cc81cf095e043472b81a7057208e40fd82090c0e1a040cb80250136179c1318153085e3e9c13a875f0ec21c143ab80cb128a032425f8077092e2aac159829708b6090454e863b064e00d2065c0cb108e3ef458d442f972621a440e8d3d000635045f68d3f09c6007c63c855f0e5215fa0e7c4b3023a10bc2598037017200243638599004a09bc1318153039e18322ddcc8f10dd073e13784b300121b1c2cc82b912f2156429381f10d3208fc0c58019039e33d2217c4b3006e00243638599004a18344bc82b9013609bc6fb85590a4e07c421d8699047e070c03b842f128a211a2abc2ab1ca1152e37b83b488b70fe4380413b858a1c9a01bc26f0966002401b8e450a95032e7de8bc5108d00de2ab86bf096600dc2ab86bf057619e401284b3019618342b685851096000404a811d017202c405a810d14aa08ec01a8c3e81971afc04d80090c02380422d8fa70472025413a87610eae3d6c4a280cb19f233b409d8c20819725140658cf919da308425f8057073e125c4e8445b9c02025422d4557896600242a5c26d0d8d14de40e8fa9103512de425860c88b733d46778fb91796308c1cd80c5106110be02c8f4b08530f844e6440d892e155a02cc059106d0fbe27d832c8787120423e89bc872f35e439343198552221a178c2c91c390b661648d70859b0b0c6b842c18582125c25e87a10f5635cc37582cd059e1cac462872713050b3624b84bd0f561bac41382c90e4e21e2160c8c904ea1d843ab84bd092a23d2012c26f004908e623f847d11b1055e0198a00804b0c040124073916e2b64478402585820ae4039802503e2002425986c70b321a6431d815706fe0cbc1c38ee7078d055e25980090d8e0ae42cc81f10d3218d431d8e570c0e152411c82cd02ae01b4748809082af0ae40e28291053a055a166c32f070e0f1c2368157052236c211cc2b904710b06012838100e639bc01281f10c02152c345832f06f90ace4f8844113d901ce012838100e604cc15c84b3001200940f886070c0215240e0818d056501ce01283810966002401281f10c0215242a58073163e0ace13d827d86021b1a039c1f1032a03fc25783c71ade137c112827b0d8e0acc16c807284f70aec111cf4f0d3107c622e8fba835b2484496892915b2241201bca870421009601286070c0a0cf40278009096600da09dc39f10d5047e24b85fc806f0c0c08e86c71cae03fc08680b901620aec10881a7006e30fc548818d00f73d3c120403787060aec0188a01038e06347a7402584da047c00484b30d8e009430685910b2e29c2012c4b300121b1c19d834d0bce180478282630cd636dc02783bf03a6394c15d84b3023a) (ReplayFast.packedGroup 6 0x24ca0eec67f0cf607746ea4977946a058c577435397462cec1a98a94923f0c0c36446418cfa19e46ff86408a7f0d3429f89771bc2247a4bcc17508ea118c1d981cd076125de4bb834d02ea156c4bc8a7d036614fc57b897b143a0d5c510497b86b60d7c5ab497982ea11d423189790f620eca4bcc47508c6166c1db497792ee14fc490ca25168e0d7c49049778a7e250671c8a1d06c22cfa29fc53f1281248e4af8b02906705d423a846301d220741db453f8a7e257c4918b2902ea0d3437b8de11aca08fc5c284710c521d3a29fc923069a0dcc1ba88330a7e058c592850903262b5a29fcb25120e14b45ba89070a1a05d44bb853f15f603a45b849779bc20e4c0ba87b1032e1edc2de89770b03157c2f4858092ef05d45af80e915f520ce4918b2502ea359411f88329283257c4948a2492472504491895f89fa24e2491c923144925061b68369144124fe0108eb6832719fc33e819284fb120413e417582da05d2321c67d0cf614cc333417582ea2b343218175142524f633e867b1c790d4e1a9873e925328741b78a209217241c48584e51621242e57d837312161502321c93d02ea190c1ba8afe906713945b1464382ba05d449e86430a2a00f457984e71252150a321c93d02ea057433f84750cfa0a8423584630cf2142449f83bb0db22c54419864316210eee01e8af71d6a2a041dd8afe927f1eec746803d1dae2a02321c23f0c8524f60bc8175160524ee137877a8feb1fd440d49398cfe19f477f4937805e06cc068c0d11cb1006e00d801d147924a63dd8e8d125124c61cf830c925b17fc577492986da3a62491c36b16d914fe27185e90a7d24865b683611441247e48f8a2116860d54592491f923e285c1af8b1c923f0d441b58a18923b2bec48dc36f15fd243e58685ed15f5242e2f68af70a5a2c32483c67f0cfa142426f430989d6100c1cc830882730f642ba8138920b139c1a98e749183148c297817c90d714542a140eb8a2a03aa2edc2c90902176a13cc2c505e609e40ea45b58b6a1bfa41cc3e5013a20e2423c2c709323842422c2b10aee04e241ec67b151d20e624c8481075520de16e891a906b0e1c6f14831847e3152414c4431a8d209e41388291a720d6c6a3482986be0dc4699482797fe2fdc1ab8bea903b06cc3d8481b8a42392224dc2c909363ccc2ab4725892e1c9475547b38942344a3b9c46709911d363a6883507a620f23a6c3e107b6272a38fc4970bf11b3e1ef83e510611a3615b86928caf121c6bf45fd9eb2169433f8e0684fb125c155827c8bb70aac70786de8a170aac2bb8d6b0e4d13461c384b101fe19e47058bb50ad216742c585dd14b511de15b86bf15f90d962298e50866f177425683c683b3162c0ec42e98b3a18e434c40e181c20f2a161c1910f650ace1158f268507176c58f4277853a00042b6828b038906b60b1828283170b5432b4169893e3d1209cc4810271055e46d844111b104ce1678988815b040478b4097892e1c7c25e409185920b14161898c80e32f6c1b28bf880cb0ac43414025804a002425980650bee17ec2ea85cd0b8e17fc13682630d8e3b0c0388097015a02ac05383c505d20e046ba86cf1e9e09ec0ab845f052e02440d58336812302447744097896609b4363826301ae04441748d75035605a2038c0650bee12cc004826d0d8e17542e385cd004a025c04d80ad078a1b3c1368ec304c601c413d845f07a1025e03285f70966002413686c70baa17fc2e385cd0bf6009406b81110d9e12cc13686c71d9e098c17481331d860aec1378d611cae16c411c8097020609ec11d8a6f08be117472a84390e02323c0c581ad0566246426882d51ce21a7a0c5c277031621ca13bc4970932242a0c5c909097a381478a4133857600c413d802f1e9e11942858eb882131c1c3d440d58f5221ea048c133006901ce3f883c680cb009400484b30e9a1b1c032860500e6124406a868a80e7098c25986c71d86034c0888ab50e5218ec31a80730113129c67540738472022415980731231022638084bd0f561bac13a85fc80cb12cc004874d0d8e00943b9808904c60192044c3870b2e074c248868b0112183427d80cf15d20cb2032c74d004a044400484b30d8e206c1748e5704de01942538f3f08b62e7c1a2833b0122029c06783bf00fe005c084860d1e0a156427e803482131a343ae8f5081232e7c1a284a71e7e0aec55a8eeb01ae274c21c8477071a19a413d8a6f0102367a032c74d004a044400487731036019404d80718e0208e404884bd1e8e09da032c26f0ee6009425980090e9a1b1c40d8111045e0f2c55a8ab700e218047828729047e0194626809189a20acc48c8f9b1d810196380806509a20acc48c82d504ea1d646bb8d7302123aac34f8041084e224404f81d118be3c0c6674071804a12cc004874d0d8e1dcc40d83cb156e035c137860d0d0e02440e680710315206e057826f1d451dce01284b300121d3436382bb1d8618f40e7848f082a15b4300858508261fc4000846707ea3bac76280ab014e29546f5824104de098c1478153058221ba3a6c11700491c0624b8499092a247231fc46b0791188604e8fac8bfb22ac46488c115b221522ddc09d15791036235847507990f4625384368317062c64785ba835f119c1e840118022002c04741938a6a137a0a3c2c70e4d03864e9834a8123)) (q (ReplayFast.packedGroup 6 0xe6c52240e192f20d4a068c02712be0e0c013895f018225e429f817508ea251c06881b516fe058c5718f2f0a6a01443ee81db01c10346013895f01822c0c58381630a06064c566402792f2009c068837b169503460138b1d01a22d1c01580c106fe25e429f817508ea11ac1cc893f128e36e40b187b715a619440d88b4c81a303040138b1d004200ac29f867f0cfa13f40758b4b09da0e64186876b0f8603440cb839f0c7e2d321cfc5eb1bbd03460138b1d005603ac5a583990182008429f84ed061a1d9c27e81750cfe19f43e084df01a208fc5a740eb804e257c4bc86410c022d4a060c0c1004e03aa060c027018228621bdc1b515ed03064bc80c1145206d45094353836a2bca184c7dd03bf076c206414b82960c220a0caeb08c611c42078adb080624b44f040c1828200ac29f81750cfe19f45128a2d142e14b426f8507145e077c3b287b71b7203020efca250a2a14445078ecb146506ce1c18946828300ac29f8a25142e143c509814113f61fb40a5cdb90f6e1d920a0c5b112f224dc20640eb92be2862068c50d0a4614945a68b510abe185c36840cb82c600f407540c18e7e280a022c927159900ae4bc802b03662d7a015c027167e257c5ad898316c62c8429f817500562b5c6db805104b22d940228b610fba2bea022c5110c2e139c2af81b11e0e1eda015c027167e260c5b18b2112be2d6c273853f150a1cfc6dc87b7028221aa013c979008a009c5268afb066211d423580c0804f25e4015856f008a032c5ad833101a206cc0a58b5f0a2614fc27380271b721edc1cf8b6308c619e42388a85082e10244bf89e30aee14f20d9c1b515f5052e0cb856f008a032c5ad84e70a7e2d7c0a58b610abe17a40d98a4d073e2a9c01341b3808a06cc57d414b808a032c5ad802b066205d423a846b02950346273853f02ea11d4235850715f606d45188b5f149a0e7c013876b0f8603440cb858116c2052e3288ad70283058c50e40d182ea1f32065c3310d36011419880cb0bf62da2065c67f0a4611d4235867b0bca0f240ef8afa808b19fc33e898b008a13f431f40458ade05d402283990736032c5bf81cd14a5032e065898b0ade01141cc839b01a225e429f8175036a17fc5bf8a57146224dc2838a7706a614ca068c979066211d4235864116fe295c0608778808b262c2b78979008a0344581864116fe13b429f81dd15be16b449b814b14a503460228979066214fc068837b139503464c58045019607744bc8641005617bc57181631451032e3bc898a808b262c4bc8175008a032c0e681b514a603440a08a388197262c06585ff1606262c06585ff0ef30cc423a846b079205060ba873b159a1de401540cb808a262c0158979066205d423a846b0c26194406580d1028224dc520816313f50506532816313fd0346198847508d60502065c33108ea11ac52980c1805e06cc06883c8808b179c4c5856f00560cc429f817508ea11ac06080450ca2032c5bf8adf09da052e0a58026819711ac23a81750662262c328856f0fda36e43db856f09ce144c29f8976808b179c02281750bfe2c0c534873b01951de60b18a128183262c2fb8979036a2c62022c04501821e1a320c67f0cf23db22b7c98b0ade2ca427e867f0cfa18fe29184de8b5b0cc423a863e8adf2c844bc853f0a2615bc53685330ef21eec57981b50eca2cb20dac67f0cf2140c0da85ac8adf00ac1988175142e058c568873b0d3514ce0228e9a805700ac4bc867f0cf214cc59685030b4a262c2fb8b3a8a6700ac59089790a7e05d433f867d0cf219ec2b6856f1652144c27185ef0a821ed44828951128e25342be839d124a29240d9860d126214cc7238b390c822b42498c53f02ea118c33c84710a0e04d420b8933166924162b7898c8ca31cec1e446419c5e1cc4658881b0ca21954368896f0ae225722b7c4fd066219fc33e84df00cf148c34d402b92f205d4033802b07322562015c02b09fa019c4c489790a7e05d4320867f0cfa118c33c8471082e2d8c498840912b225942ba84df0a922582015c067131200ac4bc853f02ea118c33c84710ade141c20b89050a2625245b1840912ca25542ba8d8a92933adc6d489a2920b2d6c5c28399081225522b7c06709da262401589790a7e05d433f867d0cf219ec4a4890516b60e644ad895d061a255c2b784df0ece17ac286873117021b44723852b15be2e243278cb0920b2524033897902ea24141cc85ef12ad241603384ed0a7e05d457d8a31149a009c6dc87b71209252603384ed131200ac29f85e71292144c2a08d8b0f6e10146dc8eb716ad25260338979066214fc0ba8b5b07323e0a033c98912f214fc33f867900ce2d7c28185a50bce267c5ad85131b1610145ab4067930626246ff83310a7e05d4033853906f62524202840916f1019e4c48dff12f20cc429f817500ce2684204894906f626440ba867f0cfa19e40e6850314a6137c2a485a480cf05d403349a79c8e1a6a4d1c5130bde33024d0c1751722073452e49319292100c5ab4027804e24c24cfc60116d1264627e817514ae28c4583498d86620dea4c5c3310d3526264bc83310a7e05d4542898906fa251a4c4c17507320e6c54681cd1479260e28386408a6738bc33f867d09be14cc63a8ad092f719f433d853304b219a21a9c7751b720d4a4bbc9770a8124ce4a889490c5e) (ReplayFast.packedGroup 6 0x10e20b7c16f02e905ce0b9816f02ea2504490417583be3cba0b9c91d1605018e015867f0cfa018c294817312f6137c2ad84f11d16138427d85fb0c0e006c57d8ab1161a2c1c5798b11162a00b42af83990a2e185c3cc8ddd02ea2a02031c02b0cfe0a7c14a86790cf6018c14d8527078a17ec2f286c50ab607f40f4429b8a4e11d4231847105363c142ad84f11d16103c1d8860715fe2bec5838af316220e641b1840313910a6e0bd815d00362bfc5668afb15622c34509851b06e2007c0718a69009e1f2c00d8ab1003e00f4235847108721d34121851c80c700ac33c867b0d3617ec18086c48057018c5a9829b16f62a5400d8ac900562cec27a8351100e1d9c7178a3500362b240af8cad15de25ec5d2402b80562e2c14d84fb00362b2433f867d09be14a43bc8aee85370a6c0318b5316f60d7c51a429b80562e2c14d8aef02e6253a14dc02b171610240158b8b0cce2e84291829b0836018c5a9801b159219fc33e86790cf625444a98e8b09be2e8c27084fb16761cdc3998cb1048619543388ba48ccf018c2d8869a8537018c14d86668e6f00b46dc872f00ce18bc095466780562e2c4a5840982f62c62015c02b00c62d4c5bd8ba508460d74238846b086a233a015c01b159210240318b5316f60d7433d897b15de199c335824300561fd2333c063053711ac238843680c7006c564806305362e2c204c16514690a6e0318a9502ba006c564828d08c60a6c23885271d162e8c12082330cce2cec20b84091339018e5bd8063174a11ac14a829b08e21cdc59d8aa90872109c3c98aef04be092c4d2836b14691cde03187650a6a149c5d28b8b15de2aa4213824b0e6e2a523b2c063174a006c564846b08e2199c5c584e90eca3dc43da8731155210e474b879315dd1d963338b8b06ea28d2333c67f0cfa13ec26f40638cfa19ec2988aa90eca2e2c4bd874d0cce2bbc20d80470ed6018c1348f0480c7090c5bd801b15922cec27a806315291de60af8a348ed72dec51a837116d11d9651a8aa916f6006c564801f02ca00ec1ba805f0dde1cc44bd893d15de090c786474d8cfa19ec5ce46e99be235e4374473f87ca384238dc13d03811c662d5850107651c4609081a0849f020c12747038a06112209ec13d00fd1bee1538e1c8de30f9426046e5831207e40f746cf892e20ea328c3e50b6b0b4c2da464198a6336c68a463f85ae07dc6d145cf892e0d4a2e0c6b70dc916b63eb815f02ca33a22c0c0af03d915be0cc8cf883c307840a5453f8dc61a1229cc29f0a7114f604d8f66859f0b3c37f40cf81a6033c03f453980360702184c1f7061114ce1558a0c8a270a9c7bb8a148a23120415588468a1b12041558e768a131d341ec86ce89fb1e043d2439b85ca0e6a276c009159513666bb8a1489771c6c25d440d857a166434943e9857a31c21ddc48f073f1afc2cc8f2a8737174c0f743898b32173a1bfc4ab086d0dee3d18d7d0f890d4e1ed84be8623122c25286b509910c3e0fb8dac861b128421b430985ae38da160c7cf0e06028a12ac48b036b128426441b3895211e20d8c2d1107105d6204831082970954388414189a613642d4405d8072030c1b9805c81d313a42a040e1856215dc2408684818313fc3438e6c80cf00b418740458a623a7a013c03300360e2438c401b803605d40138d6508c611c411f84130b8220cc57d402b884a2aa200dc0c1004e05d4033801b0056257c49180e916fd00ae01381750055006e0ba802700ce030400d802b969603a457b401b804e0114013850903262b34013890702ea35940a08509032614e401581b1047e019c060850d0a7e00f400d805d1d1a1eec485406781c20cc433f80270cfa14244d380c1004e241c0ba814b00ce2c1c58181cd0a46291440a8b0c80cf0cc40338a24836303040ba80c5160e0734522414b94262b34198853f0775006e0ba801d00360734546414181c2284a075c3db13cd034621b866a818315b4013890701a20384491806707020302070c027008b20cc02285c081a315b401389070a720304065c33d07010306013817508ea118c2388de10dee0edc418874e808b009c284803308c611c4420402b853e0a8414a82c0804f05d401380451e5e0144184802712be2c0c0138045032613840ba8db701a20304015853f0bde2bcc49f8db90f6e096458a85110a7901160658af30056034429f80c1004e257c0658b030bde24fc6dc87b70089032e068802712be0304015853f01962ca401084ed07320c343b5878901c219e433d83e907d612cc2f3891f17150386013895f018200ac4bc80c3018a29cc49b8a5281970344060802b12f214fc0ba867f0cf617bc27180e115a2058c49380cb0f6a072c39880eb073a2924518893709a629b437d8b310bca17fc59d40eb804e257c4bc853f02ea06ca070c02b01a217bc06089790a7e0e6449f8db90f6e249c4c18aeb01c2052c56d40e18a1e050457340d1804e257c060802b12f214fc33f867d01a203845968b7f00420e6c52b80eb171e14b426f8507172206c45718163007a2c1c49b8a77018601743788db90e7e2a320d8c0e1004e03ac5c7817500a21f7458340eb81c22c1c070802701d62b8c0ba8f2f0b62077a075c0e100560344596839b14ae009c4af8b7f018200844bc853f02c6038c53b8937160d0386068802b12f205d40e681b501c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1f0e31486850ada28423e0c68708291ee61898a591c2e167451d817282a307e40a8470d8e1a301a3dbc42709351ed63ac8f628f3312ac6894789895a2d2200dc1ab003505de164867703020aa40bb4787988227923c0c2591e911de624285ce8ed7162c26f4767809e1f2a3b2c48b0d311d3623f85ce8e6f174410685990c1d091616d82b709220912397c28f1b3110263b087570eb235cc16484970902102448b46318aea1cba27fc4a3099904ae11986310255039e27f856309bd00a6203802901cd1cce15385368e6300242a24293852611b4357472f890a06f22d6c5ad0fae325c0b18cca8e07126434d46e387b6384a354c5d116011a6e1f288448d2312043f787c48ce7124434c4671844e3cb2333c19b0f25039e06d80e68c9f0fcc41a462783f6365a27cc4f909ee1a4211fc23f1e3d07a6080808104ed06b66b283b482a30b740c481e902a219e415e81ad0102040477641ad857a19e416e818904ee37d40d645c19f4612f22dfc4a91ebd15be2b78c20849b0a9c12645bb85ba32ea28dc20d0a3506d624381b48a73121c38542898d660a22109c4ab04250f2617283c885d31244174428d851a14e22d9c58f146d16ae16e8f928a870b9453c442f93ea10ba11dc1db1e15006e00d823a85c30b846e9454183363b840818101068e093c00b83211c5906462548e030322077a29fc4a903be1ab2296c2b705b60912114c2290c4d14a61f083e51299091635b82450b81148e2538ebc8a3b0af42d18c588a37022c59345158cf23dd2279c2e50545007e28f824b09e6007a1c4c2bd071113d6153873e82eb0cec0ba44e99f461db2272c1dd013a2b02271cd91148d11ae79484c888d3129479b44639d823a9c78a41d183a2334222bc56d122d11262408d708833308c61384271821102634f85eb097d0e260fd838888071b2c6dd42898b0a100c357845d08d236ec144856a88070a141488dbb08c215aa1f3c65f030d0f262e986b085ff18f46bf41ef83de11240f442ef9b6e18fa160c4a70676192a0ecc2c71f0216ea0c8c19103b10a7e22183e109810a6e23f82c70afa06f214ac4f91b7909262f183a4848b019c3564145892a0512109c3f90871077e32f865909bd077624c85ba837b0aac6b641b7892e11f437187c4835b062437281f903d2365c38181be83330b042df418789521aa207dc48b0e1500f62ee85d709bd007e00f815f007a03ec0a441758fca39ea033c52b1b761584704406389ea018c721806682e7158429684de82df0aac7b1414588fa12f2074c49f05aa35dc6b98ec10d3e026c2d887e281c712b41c685d70799034628286988127120424b853e80c7007c766405d88d619ec238893d01a100b62d78e6b082100ae015801b0cf6038c01684e909c605cc55881b7157d00b6049802b005a018c0ba816f01c606640a280e9007a090c00d805d030e1ed43dd8e2f1d1a06b465a8ac6835b00f400d867b127a19ac20d881b196a2aca0c3c5150cf219ec2a085e70d8a0bfc487405d81c600ac016806302ea05bc0498199028a03a402e87b710d501760c380e3005600b4031817502de024c0cc814501d21454397805d1e0d061e016816f01c6024c0cc81bd028905de71882ee80bb00ac016806302ea05bc07180930332051407482450492006c33986790cf601744ef895302fa0bfc4d982ab05de1d643ad8d7d02ee25f40fa8209132a27640c385b313ee02620bbc1850ae6106404c405d8a2a006c33985430f6a1eec3988e8d042616dc0c38b61158627dc00f812b18f2017415681ac81d3090c0cc801b0cf219ec5568ad715ce2b34274801f0bda05dc28782ff01d200fc3db87b915a61cbc3c4893d18f22bb40cb81bd1e0e157c57186050b561b241c984b307cd06f633d864f13b9066600d816302ca2ab20a2c09301c605bc0158063005a05d400d86790cf605145868ac315ce0bfc28a803d02921cc436287b50bce03a20a2c09301c605bc015801b0cf219ec2878199007a05240a287311562000c3da82ff0bda249c3628605157d0666071809302de00b456b817700762a620bbc01b155a007c28785ed1d1e03a20a2c50f02921cc43da86790cf603a42f385ed02ee2bea049c0e302de00ac031802d02ea006c50e8a0f145a282c2f684e902c2024c50c8145008e281a0a2c01b1416058428a80e90f6a1cc40a48243127a28cc74b8a0681c7018c5128063160600ac17f86790cf61b140318b0316b600ac01681751702006c55d8adf02be05bc00f80e314e6034c23a84630c0a2dfc4348209028a294c1db80c5073a0664410414588ea118c7378145012905be031816e8327115c3ad417582ea2c0c57d891b02ea2c0c00d8ab1159a05840be894e82eb19e433d82ff0bfe1b120b9c01b09d21394562416f82de2d6c5b68371144905be494837306ea2d5a016c063005600b40b785ff03b905be581867d0cfe391c270816f0e7609a45ca416f95f62bfc23a846b14d205bc0ba83c882df0dbc00d8ab102ba284c00f805d1d1a1eec7b8897b162900b6031802d02de243c581402d80c600b40b7c16f0d3500b634d801b15622c34581850f09d22bec0b98679032605d40ae80e914261edc397802d003e04ac57985050a022c44583860d0abe3c3c4eb402d80362ac4274802d1e420e6458384ff162206f457f417580a21e4c23584711cc6) (q (ReplayFast.packedGroup 6 0x1b2c3668e57025e0472109c48f071a052670b8412825f0af424783f1094e03fc3f68479071a0f0452386590cbe163470b8698825714242fc410f9a9e0dd45fb404b858a3df2024cd7d104a204200cc80f096604742538019086e0fdc239847108be10ec024810f1262071c025852b1061043e25387ed1922387c3f9404b8de6129c00c843707ee10ec326804900960bec0aa81c70cbe149409783e1021d01e61f08078821f01e469c8bff06c2357a03ccfa7088a267439989ec803312cc08e83470092006409882130f3601241a380190262084c1fc8345009601e41e28bb50a8e19a203cc7ed1c3e19a200cc6f301fe0cec01583450092012c17d84a7011a01e43268431021e135c30a86590cba154c55b801904c204bc1f08d471266348200cc0190b5e0ed437b85ad025e0f846a38d5318da000c6ac844509de04aa097c15511ae05244c7811f0ff63e9c3758d8905e5043e04683450b1e04bc08741c788be163c046868a8293235c24b898f0d3904c654e883e821f1bcc0878c5c825f163c04683c5076a16cc19184de821f0a1414881c5038e04bc10b4079811a129c421843907ee163c345404b80920e1c25384b31cae1b2c36685a3047a12445cb80f500f2012c21d86a7021e047203cc387067601e46c183b081eb040473c4079811a0ee402288690239012e11e8b971e9a168c0468daf06463a7c323861d08690126259804b00f203d408e833b0876199460a86f302622e7a002c005009210f2098ce67070209a42aa40f58096036e7a083f7067610ec06d87f3173d036e7a083f708de211203cc04b067612cc365843b0d462e7a025c4b30a1201e408e86f31a02085c13484b30a1201e408e86f31a8e340410b802b0472012c06d864d0a3e17e206dc5091a8e052421d404b82ba2d9c253819708362ed42b487ed16ee175c1e28ce103be10dc699852100961384098845f0672000c4988775003203d203cc4b30d9601e433184e3023901e625986cd0d021b2c284802b032e106c08e8b41020a1bcc3f684e316ee026c351865f0cb22e7c2c683bf08661a2438b84c1190e350469f8cdd1a861e9427580470e0a157c6348bed01b6007407987130b7a1b542c1857f00f2133a38bc8d30a3f111447441498966142408e8c8b0de6041420d8ab719c22544023851f0496001438b8739029205744a34951847217e4222895111d917e646b8497131e17e24a8c497097e1e846b9869d1d5604ca41fc83f010a005a4a7c2a70da513ce33d818909e5211619d8c07162621141c0494d8a12351a1d5c4990755252e3f2843e92930cec5cf4947842e3402075c3e501d516564cb89c50c5e26ea2c4c3e507b626d229fc2e70b1216540ef853f0bee291a4a0c3d9108d24fe1538e769087117c78e4825904a1f14421458f8b42163c26f483f907e005a49ec18903ea06fa49bc3f70fe524ce1b48d4e82670b4c0994931953a0fe420083d0925b0f841ed89d08e13130438480cc9253111426048498ace16ca41fce4d1b8906be0d783d0906b1bac0b748338f561bac7be46278b32189a3d4c18903f606fa3c1c3d31c19187e41f83d9109109ae17c826b0c3d0d0e51f83428e8b390474840fb8d7a03ea36dc0130695188e1c68e1689fb13f41d04459895a0b9c07f86790c9220d404683f5021d04967d184be8247048c09286da87470aa41f2847f00fa15e43d4876d08b20e8c3c186eb0e8a188a3d4c2a90f461eac3a086eb0c47068c13f8726834701f42bc81a28b1b167c2c684de84bb09743118e8086a707746bb87a1093211fc1a9478f89ae32e23b7c4150ddb19ec258883507ea0b9c419461785ca13b22bdc481097e1e3c3d44571891a14ac07f84b10cf60e1c2eb8a5b063e3a4224fc4990dda0772242c49f058e18c424282ab037a35c4179857b0ae21d646b98eab1e2a145c30b876e8907120c7bd490f921e0cb20f2c2ab013a0792493c7d31bf2376a492cac11d81248e35c8aca92433bac1fa80b2923f166c551491d8b6237a23e1c2c5030227e43934683855e04e22b9c7c30d05019615882d5090212fc37f87a10f4635cc6be872d00ca1a1430b851709d615cc3b7491b9ae62cca487c00f07f90bde16482f692171b2c17d46d3858a38420e9c599095e19e407f823d09223bf41c381d31c5214146fe808d13ea10bc196833d0da5241e20685991b8618d44fa842f0a921822123c2d50cee03f46bb8d73048e02623d7c7db153d102624f82d5054e0bcc3ac8d730d3e1a7428b8449122e1024315862d0f5d155e2048556920b1acc1f4486990d2291a435c3f10f9921a61e28334908b13ec01e48418a0a0c9a296c4ad0a5920ee03b856d0d1520e61648e7110751abe1c38e1a8b8b0fdc54b45638cf61abc14982851c1211e42b18dba8513171414443c98cc60f22419c321021d040e246810290630cec1c38bc48d5b12b435644e389c60cd2410cf4913a51c3619d869f0d3a16c4326870c90371a8c0334815868e0f42403c33d0b0d172e2e583e68d5b1ab435885d10d991fd67c387a88fdf02bc2a047ed85ce3172296c48f0a5909162568244882312b42964103870e3c641f88103020210441a38d128823005c1908410819f066c2a080ab019d1f5e213872c8f9f00ac23c47c18f823a4218ec33b07a22e7c5be83f707f217ec7c589f5063a2a723e6c33b06fd) (ReplayFast.packedGroup 6 0xec44a4894505fa04c4680401b803616b2224c6110c1e0f2c27b833b068a15621e0c3c1087510f61a0855487630ec4002810d04ce0f1421743b1800a0bf4086813104e20f1416d8acb07ce0ec2086c131021910be21d893707a10a361388004829f0a34527401b85f2006a086c2fd021902b60c4879d1eba053c05680b2805f07dc0c482b5005d02862b680a0885319e42478f18836719ec0d943418682149421d43e989522d721f3c38106fa0f2627d8e32809b1cec02643b989ae1572097c12f07710f061fb86688773129c21c88151f123632081c4a7020508a61fb8228876b0cec3de42298cba08a20adc17d1182056a187c02d082500be187802f03810ec62848d0086ff19f42c7828c86d3163c52c40ad815a137a19cc11300090c762698ede85df0f1417742fd8602001217acab70fc210ea104c499097607720dfc5670bc904ce0e28503037d04c617e8004825f11c47ab82a2823f11d4603802a81b70abc463408d86ea0da45ec40378bba0f9a002c03709660c74259811d025e001401b808d0a8a0dfa046c037067212cc08e80370de60bd201bc037105e12cc08e812f011a00dc002854501b60f8410489ae81b702340978545000a00dc1048fa71a8d023617f8037100a04bc06d82fb02aa12cc002811d011a098c01b83b1119204cc37f85b1023e20c47d3411f800a116c08f864d0261036e0978037000a036c7d3894c87630f94461412f825e0bfe2598aa4825f0014012812e85c7123c17f412f800a12cc08e86cb011a12cc01b82e3105a20ac1ec812e85c712cc08e80050d96023425980370b1204be17184b3000a1b2c09780371f4e09bc10b8cf4864712a479a41c7894e10bc4fa8345099900de01b880e8263371c21d83f7068e0d140e3813085eb0014259811d05ea12cc08e80050e6204be08e84ab07e210dc33d8323025e1b32171c11d0d96138c3518948806f12cc01b831d05c502c635180b085c712cc08e8005006e0b8c398837f84c60fc415c82091b8e1e6429886691e12089457a42e3806e0b8c19cc4b3063b047424683f101fe12ac42483f11b8e37343a780450f310b8e2598aa50966047401b800509660b8c17ac6cb0f4e098c1f882f51e82142217ac4b30d960fc46e387991e8214c4334833911f50b8e01b867b025e12cc3668bb50fda00dc1e28798811b1fb405a82e3011a116c09842e38fda116c54e864905ce1b343568bb50cbe196401e858f1ee50b36293843a84e722540ee885e84130cec1bf8b9f08760fdc13187f2806f3e8c01b41d58ba220c201bc037000a036e13180da82870bd46f84037806e11f446683e10e2e130201bc717098212f41ed83e10932082442b8005006e050c1f283e104e6074c46a4143897e125c0a188ff047a335431d8a47016316cc0ef4037806e0f8446940378d0203fc0158005057212cc25f849702861bcc3f682e7112a026c05a80b109da1ab41628df10d9a197c32c84490eb22ed42c786290e8e16c401b81d502fe30fa0a1c8d7028623b2139c8d10286239a104c8cb11b2050e1f089288257290c0c8409189520f2203cc481118d0126190808d0769006637b81c2800b12cc08e800510d612cc08e88c5101e001400c80490b32123c15e86990c7218cc21783450f310126024800507e2006425384b30d8e371c689834500f2387c32e83c5085e3abc3048e231db501e62538d1307e2371c326802b01fe066c17184b30122050c104812b0c1e15b448b80791a0104ae1e28209021b340462980c317a9012600c85d1148e197c32c842f170614fc024827280f30f6c3c340498412153430640059bf60064002859b070e129c07f8049067620c42e385cd06fe10ec22f847114b60c541d84049901e006400281d30b5e0b8c259810d0d8e01242ca812b11790126024807902aa0b3418e89f313b60f84399431d836e2402166c9ed0bb627aa095c3e11ab101e645485db114d01260aa80790092266a086c019000a074c2d78b83021a16547d388bd07c2350a086c155114a23a447f862f059a22da024c2a7112a0b14179875b1afa23a422287c511a900162598005023900be0178e52800b001400c8ef90092043419d837f063a117c1f4410d900a3d6c11c88130dbe1eac37580f9100501260028019021a0fa422f87cd0091043600c831d0093231400c80051df201244a2810c809308e44a2807911ae1ccc44d4005896604741dc82390032151417180050092204c3fb87a3092e12f47ad8823105e0b143864005803204ac1dc8545000a0a461ed88de800b0cec1a68105083634cc1bf8c8b08762e7c1fb800504861fca095c3b90b5e04ac2ca8fa71ac504ae00c82e30772151409583c11a8d04ae496812b05210f0611c894500f2235c6c48536877312cc08e84b30926395c07f86c70fda00642e88a4719e22e7a126c3db093d050e11b8143092e3aac3fc87fb0eae1bac14884be8287226445488731176050c126436184ea36ca148c4b307b61e1c6f889928257125c0aa87610eae12fc2e78428821f3b0457c8f14803312cc00c83f10522043c19d837f0239043e1f884a7096600ac5a08d13068a043c247821308f1043e25984a70056040c08e8d1306460fc46e3864d0de6253428482370256043c74a8d9d08290ce626b84dd1d62154c2d28d551a9e17a46a94323976a0f143f642918966))) (q (q (ReplayFast.packedGroup 6 0x82c480418785c608e4095c4990b8100ce15d8679112a0b4424c84b30922129c01e8033070e138c04d80ab014e1b2c0c380f50216093c00b86950b1635dc3918dd11e9e1d643fc8317068a04ec367882712f900f62538679092200f4095420b84162b82081c2a1020515d613e885e8ad309d43b0875709820f6442c44e38066138a2b3c317002d158e1638e0e85f30be43ac455f9f4605122aec27d1bf5114e22981468ab30aa44234555855211f473b422d8c4a08b21b4c42f06d109f613e854b822623122a3c44111d1151636788fa8337066c7a1802a823f066c290811e84fb044413e453f9142110444f451b8116166c2a5851a8a4317341c3842f13ea161c18f8e3e89c712442d1818688cb0aa4725427d912a229440784e304fa119425985210762125423a852f0249148625782eb01fe12442d1823d070e061c0c686350c76335426f8a470db20cda232c3b1039e14840e9826304720b1446f83db1202119445b44e389c60c643f487610eae237c3a6888712020e8c39888fa8a5f11fc46f44e384fa0c643f487610eae124415d8679058a03fc257838708f214bc28c853711f6194439f86f11202125434b88f104c60fdc2718e5510621c5a29bc2bb004a2bf2297c2bb05d603fc259863d0f4e396c3b786ca8a3311f4474427d901e09f41d888ff058a120424a82ab1c3a110470983db07c2245c276c56d09d909f61628a4b05e61d843ab88ff122e15b413e88f1028a384c1f083db09db237c4748a2b11a509f616288ff14960bcc3ac87471ae60bac13e84b312021fb4398809b0d9a08545da85b11a0239cc1f2898484fb0b1424b869f04fa16c41f0894911a512a632a872b0f1a169a232c6550e3d10f644b85571131100e52581551c3906b6045859b035a146a0b1c19d049d05860b08bb9198e058c64a4071811a01c2143c2871c310ece15f82a282c30ecc0b0816517850ece672815f180502361d9808d08b90ece1b1836f06e22f721aecbef16e60d745f1407180e22fb2026cf2f009a0f2a0f4c08714a1054633c81f902a21d5405481e8873f3de4726427b8b32116c04080ab068e3cfc3de85c70b9a09ea161c08b0d15096e0458648844f17441cf41b3840e17542c0419f814a3d4a0cec2271a5106460a08eba830f0aec2014159833e20ec0ce412b870e03d42538f010c9605641a3843c818f031c2c5859d0256077c31a85c4818f124439482c30d7618ec2ef819080670aec25484910cf20e1c01e80f5014e02ac12780170d160ecc36e858b0066082c0ef81870d621a1c063403d8952124433c838700aa192c07a80e3068e093c1db86dd007a077c1fb825b036504a617484ad0922015407185dd103600f470b8129085d103625680af081910f6127868a83c70a8c0f1825e881b178c02a43e7830204ec3a1819e844b0a3c0f7c297044a07ba1cfc6b3095a26647758ab5079614c42b1428d8d66172c14641af9b6e06ba183c91b09d909ae21e855a826b0af40c481c11b2e0b9433d8281026a14642ef85d9107a119413d418d831a2c5a105c5d719aa00f40ef85c484070c1c616414f8242305a017c18905ae082c15a86790d7e0e7c2cc83e704061034232802f029e3c4c76a85ab04d50426154810883270b1410d8193027505de10d817685131acc14444f98cf2188c6fe445d9a3a34f41b58bee868712047bd42898512174c79a8207068611742c884f90c1514a62ea85ba8a4b0aa44a045218d6610341448569176a14ac7a7451f8c2218342cc86c68a131cac42945059c0635a40f645038a02141434644ef87b615ea276cd731aee2b7423144eb840e02bc75144e1814a02a400b44d1892e218a267c14710ed0c8e359832288930aa44264389815e175475142fd815e17542244203856e080c16b8189081a0e242cc82fd1daa05e430943b5815e054217ec5991ae9019e19d82d10216026c1e583b500ce0bf2266cded12010b7e19d816883a3074462541699ae6129c0b4872d08de0b7a25dc80100fa21d2249c8dd07be232a1b4c38706d111d6075861e82b33ac40ac443f81fe1bb20a2c441028910d63598736885f19f432743e7857a189a1d8c00511e10bb616382ec874b123c268439181363bac3bb4175857a166434c401395c2004c295817486ff0b1416482c712210ce61548e76851b1acc14482bb051a3d3c22f86930b223d440ef8a9686131fdc38e872d1e2a3b0432685b10136208217cc2d505f10bf6253894a85f30cec2538d771ae6042c04d8ae10fca16c4350843e85df32747a8428d85763d3c34a41c7858a3e520dfc575122d035606a88c683570aac3fa40438722010a0acce6702e5036e52580db12e105261f8848f0291028600080a104ed04c655b83d0825f149c21a4005800a203a00dc67f1b81004e19d8ee10676129c57083b50fca06fa002c00505fa006c1d8828d0026099c1778267087629ec31f8975085d004e16b81f703120ad41d283090a5e0dfc136826702b236dc21d80131f123654151410d989a030c5e5401b82620a341d882fd000a0ad419c801b0b3604343098c091c5636d42e68267009e04bc0e3855902a70fdc7a0412f894e135c27d87f30e2a3a4200dc28d0762006c418833b07cd006e19c810d00560a342ad8005056a0bf4098826702a63e3c680852918522f542d68f7f003606ac17c812e8763) (ReplayFast.packedGroup 6 0x88c17384b10cf603fc01284b30de610fc095842f07ea0a4415f86ad06861b345da85dd0ae237443368ec91cd10d0e33d86a902e23a4433085868523088c16883a5091a10fc3e041719d3a3e240b8422382260a441d1822305a203fc47884ab07e210dc75085311e860d0c1e78945046e193439288c4879f0a441688223022223c47a1805905220b44111811111e203fc1f884ab086e3a8429883430c9a0e8c11b872510090e8e445829101fe0b4411188f107e212ac21b8ea10a620d0c37983a31206226479888e286870fc410984288523088c16880ff033623c2111c34304460a441e743f387b6238a111c223068621fc445847f0226009443b873310f5088e08983431202231429782228687221c08983cf06860fcc1f082d101fe234c2578387085e14841e3880714550fce48083f30902088c46243f38686240446282d105921c9c47f87610b2e1d5c51583c109810fb615c88b6879f044440743a38222204a1a1c113120223ec4628887092a0aa417b86f311290b8e6448d45084a34c2168c8e902262314379827d05c60b4444342e384ea1d6c6be87c511fd0b46379811105a20b8c3f6809b101e3e8c77c889507da23ec3e184c1074616c438b883111bd0b8e08988c50abe23c2168c8e90a960b4424b890085a31bcc13e82d1054e0bcc3ac8d7305c623c423e86fb12021c3438b42e388fa125422086fa85a30b1416488988577232439588aa85731eb4395428d91fa0f9440842579dde15aa0f7c90103de22da120c10107ea04aa0f7c0ef095105be42a886310722172012c16f045e00942ba41c79afa0ae20b7c22f004a2254019826304da221c462813b06861d62063c7ab0dd604ec42a40a982761d0c232407588360e2c28c81a501de22da012c0c704c609bc0e3809104c60a34163816f004a01d439387590eb635dc6be8293079e12042858a1511dd01d6146816f015100960b7826f004a071c08b84b30cf2123c15d863d0f4e3b0c03a86ca815321e40f7888280eb0b9420a84130f621404233847307e6095c1208a430d623a7412e85a90e5e01d43cf80a9152105be01282e3051a0b1c0b788ff0902142c47d416f94960c244448403110a126425f83f102720f7c0b7875b1afa2dbc314874f05a1100e41a87aa87db0f9447d43cf9172038445a43c18886234a012c025110d063e1e78862804b0094063c6f310bd0096063818f07da090c0e38717040e17541c480251cf9063e4748555031d031e06383c1031d0f0e47a8ead11ad0f0647482f9858e126423e83390e2e0e2c48082f90e4d063e13688c4818f063c14688e9055211f419c838b11f6031c4a088de851b071c08b88c4831f221c1e086f3051a0f0c43087fd022e21540c785db10c50f3e24b82c908910f0e14683c102aa0f0c0e38117118a0ac473b43c39022045c19c88c6851b1bcc42f83c309320f040aa84b3101e23fc08b86c7051a081c46282b1079e24021f6c263116d0f3e38386850ada2474307428d91fe0ac41c5871711f604e414688de87870f04407818f822e063a1e0c0bd038d0e7e6a888b68717151c4784187898212f41f281868687136445b430989022222168cf4311950ae62218547026623fc469857311bd07be24a80ef06320bb20e3c26d05fd071607782ec831f185c0e34133890223fa052c67b05ca0a0415c81f90116029413b84f2814b0ae40c481f9011601d40ea81c5026607bc00b40918baa13aa041c8b7120202444784075831e02941c5808300e907be05481ee852723cc50a88b8851b02bc160427b86b634d2086c10d19e909ce643842b1a5508261e0843683ab07e40c482b91ed5071e25986aa825719ec25683ce819f022c48f40a7902202ac47e403384da00ca033c67b019d00ce01988f0806f071c43040338aea231444a80330966029c033812b0762083401b86c708fe0b4424c80fd11fe240433a873506860c242b6860f0b621bfc1e9839511a61d441f68f408257221c0d588fe80cf116c15d806703aa0ec2033c2e302561c5c14682bb05a2126401280671aee1c8c3ac87f902761c344c3412b88fe04aa053c0a711bd07a60128906806f00242e88999006e183c32c8eae838f071c48641d58b32083413d81e9073e0712053c0a711e1040e1f08208814f029c0198895020614dc22d811f09a20b4424c827303aa042c04d82c10e2d09ce16884990805075652582d11f01040e44a80a70066129c081853705a207542538499078609cc25e8fa7058220c404d85b102161c8c3fc8f15138d09ce3d08d771ae6043c46441d5851a002435485d103aa026c149819b07863e9c7b340a784fa2254019885b014e047e25381038206047a069c48110c1029e42a845b09a2034c486813b0eb235dc1398819014e1c5a268c3b1014e146a069c53710aa37ec06984d1058a100a069c0090d5217444cc80370cb2161c069860e8893112470e43ab890223ca150c8830a1623ca13cc8f51072220a105c8e7088a2342055c3e5093d00ce47888950aea157401988c511f602ac168820b11be06fc47f420b8932082c01580cf0e2d082e16882c11062026c2d8810b0e4235dc3a4875904f102ae28688fe814f0cec160837d0156029c2b340338aea1574462803311f5061e23e88e680672254019818705c608e4168871706760e041be84fb11be0f641d585b50136)) (q (ReplayFast.packedGroup 6 0xdfc2468901112a23c401288870cee126407e82a9030204ec3ac875b1aee35cc04c87410986042c78a870f01ba18640ac80ed013e16e42db81231149016601e80071d7a06cc2ea852308ce0f2c7428792807b231447d80690182016400388870932051c3b087570eda237c0a387590eb635f407082a9093202d401e806711e100f605c827905ee00f448140b991321dc444840b5891a051c3ad8d7d01c21d646bb84c31ae6110c05a88ff01ca234a034c8fb018201a405c40d590661db205cc499004a02e443f887701aa1db205cc499028e1d843ab876d11bd01a60e580c100b2001c0128069017221dc444840d0812222a05cc1470eb21d6c6bb8d731afa130c070840d12061dc4387842711e501a64438679018201640038025028e1d643af8d771ae61cf42618069081a1fbc05a88f51e2a1c3c2d8864d00aa3bac1e5846d1d0a199c46784631b3607fc459886f0496048429d8166816b109c387890080d319e420687ef11522284213870e80b301a405c852f00b102a623f885880d3001c012848d016a036407e82c7015201a422a8893110a228c0c0819305521c9c45a875b0e820564090826910dd01a600380b501b202a424c8069097902a6163849901fa123402c80f1054e035417984c10eb20f7c6b980f30152038c18480e510f9038e15382f30eb21e2c1ef848d070e12b403380e300aa192c2ee80f7062628ac1c187b91b4903de198845108aa22346eb8793119e064c094842d115a193414340f39e462252078c059090212642468025099e21dc44a88a70ec20aa417b8757115213041c384ad01c6015432583df0bba1ee444d40d9801e217400780b5000e123406c844f01a62134427816f1f4613041ef885701cb0c4c1c384ad01c601543258b230f710366007818f0cf63e8c2a081a8816b001c06088fb016a221a06ac2a70ac502d6051845309820f7c05a840d015102d616387270eb20f7c6b9870f1e2a19342d880551e023bac1e58e85119e144c5958d9b115902a61e188d70a260c4c35788bb06fa0cfc0b140a3804a2292034c93f004a114c4b94059893212f43d586eb127e02d2023cd771ae600d63eb8ec6800f23140608035110e001c11c804711b20ce42a388e508a6126425f83d31d5a2332023c0470552001c11c82c7093203f4034813b03021d6473b8d771ae6111422084c30216010405483c30cee05dc34f869d00b202642dc80a2815304ec3ad8d7d0f8a089c47f408381520e741f34069858e0e5c59e88950e96130c24c82c70216011c15480070472179c05e820708a612f40a2844500d20f0c2e98083043612b428240699ae6010407e86770d3e1a7428b80690132016412380a3843e06e2034c183030a0662023c007004a227c44e849908a61e0c0a2889b1d5a2282003c025000e21dc15387b5110211f401288771aee35cc354893f1116110408784a71105001e28c8453093212f40038b3d058e12646bb8d7309861aa4476869d021e109c25388e4800f2cf424c8453097a11141c985e7017a12fc1f5878500c2051402382a9058e35dc261810b0082001c0c080590d520f0a02cc0fd0cee091c04c821d01ed001e02083930bce02f41f587850f8e03c41548007014601640348247024d016616380fd1ae63c5444a82a9040e0bcc3ad8d7d0f8a24041cd85d300b205fc5858b98808f0b1c012889f157235dc6b986a9008e22a4220810f094e228201ac0c1006a08e406a82a701b221fc4a0888481b308e406a893f08a60364473820b08823ab447740d98472126425f876d02ae3ab424940d5804a228c44e852510ed001e02083eb0f0a03c40308006806b030401a80d5110211042228883058221f206ac0c1006a036406a88e7028e1d6c6be80e111d6103401e838a81ab00d406a82a7058e11f4220844505e61d6c6be87c501e6039447e40f3881a00f447840e591aa0b0415040d9818200d4163849901b223b40a387591aee35cc261870f0d3e109c32685b11042239206cc2f901810356012889f0882111445082c1113500d600780350a3224fa060c00f10bd02e6007856910b902d616380250e4e21da02cc8b7112a0a2447f4047804a227c2aa8876806b009444f88770aaa2142011c20f01ad003e0898223042a174477c829102220b440128095057e0cd4011800f1292251402c400f85ce1e2477c800f02f22a74694819d0456299c3368e6d067a1fc419b400f85ce1e2405c80b51df212c433d80ff001e067401a8a9c801f299c0b88e6d001e3e42011c02505a204441118215066a0b9c3c48ef9017209f414885d115960ffc08280d511e216fc1f881310cb208cc54e80d90046011c73580c11db21834108815d012a0d0c6078c331862306c0e48c2a808f009404a84150ef607c2011c095185e31a46438cdd0046011c07980e50e2508ce01282d10222088c10a833505ce1e2477c82bf01721744148827d01aa23c44a485bf012a19ec07f800f1f120a8c52a84d51cda2bc40f8c0030686303c1198c34806b17443c4867b001e05c454d86610cb607c41e38d6f09be11bc19284170a0e00d210ac291022211d410a417986360f3c01a81790705085608882910de6085404a83a2879f0c6c20a87db0069035624a8237097e1e8c6be88df1f4603521d2c42718f90e8e61083439bde203a148c11305a203fc0cd82d1091a) (ReplayFast.packedGroup 6 0x26c04c89170f8a13b204cc8d50d5e3ab404c40a9812a02a4056ce3b001d02a61638499054e02a421e82f70da60bcc48180a50eb635c46be862f11da06fc2b988e28153003c0fc809f07b202bc06b808b11c2155c47140a587be235c2ab88d4813f0a9c4234095858e1264153800f012a38ec12d809f01471b4c1ec88de813f03544474095801e1264153809504b6250444782f711c5025600782a703f2062428e83b51282126415388e3115e071413a836511b61d6425f82df0925021e088885e806723ec0438499013e028c3b687a10f4635dc6be8533114e025401982630525025624c876d0f4635f429987a108fe0f640078e3b001e07e46b98d771f66026c48186a514d6118c2d880950525028e04f8087058e126400780a3114e227424082ab159e042c04d80a5112a1b4c48b850d07be15b444d8df31d5a14fa052c5570149028e04f80870146020c0198133001e098c47f80a907be1442054c2c701522b3c48b850d142a15b422088af1be622c2054c8e111aa22e404586af01de02640d240a3801e07e446f808b015e035a04fc0870146027a052ce3b1151028e24c84e8813f003c12d88de810f044442e8851010e020c44a8033092a0b1404f80d310c20aac09c8d710da6387442c862907be24645028856813f021c0418495001e096c2748858810f003c04388610556027c42c8139092e38ec431409f814a155c4314087801e06240fc851d010e054442c80a910c6214c1ec8725059e19542d880af10b607b404ac26f035d021e33d81f905ca021c140813509c215b42cf82250002361a012c6430049024e2468240810f021c0ea4033883600ca017c477005d001e0cb8006810708bc019407581be08b2032c1f50159009614b825c801f221c003c0c1013e01d40038499101e13bc46f4007804a001c6f6800f00ca009403a82b1090215cc3f38d731aee28ac2b680c11202024c01a808280eb23fc0328025000e003c24786bf1e56161415b86950c7218cc26f85490195018e471835311310096060849900c6027c05180750146027c03180c10932009438180951005028e032800f00c61a040128a2b1b9e281203ac80d09de2372031c06300ea23fa031c8ff11f6009400783ff01820194051890101b23d0c1f28499114a14bc46f88f1097e018c02387a08147027c007806501820c4c3578a2b00ee15b42c5890111f60b542478499101e0f9449287d1013616c47758dbf1c2e103a04ac6831011019646980950902028c04f80c1000e203c1f0806509990256003827111fe028c04f8025114a001c15b86bf08ee0094771809510de0d0c0a740ab8ade000a051c00704e2234c003800f004a028c2ad87af11f621bc29d80ab02423a22055c53b1b4d020e08f88f080eb001c296800f910e23a4055808300ea001c051800f0f8a1f9c06082df0999003e00788fe8157003c47888ff0082028a041c00f0182126406c88ff0d3623ea007c007010611f404f800f01b202ac24c84770716237c12683db112a12fc102827106461e841338307120102ae0038477012a1afc23e8621016a223c25d80aa816b1afc1028d0a801f027c04180b5001e001c23b8967012a1afc48a80ab87b630da041c8fb01b2030423e80ab000e225476880d908fa03041f28499097e1e84003807512020b7c1338082816b027c00787fc80eb1c5c46980d900ea0f84060849901461a4447f407591a6001c04f80750d7e11dc05a80950686080c46f40b588ee1afc281832680eb027c00380d9018e001c007802510be229403a890111f60f8423e849909721e8415687a50efa040c003889505ae0f840b48331016a21bc13281fd073d01d61f0847d093212e43d2877d0f4235cc6bb89011d8e23c439682d507c201d421588fb04ca02d443740d9813e203a063c6b7048a253205ccdb30a12216a05ac0570a760dda04fc117000d0266475844111e5020e47481ef11e1018e23f8499097a1e9437387a30e820ab41ed807d0af2068c3888083034217cc384827f06da018c0d2408387b213f43b6406589321a6c24f806480d336dc6474059892e0bc2020c37b0289001e4628007018100f643887c510d900de45c87c51161001e24c800701360b1c0858d770eb200947be84ce800f003c259811d118a00dc020806900b200f4003802511be089c2e884ad01b63bac55a83cd071e0264443847f004a06ac42388a70106048425a802310e1026643a829b112d00de020806900b200f40078859109e089c01b404180d2016400380b50182237c0078f430e020dfc0128895110e11fc07e82a9030204ec4238e770eb2020c6bb8d730986042c020809f120219dc3878f150132145c21385b701ba186409188a0816b01a402c8007016a237c23f8895018e0a9c05c813b108e39dc3ac83c107a624043b888ce8173031c153847f017221f2063c47f004a226c43b83d30ab102e61e98846816b01a40078059016a02a442b884d109e218c1e980c7034d02d6007885880d3016401e8007040e01a417285d31ea63bac55a84b501ad01a601e820700b2001c259806901ae17547a18dbf1dd62ad425a800d002a067c2dd828f0712154473e87df0d8e19ac34382ee80d300f41038059000e12cc0d985d507963bac55a85350f26274c1c78213096a1b1c01182fc80b300f4354803d000e0164060811f001e)))) (q (q (q (ReplayFast.packedGroup 6 0x162020c267001e0af401b848f000e010402cc23d01160ba431985c900b50106407800f004600dc24788c505920af4003852f0096025c03388fa804700dc01288130092008c3d087ab008235dc6b986eb117609d450a8dc90575008e0248495001e009425e829f00c6168c01140419f46009413388c8806f01940aa8041092e12f43d18d7d0f4235cc02c80370e56012202cc04100ca055402c808104ce22fa040c1b704ce231a020c065004a23b44818041009101960328087010201241f68497013202443d04099828a22fc4058477030d0246003800f0312106c0128d7305760b5c0fb829901310206003806501220adc0078189047a168c0fb82691da90166153805880cb08e40408497097a1eac37580f9009208e40408497097a1e846b9872b012622ac003800f031208e424b84bd0f420b5c0fb82991ae601940128099822602e2049c26701230bfc00340818472012424a84bd0f561bac0408275012502060128dc90472012424a84bd0f4235dc0128a1504ce22ea03cc3871d7d019e2d8805b8b3205d40c481fb1e763b52003c0071129012e24b82c909e901260048082800f024403380bd00b60b4c24b804904fa001c00783b100f2120432888c50096253c16c81bd09361d641ed862b0c5a194c6b9869f0b6e377c36887be80f3003c024827d010201e402587591ae602640e988fe8133151402d40798102003c024805b00f2074c4634079801e022c03c86511385022e01284b31215020602d804904fa231402587610eae1d3446f405b8092044c004800f0762125404c804904fa022c240802501260b1402d894f037a0f842b680230012003c1d880410101022e04c8025001e022c48182eb0092009425982fb03a61b2a04cc04904fa00940048063001e0ec424a808b00b60fcc4a7405b8012016a048c1130091022e02481130125018e012847f11c50126004885f112a203c00783b10092024424c80fd011607741a9809d0e3a35dc3d0829f00c619dc62180990902188420e8751070a027c2cd8a590781027e1a988de8133003c47080958b3628ac4ed406383ba35dc3d0829f001e0094031859b0045012644a800f0122126404583b10b320eec0e7880f03ba35dc3d0829f0092076415388a48093012451589ae812700944644091912a203c04881550c42003c2a383b08123022c259809108ee0472048c80f01222252031c02500c5024611c806506a6055c310408b90be225440781dd0e461fe42a28087804a2402040c02511d9016e01288128093016c4174025804a1bcc04540258012009413e8086804b002400780870122012422c8091001e0094462806511e214bc024848f120a0202048c025118a024400780490922241447d83b1101e125428c83e50249024601288c5010e01240488ef911f5024603288f10a32179c040cfa30101022e0048087804a37ea032c005001d012647f8009001e0014478849509020194024880f11be0f6c0924049810e23fc0128009001e00144788041096623a40c4809312ea1b340fd859b07360124059408780ca23fc004800f000a23c44078895058a1b8c24a82af09020b146f8875b038e3872032c0251189016e4db835312250096004805b0de6016c007800503ee0ad43e485e300ca18fc050802509e5020624a8475097d01960c481f7056a0b6c33d84ad04921f242f180b70c7e16cc0328543106e31142d0871a80b7044c004808100b637b4208847b101e03ac44a849f10bd020e1d8800e8103016c35b82fb001d016e089889500b6019c6f6885f036223ea033c009101d016e44b8009001e00144788ded00b6019c1f28861014e0774272823702aa35dc03b86af0f420a7c46a40678012204202dcded11f901360fd8da2806716742c581de804728ac46b4009822e23140118111001e00cc10684350ba2217c163804d0012183c22b88fe809b00cc0888023001e013442f82c70ba2083403385510c1a15b448b805a80cf003c0118033086a38ec088804d10be2254163849901fa02040d6805b0cea0aac45288df00ce012c2868d71122e1d841768645072a1d4c7a1841f11e1016e0198023001e10d447f404d8066008c00784351c7608340458087009a09bc02d404d912a0b1c11b85d1009a016c00480830c820f0429e405b91fe229402d80668103055406782368047045c462800f0066025408b84b3004602440408900812308342ea80af0dca0b7404885510a3d025623d80950a5d020604380230066003c08b820d0966225404088ff0d8e1cd47bd856d0c1e16c40a18f14810307a445282a7009639dc3ac82df008e23c2011c901001e00cc045852f013206242ea81b3015e3ce41e5828f05ba01443c9809100463cb40404099810e003c019808b041a234c46f889507a63ecc3528847013616c415383cb03a222941378f2e812b166c161408b8b3637cc28d4033822e00cc46240678902027a019c8fb00660a9c00784b3010e1264163809508f6120404c8155046e022c051889705ee0bcc481875900ce35dc36e82930d9a0b82051c0ad001e00cc0438095013208dc04581f904ee055424084b30d921abc0cd88d5014a20a41d540998066021c04a852f04b6003a04ac499054e025405480990146225c341888e813302541638499054e003c1c9808b013e0f7c1798e770eb21d6c6bb8d7d0216) (ReplayFast.packedGroup 6 0xb41948024827720540a38f610275051e00784a7005a046c01b87d909920ca40a141459ace358c0718d588287021c012413b801e129c21c830d102a131c0158433071e19c400b41078c0e01a2016c00f04c63b9433284870f660fc425386571c9e00b427c8269020e03c2092ccbd0249037607e80f301ba2f5a099c6bd001d00a60148002820b156c00e8da081e303c40828b5901d6286a082c0fd01c6288a078c133143d02a6054801d0dad03be081810511b9019636283b90eca0b746c940498092346c5ec80f91a2d0126024811101e234aa024cbe301de2fb200ec17b009213ec2a7801d19e9012609d854d0a9e012446e810500c9012627b84fb0a9a04ec02f8048827b037407f8bfa8277003c2a780d30206046440484fb09ee017a09cc0e5022e38046ad413582f60642099cb5501ca2daa091cbfb01ee34da090cc771762057c63d411781fe03f46924087810e38040894087890e021a089c1131a4e351c07f8bfe8227044c69080fd17c1044e06e811117ed04264ac896b12da24ac084894281a3320463e80e318fd02a62fd855a80d300746778cf501fe2f2a004ccb7001101862508d7707223b0202dc2e304e6109c2118c8480b30d14068404b884e2f4a01fc2690ab500ee3f181230fb1007600e80fd01ba2f1a00ecbc9022233b2002cbb3193e001407e8002800b31cc62d8bb3003a00fc64d803b193e001429383791932000c202804b022e1e5c1cc86f9194600240ae84f1195500165d98c5b003a00fc64d8c730076327c65080051932000c02c8e2100b6002437a8e8d0f2a1eec0258113080e17bc0548ca70242328a02ccbb318b6007401f8c9b18e600ec64f80590f221e5c03086f91eca01a4004405b82ba016a034c24302ba01a201fc03f1765045e0258dab022d0456250823080b73b2c647403f993e03e464f813306620204007811502ba04d4198803f194e3aa447884a1015a344c14a403f807e016a08ac03f18b6007400486ef1c5e327c63984250229016e64f805b080e316a02dcc9f00b61e447178114826b0cc464f8ca9084610ec4784133884a31ca090c561024104c60ca8088825320640828914824f27a44f9857d130d0496114808c824713ec36b41218a563a7a08fc6290cae0292087c10f1019047615e858d13f9043e087881e80b70d3402d4059869a016208bc34d0615012e1a6804a822b0d341994113869a132a088c36b11a5043e29d88d282170db4469405780ae234a082c3d711a5040e1f188d281ff0d9c46940fd86e2234a07cc35f11a503de1ad88d281e70d5c46940f186aa234a077c35111a503b61a788d281d70dd446940e586e6234a071c36f11a5006637e801881c308ac79240478bea011a06fc2dd03c503761b188d281b700dc10b4043894e35bc1a38283008602ea06cc60d014e2032032c0650091029e67d80d9014d009e0b6802681b333ec2f685ef1a210096012838311a50356469855b0049034e1ea88d281a3164c2c380410eb902061c0808111a502de1c384a30bc61f2427f83cd016e1b82067c3f10bf9032e2278d7a818f15e475240c188be1dca05ec4a108d502e6374848480eb01d41d940b5816620fa057ca2b06262c8c2b6800106d102b635e825481172294474862f11fd021e048811c810731942f78c6681030204043808301162f92051c0a312d10296052896a81533bdc65040a79a1a17ac68740a592c618bc49a40a3914604844c2402389120e1c01140a184021f7a04fc9810242267204cc5271e79025e70084b6812b0c9c42580d08127121c78c4091822a003a046c59d0ed5022e043835917f101ee001807b1f0a2efa043c08101060dbc1ab8be681070dcc1b8827a81030d745b9837506be34b2038c2851611019e6fc83291b0619ca032c11910190066425801880c712243a287d280bf1224748405380fe04f414e828b000215b40e0816a800b0014029405b800a111a02cc0050895012e002844c8093001447b404789ee1da2020c67d0cfe137a01bc005023223e2017c5f512910096038808d004a11741b38d22804b0dcc1104023894611e2007c00511f100261a6805e800f12740ec4005800e1bcc002800904da37ea002c8a5001200dc0178023009204cc24a800f000a00941c583c111fe203c48080410ef212fc46f83e51456166c47d40418f42011c02040378046231401784b3004a1b1c003800f0092203c47f81331202012c47d81fb0f6e320a017c009005e00dc0438049116e2b64020c11310bd00be01b800f0226021c00381f7005e062440788fb10be0f940a6818b166e14ba01bc03700c6021a01bc0090106003c15e8023010e001c4628547101e123c02c852f11be012c1ed88fb00ce1a92011c009006e008c0498049092a001c007818900ca016c16b81f70082120425e87a11ae60a64395811310a50106007800703ee0b5c02481130081016e0328049092a0094040848100b612f2040c8c7057222e2032c049092a009445d8903090212f43d087ab1aee1bac50a83608083001c0c4881110c20a643d0874d09820a7c47080950519008e01b8023008201940078005000e07dc1dd818900920b5c1758113101e02043d084c1053e03ac1f288d10b4628aa040c007004a35cc14c80b880cb008c020806380920fb4462405b8f421eac6b986eb01f20aea02cc2bd091e)) (q (ReplayFast.packedGroup 6 0x1765bf8b2d09f624e2026c049009a045c68f404d8092011c035804d00ba024c7008d4901fa04e2026c049008e013402ec06700b101361c683bd077e11840248047068a013402cc0bf1a91013609880ef1bc213ec70a8e01011200c40a4814d0c3608d46ce86070386221c7da80fd015501260238bdf180213ec0248327065604ac00587cb02763a5407786070149012627d8a2900d60e1c0a18031065a045401dc7670075011e0238bfb01c62fc2023c0e501d634fa022c143004600c419684d709a61b6c1fe4043808635340758bf48087038c07e8c04805b149c0a2838709e23c140b3402982020fd41d6401f9a4a04f469f400d801a035404080a90066212c300801d063a1a1c039400d80021e4c00686870086035406c802b01e200946f0884b03ae102c2fe84010c0a035c605817d191e1ffa006c037003e18142fb8133008603640128de110961fac0eb8413029a00340058eeb0f260d2c04c8029012202ea014c7a9050a013200fc04301aa03640128de110961fac0eb8413029a1fc400586e10f260d2c65f8037063a05041e6802d11e2043c3478197013601ec0488195127a000c01480451a86321c66e801f17d9011621089431f3a2422014c0291a89010e2938601003900ce02480dd009200cc5ed80ed17c900ce02480f701fe3462017c4df0b92095a00dc3c51815003e007814d07e20f440aa801b024a02b409d8ea10a623c241318e6a80370fc47a083f102d20534095802f07a203c400d80451dc900be09d801d020a04ba009cd731e2a16c4030400f87e205a2000c001001e00bc788800f8002006400780f101020094056813b002604ac77283f1029a017418785310c6e039c6fe4013804a03c4040813b1096379c1d38058801f000409d86010c0617d40aa8147012e044a000c001008e046401b8001005604ec00980cb01de024401280f1074e0ebc130811507ee00cc046858f001e1b12019c34501010006788816d0276004c06580ef023215b427b826b02f60104134826f00020cec1e8843b041200cc35380b103be159403a40138276010c06980ef0d0e1a3c0a6809502da004c0a9858c802700dc0488043019e004c09d80d301de1a3c343814d012a04d478840138276034c077868f0d0e053404a8501002616a42b0894880271404197800b0276034c077868f029e37640c48e25002505b61a08eb2819f010c09d80d301de1a3c343814d162602560698095004a011e00e81050599010e09d831d008600740788025109604ac06740439e22011c4a4400f8086003a01fc03f001d017e02f800e82d73974007403b8076003a0b4ce4f001d045608a800e80c3018400740fb81f6003a05bc0b7001d059e713800e8183030400740ad815a003a049c093001d02f605e800e8047008c00741639246003a0b0c4ff001d05663ea800e82af11a40074155836a003a0a8c539001d03a6074800e829f0c44007414d8cae003a0a5c7e3001d051e337800e828b1f6400741438fa6003a09fce5f001d04ee250800e8263128c007412b890e003a092c6b9001d047635a800e82371b0c00741198236003a087c6c1001d03be264800e81b3131c00740d5898a003a069c48b001d032e244800e8187057403440bf81fa356a053c00f070e128c244831f0bc102965e78cf901fa3412014cc8918d600a46ab402d81de00b440440878e16003a03ccddb001d00762ad801d0aa501a601287b1191d019e3e5800b1c29019662880c319f9018e2e18ec080871f4c09583871bb6249c3c78719016e3984098890e807f00fc08c880e807f129401f88df110e15dc02181e50bc62252021c2ab00aa010c04d8b0f11e1010e16382ab1e02221c04d80cb0a1500fe3b18886807b099c362402d81a603bc4064019805a003c08d8037094e00643ec84c9017a122c1318087028639ac37b826904b205142d680a4803300f4016800f023600dc25384c70056006418684390cc600fc078802500f2100423c86f7006221044258327077a098c13487810086018c03280db18160362031c6bd0115010e0b087ff0086018c05f80eb1a95018e07e80c318ad010e5fe8c0301c62fca01fc00f003200ac263803d001600b401b80a9007e181c0298079012e01a200cc037012211bc1fb8019015200fc3038601173e274c021834509be13ec034401987ee11bc00784c7007a002c006802d023600dc0488081004a098c1a284310dee00c41348f6f00ce0fa44e980bb00321b1408e80630d1e086405380a30009006601284c70d7a03540fd8efb0031035616e80250dee11cc237802b057e078412f829703d618141db808b02c20422033c025006202041e280d50bfe019a06ac081078a0fdc0128f6f006210c400580d5050e1f74605810f00d903561e2803108620d141fb80630d8a1f2406d80679816203a031c6f7023a02540928698807b003c09d80c1007a0d1c5cf80a9010100f6131800f02760304016811b006e00f435e803f04d203540338df906520af4031821900da043c08fc10d00df03ac0718bc880db2f3467b80fd1a0500f609d800f018200b401e803f07de041a01ec02d0276117c238846f07f2005c00780c108e6051c493808500da01bc09f87e3007a00dc007811b057e09a40a5811f191e17fc10c403d82360afc2d782690296058443382750eb635f401e8864828f) (ReplayFast.packedGroup 5 0x8c189833b1de600dc478880f004a10640628bcb00962eba012ccf5074a33fa00fc05500d9003e0a2802b02ba006400d80cb000e04dc07880230dc2003c34586dd00020d2c65f88f109b6052c4878321124206ec00f803b0085007e02a8d02801f04c400d815d0032001c09b802b000600c400f8c8f001e1bdc0428029002d007e00d8031003200ac0ae8007026e03c401186e1006e0464001881d04322e4c03d808501c6005c00f881711e1006e012815d005a00660ae80330102001c1e48160800704c4065815d00ae014402c8015000603ba00ac10100fe093c029400382ba015c29a804d000a00dc001400580820c540154003809a057402c80571e5e36dc29a83870046006418a83170006006c1fd85288007057402b8f2f00a2398c3e48db704a20b7400181890a2a00f2001c15d00ae006419d8f2f004e14d40168051009a000c18b83130046032c0988e630f9236dc1288059070e098c01e8005002a0ff42dd80b31c52037c34780a3000a020c4078047021a101c04f401581960054070808f011a1a2a00cc15d00ae3cbc6db8019005d01360ae8057005a0092013c057004e013202cc0571e5e04c411d405782b21cec0b0403386fa00ca02ac06f1796039467a400980122e32026c05f039a01e201dc42701a100be3c9815903ce0582001c13100f6000c11d803a803f2e4c0908427180a339c0af8cc8803b149c00e401b8b0e00ba003c007003e00360a788fe800f046446282ab001a006c00f81570022001c44a401f803e012608c88c4803f03ec497890100360b1c00882f30eb223fc05c80e911bd006e048885e801b00344784011806e203a007c93b0f61003609d8049009a0034065802b001e004400d8031075202141f780f501020d1c00b401b801a00040a14011809a0124006800f0196000400c868b0dee04ec0a380371c8200c400883ef1d7a015417a85ff02b6323c036811f0ffd003601b880f009a01246f08019006e0164099811b024a00340078e010dfa0ca4193801f07720244040801b0bfe208404d819503b602840fd81090686049c02b807b00c604a200dc01b0c1901660a8804d0092378401b8e0110821bf4425816b00b201741a1806102c62eec0454061975230e40758c3a80bb212c37e8de100e2058a02cc0490032013419383b901790136024811301b201240438107004901267a089491e2217ec060404780ca2f4201dcbc902ca33da00fc01f007603dc07c8d3e803f007c01d8d2f01fa048a01dc01f17d22fc40798122803f00ec182813d003e04445f8403b80d6011c024805d009a032c1c3814300be00c402c83ef1e3200ea026c047009a))) (q (q (ReplayFast.packedGroup 4 0x23c42d88b0f0136052a004c8df0092217c00488b7001a240456c88f100262cf2006c04910be0b1c00586310019002613180088023007c44a400991be012442f82c7001618c447f804910be002c00b80090cf20af409f88a512020a9c00f8f63112a1d6416e8189002635dc6b9829903e623c439680350c9a016c5aa82528013217c46f8049058e221c005801700921c9c2bc80190eb61d7c3a0877f0e0a1b9c0d083a1002a003c00885f30042139c08581650072143c0044007800e0072008c0c70021009e0818010804b04c4057402383ca004200fcb870021006e04e8010803301f4008401787ba004200ac0cd0021003e06480108017001c47d400582621f3a001c15d0032006c782800f0016013c19f814b002a001401b8003003d001628081728007006c0a28019001e0d24002804f02960cfc1a3815d1e0a000c065868b103a0b2c02280a71cc9005609884d7065a03c4217400f82ba04c400c801b028a0e1c065800f067a0c5418b8007002a00dc18180db0432005c26e8f611c6a38a415980b4802f137c2c78282802b006c0ae80191e0a003c18a833d028a001400a8023002e0fec26f80030602001c18b8c8f018608fc11e858f031a1b1200bc01900360574782800f00060c5c00b8025010a01a2012c01500360064007833d000a) (ReplayFast.packedGroup 2 0x1f1413788a4800b002402481450006217c00582a5054e24bc18c88a510de04742d1812d1202372c00840018012000c0248001054e2294137886e8003002c0138009070e217c02480cb1ec61d643af80e90e0a00043458077001e026c00d8159000e03c40028895016e2402000cf630ebe1b9c2b680010be2)) (q (ReplayFast.packedGroup 1 0xc4378901029e23fc01f80070ada008c241889511d207d401240078012217c02480051ec61d640748901029e23fc001886f0eb635f40008a2b11d2) (ReplayFast.packedGroup 0 0x24442f8049001600147b1875b1afa00243ac80e90002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26467 : (runProg 6 (evenMask 217) (s26467,get4 s26467 0) p26467).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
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
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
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
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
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
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h60 h64 h76 h78 h80 h92 h103 h104 h108 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u16 := (R u80 Z777 80)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4177 u14 14) u60 60) u78 78) u124 124)
  have u81 := (R (R (R (R Z4178 u14 14) u60 60) u78 78) u124 124)
  have u33 := (R (R (R (R Z4179 u14 14) u60 60) u78 78) u124 124)
  have u97 := (R (R (R (R Z4180 u14 14) u60 60) u78 78) u124 124)
  have good : Claims4 f s26467 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4754 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1234,(R (R Z5962 u68 68) u74 74),Z1234,Z1234⟩,⟨Z2145,(R Z6869 u68 68),Z2145,Z2145⟩,Z2877⟩,⟨⟨Z276,(R (R Z5095 u14 14) u78 78),Z276,Z276⟩,⟨(R u29 Z1477 29),(R (R Z6188 u24 24) u74 74),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2332 45),(R (R Z7337 u24 24) u75 75),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3158⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R (R Z5191 u14 14) u60 60) u78 78) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u92 (R u80 Z1651 80) 92),(R Z6470 u24 24),(R u92 (R u80 Z1651 80) 92),(R u92 (R u80 Z1651 80) 92)⟩,⟨(R u113 Z2554 113),(R (R (R Z7666 u24 24) u64 64) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3385⟩,⟨⟨(R u29 Z1044 29),(R (R Z5491 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),Z6660,(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,Z2757,Z3675⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4804,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1281 93),(R (R Z6004 u68 68) u108 108),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2195,(R (R Z6974 u24 24) u104 104),Z2195,Z2195⟩,(R u113 Z2933 113)⟩,⟨⟨Z321,(R (R Z5121 u14 14) u78 78),Z321,Z321⟩,⟨(R u93 Z1498 93),(R Z6270 u75 75),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2409 109),(R Z7506 u24 24),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3237⟩,⟨⟨Z894,Z5315,Z894,Z894⟩,⟨Z1756,(R Z6540 u104 104),Z1756,Z1756⟩,⟨(R u49 Z2591 49),(R (R Z7747 u64 64) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3464⟩,⟨⟨(R Z1118 u24 24),Z5656,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1947,(R Z6700 u64 64),Z1947,Z1947⟩,Z2779,Z3758⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4875,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1358 u74 74),Z6052,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2243,(R (R Z7056 u24 24) u75 75),Z2243,Z2243⟩,(R Z2993 u124 124)⟩,⟨⟨Z357,(R (R Z5142 u14 14) u78 78),Z357,Z357⟩,⟨Z1553,Z6386,Z1553,Z1553⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7545 u64 64) u104 104),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3306⟩,⟨⟨Z936,Z5367,Z936,Z936⟩,⟨Z1799,(R Z6574 u108 108),Z1799,Z1799⟩,⟨Z2651,(R (R Z7799 u104 104) u108 108),Z2651,Z2651⟩,Z3528⟩,⟨⟨Z1143,Z5741,Z1143,Z1143⟩,⟨(R u103 Z2019 103),(R (R Z6811 u68 68) u108 108),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R Z2811 u39 39),Z3811⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5071 u14 14) u78 78),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u92 Z1440 92),(R Z6102 u74 74),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u109 Z2315 109),(R (R (R Z7230 u24 24) u74 74) u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3043⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R (R Z5163 u14 14) u78 78),(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u93 Z1592 93),Z6430,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2522,(R (R Z7611 u64 64) u104 104),Z2522,Z2522⟩,Z3328⟩,⟨⟨Z993,Z5399,Z993,Z993⟩,⟨Z1828,(R Z6616 u104 104),Z1828,Z1828⟩,⟨(R u113 Z2708 113),(R Z7825 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3618⟩,⟨⟨Z1186,Z5798,Z1186,Z1186⟩,⟨Z2048,(R (R Z6847 u64 64) u68 68),Z2048,Z2048⟩,(R u103 Z2832 103),Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4759 u14 14) u78 78),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1240,(R Z5974 u68 68),Z1240,Z1240⟩,⟨Z2156,(R Z6876 u68 68),Z2156,Z2156⟩,(R Z2887 u104 104)⟩,⟨⟨Z286,(R (R Z5100 u14 14) u78 78),Z286,Z286⟩,⟨(R u93 Z1486 93),(R Z6210 u74 74),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2357 109),(R (R Z7375 u75 75) u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3196⟩,⟨⟨(R Z747 u16 16),(R (R Z5205 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1733 u33 33),(R Z6478 u24 24),(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 Z2558 113),(R (R Z7670 u24 24) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3399⟩,⟨⟨(R u93 Z1070 93),Z5521,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1905 109),Z6668,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2764,Z3691⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4849,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1293 93),(R Z6012 u68 68),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2205,(R (R Z6981 u24 24) u64 64),Z2205,Z2205⟩,Z2946⟩,⟨⟨Z332,(R (R Z5126 u14 14) u78 78),Z332,Z332⟩,⟨(R u29 Z1502 29),(R (R Z6292 u64 64) u75 75),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2420 109),(R Z7510 u24 24),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3258⟩,⟨⟨(R Z906 u17 17),Z5321,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R Z1760 u97 97),Z6548,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2605 113),Z7761,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3491⟩,⟨⟨Z1124,Z5687,Z1124,Z1124⟩,⟨Z1957,(R Z6728 u68 68),Z1957,Z1957⟩,Z2783,Z3763⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4898 u60 60) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1378,Z6064,Z1378,Z1378⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z7108 u24 24),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,Z2997⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z5147 u14 14) u78 78),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1557 29),(R Z6400 u64 64),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2482 u104 104) u108 108),Z7555,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3314⟩,⟨⟨(R Z960 u17 17),Z5375,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u103 Z1810 103),Z6582,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2660,(R Z7803 u104 104),Z2660,Z2660⟩,Z3540⟩,⟨⟨Z1147,Z5754,Z1147,Z1147⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R (R Z6821 u24 24) u68 68) u104 104),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,Z2817,Z3820⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5078 u14 14) u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u92 (R u76 Z1447 76) 92),(R Z6124 u24 24),(R u92 (R u76 Z1447 76) 92),(R u92 (R u76 Z1447 76) 92)⟩,⟨(R u109 Z2319 109),(R (R (R Z7265 u74 74) u104 104) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3047 u124 124)⟩,⟨⟨Z524,(R (R (R (R Z5175 u14 14) u60 60) u78 78) u124 124),Z524,Z524⟩,⟨Z1604,Z6438,Z1604,Z1604⟩,⟨(R u49 Z2526 49),(R Z7622 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3337⟩,⟨⟨(R (R Z1015 u24 24) u28 28),(R (R Z5412 u60 60) u124 124),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1832,(R (R Z6628 u64 64) u104 104),Z1832,Z1832⟩,⟨(R u113 Z2720 113),Z7844,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3633⟩,⟨⟨Z1195,(R (R Z5815 u60 60) u124 124),Z1195,Z1195⟩,⟨(R Z2052 u39 39),(R Z6851 u68 68),(R Z2052 u39 39),(R Z2052 u39 39)⟩,Z2841,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4766 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1248,(R (R Z5982 u24 24) u68 68),Z1248,Z1248⟩,⟨(R (R Z2184 u74 74) u108 108),(R (R Z6920 u24 24) u75 75),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,(R Z2891 u104 104)⟩,⟨⟨(R Z295 u78 78),(R (R Z5109 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 Z1490 93),(R Z6222 u74 74),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2363 109),(R Z7493 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3205⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z5234,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R Z1737 u33 33),(R Z6484 u24 24),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 Z2577 49),(R Z7678 u24 24),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3422⟩,⟨⟨(R u93 Z1083 93),Z5536,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1917 109),Z6680,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2771,Z3725⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4859,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1315,(R Z6022 u68 68),Z1315,Z1315⟩,⟨Z2229,(R Z7010 u104 104),Z2229,Z2229⟩,(R Z2970 u60 60)⟩,⟨⟨(R u103 Z341 103),(R (R Z5131 u14 14) u78 78),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 Z1509 29),(R Z6356 u24 24),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2424 109),(R Z7531 u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3263⟩,⟨⟨Z922,Z5330,Z922,Z922⟩,⟨Z1765,Z6556,Z1765,Z1765⟩,⟨(R u113 Z2615 113),(R Z7774 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3498⟩,⟨⟨Z1132,Z5715,Z1132,Z1132⟩,⟨(R Z1971 u104 104),(R (R Z6773 u68 68) u75 75),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2787,Z3773⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5060 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u92 Z1388 92),Z6078,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2298 45),(R Z7115 u24 24),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3015⟩,⟨⟨Z382,(R (R Z5153 u14 14) u78 78),Z382,Z382⟩,⟨(R u29 Z1567 29),Z6412,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7570 u24 24) u104 104),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3318⟩,⟨⟨Z979,Z5380,Z979,Z979⟩,⟨Z1820,Z6596,Z1820,Z1820⟩,⟨Z2673,(R Z7810 u104 104),Z2673,Z2673⟩,Z3591⟩,⟨⟨Z1167,Z5760,Z1167,Z1167⟩,⟨(R u103 Z2029 103),(R (R Z6826 u24 24) u68 68),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u103 Z2821 103),Z3826⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5086 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u92 (R u76 Z1456 76) 92),Z6146,(R u92 (R u76 Z1456 76) 92),(R u92 (R u76 Z1456 76) 92)⟩,⟨(R u109 Z2323 109),(R Z7285 u74 74),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3051⟩,⟨⟨(R Z533 u12 12),(R (R (R (R Z5180 u14 14) u60 60) u78 78) u124 124),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z6454 u24 24),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2530 49),(R (R Z7652 u24 24) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3352⟩,⟨⟨Z1022,Z5432,Z1022,Z1022⟩,⟨Z1836,(R Z6636 u108 108),Z1836,Z1836⟩,Z2742,Z3641⟩,⟨⟨Z1199,(R (R Z5861 u60 60) u124 124),Z1199,Z1199⟩,⟨(R u109 Z2110 109),(R (R Z6858 u68 68) u104 104),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R Z2864 u24 24) u64 64),Z3879⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4781 u60 60) u124 124),Z35,Z35⟩,⟨Z1253,(R Z5996 u68 68),Z1253,Z1253⟩,⟨(R (R Z2188 u74 74) u108 108),(R Z6959 u24 24),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,(R u49 Z2908 49)⟩,⟨⟨(R Z299 u78 78),(R (R Z5114 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u93 Z1494 93),(R Z6244 u75 75),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2386 45),(R Z7502 u24 24),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3209⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z5295 u60 60) u124 124),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1752,(R (R Z6492 u24 24) u64 64),Z1752,Z1752⟩,⟨(R u49 Z2587 49),(R Z7734 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3430⟩,⟨⟨Z1114,Z5606,Z1114,Z1114⟩,⟨Z1936,Z6684,Z1936,Z1936⟩,Z2775,Z3733⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4866,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1342,Z6032,Z1342,Z1342⟩,⟨(R (R Z2238 u75 75) u108 108),(R Z7019 u108 108),(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,Z2989⟩,⟨⟨(R u103 Z346 103),(R (R Z5136 u14 14) u78 78),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1531 93),Z6378,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2456 u64 64),(R Z7541 u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3298⟩,⟨⟨(R Z931 u81 81),Z5356,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R Z1791 u33 33) u39 39),Z6564,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨Z2628,(R (R Z7781 u64 64) u108 108),Z2628,Z2628⟩,Z3505⟩,⟨⟨Z1137,Z5723,Z1137,Z1137⟩,⟨Z1975,(R Z6803 u68 68),Z1975,Z1975⟩,Z2805,Z3795⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5064 u14 14) u78 78),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u92 Z1395 92),Z6086,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u45 Z2303 45),Z7165,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3037⟩,⟨⟨Z406,(R (R Z5158 u14 14) u78 78),Z406,Z406⟩,⟨(R u93 Z1582 93),(R Z6422 u108 108),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2511 113),(R Z7575 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3323⟩,⟨⟨(R Z986 u81 81),(R (R Z5387 u60 60) u124 124),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1824,(R Z6606 u104 104),Z1824,Z1824⟩,⟨(R Z2678 u124 124),(R (R Z7816 u64 64) u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3614⟩,⟨⟨Z1179,Z5785,Z1179,Z1179⟩,⟨Z2044,(R (R Z6840 u68 68) u104 104),Z2044,Z2044⟩,Z2828,Z3848⟩⟩,⟨⟨⟨Z251,(R (R Z5090 u14 14) u78 78),Z251,Z251⟩,⟨(R u29 Z1470 29),Z6158,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2328 109),(R (R Z7324 u75 75) u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z537 u12 12),(R (R (R (R Z5184 u14 14) u60 60) u78 78) u124 124),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u92 (R u80 Z1638 80) 92),(R (R Z6462 u24 24) u104 104),(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,⟨(R u113 Z2550 113),(R (R Z7662 u24 24) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3359⟩,⟨⟨(R u92 Z1030 92),Z5445,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1847,(R Z6644 u108 108),Z1847,Z1847⟩,Z2750,Z3649⟩,⟨⟨Z1230,(R Z5954 u68 68),Z1230,Z1230⟩,⟨(R u109 Z2122 109),(R (R Z6863 u68 68) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2870,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4755 u14 14) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1235,(R (R Z5964 u68 68) u74 74),Z1235,Z1235⟩,⟨Z2150,(R Z6871 u68 68),Z2150,Z2150⟩,Z2879⟩,⟨⟨Z277,(R (R Z5096 u14 14) u78 78),Z277,Z277⟩,⟨(R u29 Z1483 29),(R Z6194 u74 74),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2335 45),(R (R (R Z7342 u24 24) u64 64) u75 75),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5192 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u80 Z1652 80),(R Z6472 u24 24),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u113 Z2555 113),(R (R Z7667 u24 24) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3390⟩,⟨⟨(R u29 Z1050 29),(R (R Z5496 u60 60) u124 124),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),Z6662,(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩,Z2759,Z3679⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4823 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1286 93),(R Z6006 u68 68),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2197,(R (R Z6975 u24 24) u108 108),Z2197,Z2197⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z323 u39 39),(R (R Z5123 u14 14) u78 78),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1499 93),(R Z6274 u75 75),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7507 u24 24),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3242⟩,⟨⟨Z900,Z5316,Z900,Z900⟩,⟨Z1757,(R Z6542 u108 108),Z1757,Z1757⟩,⟨(R u113 Z2602 113),(R Z7748 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3465⟩,⟨⟨(R Z1119 u24 24),(R (R Z5660 u60 60) u124 124),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1948,(R Z6708 u64 64),Z1948,Z1948⟩,Z2780,Z3759⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4886 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1360,(R Z6054 u24 24),Z1360,Z1360⟩,⟨Z2247,(R (R Z7060 u75 75) u104 104),Z2247,Z2247⟩,(R Z2994 u124 124)⟩,⟨⟨Z360,(R (R Z5144 u14 14) u78 78),Z360,Z360⟩,⟨(R u29 Z1554 29),Z6388,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z7546 u108 108),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3310⟩,⟨⟨Z941,(R (R Z5370 u60 60) u124 124),Z941,Z941⟩,⟨Z1800,(R Z6576 u108 108),Z1800,Z1800⟩,⟨(R Z2652 u60 60),(R (R Z7800 u104 104) u108 108),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3531⟩,⟨⟨Z1144,Z5748,Z1144,Z1144⟩,⟨(R u103 Z2021 103),(R Z6815 u68 68),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R Z2812 u39 39),Z3813⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z5072 u14 14) u78 78),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u92 (R u76 Z1442 76) 92),Z6118,(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨(R u109 Z2316 109),(R (R (R Z7231 u24 24) u74 74) u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3044⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R (R Z5164 u14 14) u78 78),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u93 Z1593 93),Z6432,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2523 49),(R Z7612 u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3331⟩,⟨⟨Z999,(R (R Z5400 u60 60) u124 124),Z999,Z999⟩,⟨Z1829,(R Z6620 u104 104),Z1829,Z1829⟩,⟨(R u113 Z2713 113),(R (R Z7831 u64 64) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3619⟩,⟨⟨Z1187,Z5800,Z1187,Z1187⟩,⟨Z2049,(R (R Z6848 u68 68) u104 104),Z2049,Z2049⟩,(R u103 Z2833 103),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4761 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1242,(R Z5976 u68 68),Z1242,Z1242⟩,⟨Z2170,(R Z6889 u24 24),Z2170,Z2170⟩,Z2888⟩,⟨⟨Z289,(R (R Z5101 u14 14) u78 78),Z289,Z289⟩,⟨(R u93 Z1487 93),(R Z6214 u74 74),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2358 109),(R (R (R Z7376 u64 64) u75 75) u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3197⟩,⟨⟨(R Z748 u16 16),Z5207,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1734 u33 33),(R Z6479 u24 24),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨Z2574,(R (R (R Z7672 u24 24) u64 64) u108 108),Z2574,Z2574⟩,Z3413⟩,⟨⟨(R u93 Z1076 93),Z5522,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1906 109),(R Z6672 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2768,Z3716⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4850,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1299 93),(R Z6014 u68 68),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2209,(R Z6993 u104 104),Z2209,Z2209⟩,Z2953⟩,⟨⟨(R u103 Z333 103),(R (R Z5127 u14 14) u78 78),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u29 Z1504 29),Z6350,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2421 109),(R (R Z7511 u24 24) u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3259⟩,⟨⟨(R Z907 u17 17),(R (R Z5324 u60 60) u124 124),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R Z1761 u97 97),Z6550,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2612 113),(R (R Z7769 u104 104) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3493⟩,⟨⟨Z1127,(R (R Z5690 u60 60) u124 124),Z1127,Z1127⟩,⟨Z1967,(R (R Z6736 u24 24) u68 68),Z1967,Z1967⟩,Z2784,Z3764⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5057 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1380,(R Z6070 u104 104),Z1380,Z1380⟩,⟨(R (R Z2267 u12 12) u60 60),(R (R Z7110 u24 24) u104 104),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,(R Z2998 u124 124)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z5148 u14 14) u78 78),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1564 29),(R Z6402 u24 24),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2490 49),(R Z7556 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3315 u124 124)⟩,⟨⟨(R Z962 u17 17),Z5376,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R Z1815 u97 97),Z6584,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2666,(R Z7805 u104 104),Z2666,Z2666⟩,Z3572⟩,⟨⟨Z1148,Z5757,Z1148,Z1148⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R (R Z6822 u24 24) u68 68) u108 108),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,Z2818,Z3823⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z5079 u14 14) u78 78),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u92 Z1450 92),Z6130,(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u109 Z2320 109),(R (R Z7270 u74 74) u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3048 u124 124)⟩,⟨⟨Z525,(R (R Z5176 u14 14) u78 78),Z525,Z525⟩,⟨Z1606,Z6440,Z1606,Z1606⟩,⟨(R u49 Z2527 49),Z7625,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3339⟩,⟨⟨Z1016,(R (R Z5415 u60 60) u124 124),Z1016,Z1016⟩,⟨Z1833,(R Z6630 u108 108),Z1833,Z1833⟩,⟨Z2731,Z7846,Z2731,Z2731⟩,Z3635⟩,⟨⟨Z1196,(R (R Z5850 u60 60) u124 124),Z1196,Z1196⟩,⟨(R Z2053 u39 39),(R (R Z6855 u64 64) u68 68),(R Z2053 u39 39),(R Z2053 u39 39)⟩,Z2843,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4767 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1249,(R (R Z5984 u24 24) u68 68),Z1249,Z1249⟩,⟨(R (R Z2185 u74 74) u108 108),(R Z6947 u24 24),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,(R Z2892 u104 104)⟩,⟨⟨Z296,(R (R Z5111 u14 14) u78 78),Z296,Z296⟩,⟨(R u93 Z1491 93),(R Z6226 u74 74),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2381 u78 78),(R Z7494 u108 108),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3206⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z5265 u60 60) u124 124),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1749,(R Z6486 u24 24),Z1749,Z1749⟩,⟨(R u49 Z2578 49),(R Z7680 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3424⟩,⟨⟨(R u93 Z1088 93),Z5542,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1924,Z6681,Z1924,Z1924⟩,Z2772,Z3726⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4862,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1327,(R Z6024 u68 68),Z1327,Z1327⟩,⟨Z2232,(R Z7012 u104 104),Z2232,Z2232⟩,Z2978⟩,⟨⟨(R u103 Z342 103),(R (R Z5132 u14 14) u78 78),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1527 93),Z6368,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2435,(R Z7532 u108 108),Z2435,Z2435⟩,Z3292⟩,⟨⟨Z926,Z5342,Z926,Z926⟩,⟨(R (R Z1787 u33 33) u39 39),Z6558,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u113 Z2616 113),(R (R Z7775 u64 64) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3500⟩,⟨⟨Z1133,Z5716,Z1133,Z1133⟩,⟨(R Z1972 u104 104),(R (R Z6794 u24 24) u68 68),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2791,Z3774⟩⟩,⟨⟨⟨Z147,(R (R Z5061 u14 14) u78 78),Z147,Z147⟩,⟨(R u92 Z1390 92),Z6080,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u45 Z2299 45),(R (R Z7117 u24 24) u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3016⟩,⟨⟨(R u80 Z387 80),(R (R (R (R Z5154 u14 14) u60 60) u78 78) u124 124),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u29 Z1568 29),Z6416,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2506 113),(R (R Z7571 u24 24) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3319⟩,⟨⟨(R Z983 u81 81),Z5381,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1821,(R Z6600 u64 64),Z1821,Z1821⟩,⟨(R Z2675 u124 124),(R (R Z7811 u64 64) u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3594⟩,⟨⟨(R Z1169 u24 24),(R (R Z5776 u60 60) u124 124),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2041,(R (R Z6827 u24 24) u68 68),Z2041,Z2041⟩,Z2822,Z3829⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5087 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u92 Z1461 92) u124 124),Z6148,(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨(R u109 Z2324 109),(R (R Z7308 u24 24) u75 75),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3105⟩,⟨⟨(R Z534 u12 12),(R (R Z5181 u14 14) u78 78),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z6456 u24 24),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2531 49),(R (R Z7653 u24 24) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3353⟩,⟨⟨(R u92 Z1024 92),Z5439,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1837,(R Z6638 u108 108),Z1837,Z1837⟩,Z2743,Z3642⟩,⟨⟨Z1200,(R (R Z5872 u60 60) u124 124),Z1200,Z1200⟩,⟨(R u109 Z2115 109),(R (R Z6860 u68 68) u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R (R Z2866 u24 24) u64 64),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4789,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1255 29),(R (R Z5998 u68 68) u104 104),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2189,(R Z6963 u104 104),Z2189,Z2189⟩,(R u113 Z2921 113)⟩,⟨⟨Z300,(R (R Z5117 u14 14) u78 78),Z300,Z300⟩,⟨(R u93 Z1495 93),(R (R Z6246 u24 24) u75 75),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2394 45),(R Z7503 u24 24),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3211⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z5300 u60 60) u124 124),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1753,Z6534,Z1753,Z1753⟩,⟨(R u49 Z2588 49),(R (R Z7741 u104 104) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3460⟩,⟨⟨Z1115,(R (R Z5614 u60 60) u124 124),Z1115,Z1115⟩,⟨Z1937,(R Z6686 u64 64),Z1937,Z1937⟩,Z2776,Z3735⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4871,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u92 Z1344 92),(R Z6034 u74 74),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R (R Z2239 u75 75) u108 108),Z7024,(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,Z2990⟩,⟨⟨Z347,(R (R Z5137 u14 14) u78 78),Z347,Z347⟩,⟨(R u93 Z1533 93),Z6380,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2457 u16 16),(R Z7542 u104 104),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3299⟩,⟨⟨(R Z932 u81 81),Z5363,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u103 Z1796 103),(R Z6568 u64 64),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2647,Z7789,Z2647,Z2647⟩,Z3506⟩,⟨⟨Z1138,(R (R Z5735 u60 60) u124 124),Z1138,Z1138⟩,⟨(R Z1976 u104 104),(R (R Z6805 u64 64) u68 68),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R Z2808 u39 39),Z3799⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5067 u14 14) u78 78),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1401,Z6090,Z1401,Z1401⟩,⟨(R u45 Z2312 45),(R (R Z7203 u24 24) u74 74),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3038⟩,⟨⟨(R u1 Z408 1),(R (R Z5159 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1583 93),(R Z6424 u108 108),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2512 113),(R (R Z7577 u24 24) u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3325⟩,⟨⟨(R Z988 u81 81),Z5388,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1825,(R Z6608 u104 104),Z1825,Z1825⟩,⟨(R Z2679 u124 124),(R Z7818 u108 108),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3615⟩,⟨⟨Z1180,(R (R Z5786 u60 60) u124 124),Z1180,Z1180⟩,⟨Z2045,(R (R Z6841 u68 68) u108 108),Z2045,Z2045⟩,(R u103 Z2829 103),Z3854⟩⟩,⟨⟨⟨Z259,(R (R Z5091 u14 14) u78 78),Z259,Z259⟩,⟨(R u29 Z1471 29),(R (R Z6170 u74 74) u75 75),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2329,(R Z7326 u75 75),Z2329,Z2329⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z618,(R (R (R (R Z5187 u14 14) u60 60) u78 78) u124 124),Z618,Z618⟩,⟨(R u92 Z1643 92),(R (R Z6464 u24 24) u104 104),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R u113 Z2551 113),(R (R Z7663 u24 24) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3373⟩,⟨⟨(R u92 Z1033 92),Z5458,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z6652 u64 64) u108 108),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,Z2751,Z3651⟩,⟨⟨Z1231,(R Z5956 u68 68),Z1231,Z1231⟩,⟨(R u109 Z2128 109),(R (R Z6864 u68 68) u108 108),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2871,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4757 u14 14) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1236,(R (R Z5966 u68 68) u75 75),Z1236,Z1236⟩,⟨Z2151,(R Z6872 u68 68),Z2151,Z2151⟩,Z2881⟩,⟨⟨Z283,(R (R Z5098 u14 14) u78 78),Z283,Z283⟩,⟨(R u93 Z1484 93),(R (R Z6204 u74 74) u104 104),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2337 45),(R (R Z7362 u75 75) u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3182 u64 64)⟩,⟨⟨Z724,Z5193,Z724,Z724⟩,⟨Z1712,(R Z6474 u24 24),Z1712,Z1712⟩,⟨(R u113 Z2556 113),(R (R Z7668 u24 24) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3395⟩,⟨⟨(R u29 Z1051 29),(R (R Z5503 u60 60) u124 124),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1871,Z6664,Z1871,Z1871⟩,Z2762,Z3689⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4835 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1287 93),(R Z6008 u68 68),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2198,(R Z6979 u24 24),Z2198,Z2198⟩,(R u113 Z2939 113)⟩,⟨⟨Z329,(R (R (R (R Z5124 u14 14) u60 60) u78 78) u124 124),Z329,Z329⟩,⟨Z1500,(R Z6282 u75 75),Z1500,Z1500⟩,⟨(R u109 Z2411 109),(R Z7508 u24 24),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3243⟩,⟨⟨Z901,Z5317,Z901,Z901⟩,⟨Z1758,(R Z6544 u108 108),Z1758,Z1758⟩,⟨(R u113 Z2603 113),(R Z7749 u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3488⟩,⟨⟨(R Z1121 u24 24),Z5666,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1950,(R Z6712 u64 64),Z1950,Z1950⟩,Z2781,Z3761⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4891 u60 60) u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1375,(R Z6056 u24 24),Z1375,Z1375⟩,⟨Z2253,(R Z7087 u104 104),Z2253,Z2253⟩,(R Z2995 u124 124)⟩,⟨⟨Z366,(R (R (R (R Z5145 u14 14) u60 60) u78 78) u124 124),Z366,Z366⟩,⟨(R u29 Z1555 29),Z6392,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u80 Z2471 80),(R Z7548 u108 108),(R u80 Z2471 80),(R u80 Z2471 80)⟩,(R Z3312 u124 124)⟩,⟨⟨(R Z957 u17 17),Z5371,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u103 Z1808 103),Z6578,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2653 u60 60),(R (R Z7801 u104 104) u108 108),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3534⟩,⟨⟨Z1145,(R (R Z5750 u60 60) u124 124),Z1145,Z1145⟩,⟨(R u103 Z2022 103),(R (R Z6817 u64 64) u68 68),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2815,Z3816⟩⟩,⟨⟨⟨Z194,(R (R Z5075 u14 14) u78 78),Z194,Z194⟩,⟨(R u92 Z1444 92),Z6120,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u109 Z2317 109),(R (R Z7232 u24 24) u74 74),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3045⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R Z5172 u14 14) u78 78),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u93 Z1594 93),Z6434,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2524 49),Z7620,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3333⟩,⟨⟨Z1005,Z5401,Z1005,Z1005⟩,⟨Z1830,(R Z6624 u104 104),Z1830,Z1830⟩,⟨(R u113 Z2714 113),Z7835,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3620⟩,⟨⟨Z1190,Z5809,Z1190,Z1190⟩,⟨Z2050,(R (R Z6849 u68 68) u108 108),Z2050,Z2050⟩,Z2835,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4764 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1243,(R Z5978 u68 68),Z1243,Z1243⟩,⟨Z2179,(R (R Z6905 u24 24) u74 74),Z2179,Z2179⟩,(R Z2889 u104 104)⟩,⟨⟨Z292,(R (R Z5105 u14 14) u78 78),Z292,Z292⟩,⟨(R u93 Z1488 93),(R Z6216 u74 74),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2360 109),(R Z7390 u75 75),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3198⟩,⟨⟨(R u80 Z758 80),(R (R Z5219 u60 60) u124 124),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1735 u33 33),(R Z6480 u24 24),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨Z2575,(R Z7673 u24 24),Z2575,Z2575⟩,Z3417⟩,⟨⟨(R u93 Z1077 93),Z5531,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6674,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2769,Z3719⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4855,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1304 u81 81),(R Z6016 u68 68),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2210,(R Z7000 u64 64),Z2210,Z2210⟩,Z2964⟩,⟨⟨(R u103 Z335 103),(R (R Z5128 u14 14) u78 78),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u29 Z1505 29),Z6352,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z7523 u104 104),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3260⟩,⟨⟨Z920,Z5326,Z920,Z920⟩,⟨(R Z1762 u97 97),Z6552,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2613 113),(R Z7770 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3495⟩,⟨⟨Z1128,Z5708,Z1128,Z1128⟩,⟨Z1968,(R (R (R Z6752 u24 24) u68 68) u74 74),Z1968,Z1968⟩,Z2785,Z3765⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5058 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1382 u28 28),(R Z6072 u104 104),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R (R Z2268 u12 12) u60 60),(R (R Z7111 u24 24) u108 108),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,Z2999⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z5150 u14 14) u78 78),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1565 29),(R Z6404 u24 24),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2492 49),Z7559,(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R Z3316 u124 124)⟩,⟨⟨Z967,Z5378,Z967,Z967⟩,⟨Z1818,Z6588,Z1818,Z1818⟩,⟨Z2667,(R Z7806 u104 104),Z2667,Z2667⟩,Z3575⟩,⟨⟨Z1160,(R (R Z5758 u60 60) u124 124),Z1160,Z1160⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z6823 u24 24) u68 68),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R u103 Z2819 103),Z3824⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5081 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u92 (R u76 Z1451 76) 92),Z6132,(R u92 (R u76 Z1451 76) 92),(R u92 (R u76 Z1451 76) 92)⟩,⟨(R u109 Z2321 109),(R (R (R Z7271 u64 64) u74 74) u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3049 u124 124)⟩,⟨⟨Z530,(R (R Z5177 u14 14) u78 78),Z530,Z530⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z6444,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u49 Z2528 49),(R (R Z7644 u24 24) u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3341⟩,⟨⟨(R u92 Z1017 92),(R (R Z5416 u60 60) u124 124),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1834,(R Z6632 u108 108),Z1834,Z1834⟩,⟨Z2734,(R Z7848 u64 64),Z2734,Z2734⟩,Z3637⟩,⟨⟨Z1197,(R (R Z5851 u60 60) u124 124),Z1197,Z1197⟩,⟨Z2083,(R (R (R Z6856 u68 68) u104 104) u108 108),Z2083,Z2083⟩,Z2846,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4774,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1251,(R Z5990 u68 68),Z1251,Z1251⟩,⟨(R (R Z2186 u74 74) u108 108),(R Z6951 u104 104),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,Z2893⟩,⟨⟨(R Z297 u78 78),(R (R (R (R Z5112 u14 14) u60 60) u78 78) u124 124),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1492 93),(R (R Z6232 u64 64) u74 74),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2383 45),Z7498,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3207⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z5282 u60 60) u124 124),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1750,(R Z6488 u24 24),Z1750,Z1750⟩,⟨(R u49 Z2579 49),(R (R Z7684 u24 24) u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3427⟩,⟨⟨(R Z1091 u81 81),Z5550,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1927,Z6682,Z1927,Z1927⟩,Z2773,Z3729⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z4864,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨(R u92 Z1335 92),(R (R Z6028 u64 64) u68 68),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R Z2236 u108 108),(R Z7013 u104 104),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z2979⟩,⟨⟨(R u103 Z344 103),(R (R Z5134 u14 14) u78 78),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1528 93),(R Z6370 u104 104),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2440,(R (R Z7539 u104 104) u108 108),Z2440,Z2440⟩,Z3293⟩,⟨⟨Z927,(R (R Z5349 u60 60) u124 124),Z927,Z927⟩,⟨(R (R Z1788 u33 33) u39 39),Z6560,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2617 113),(R Z7776 u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3501⟩,⟨⟨Z1134,Z5721,Z1134,Z1134⟩,⟨(R Z1973 u104 104),(R (R Z6798 u68 68) u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2796,Z3793⟩⟩,⟨⟨⟨Z153,(R (R Z5062 u14 14) u78 78),Z153,Z153⟩,⟨(R u92 Z1391 92),Z6082,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 Z2300 45),(R (R Z7145 u104 104) u108 108),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3018⟩,⟨⟨(R u80 Z393 80),(R (R Z5155 u14 14) u78 78),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u29 Z1569 29),(R Z6418 u104 104),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2507 113),(R Z7572 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3320⟩,⟨⟨(R Z984 u81 81),Z5383,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1822,(R (R Z6602 u104 104) u108 108),Z1822,Z1822⟩,⟨(R Z2676 u124 124),(R (R Z7814 u64 64) u104 104),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3595⟩,⟨⟨(R Z1172 u24 24),Z5777,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2042,(R (R (R Z6828 u24 24) u64 64) u68 68),Z2042,Z2042⟩,(R u103 Z2823 103),Z3830⟩⟩,⟨⟨⟨Z244,(R (R Z5088 u14 14) u78 78),Z244,Z244⟩,⟨(R u29 Z1468 29),Z6150,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2325 109),(R (R Z7312 u75 75) u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z535 u12 12),(R (R Z5182 u14 14) u78 78),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R Z6458 u24 24),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2532 49),(R (R (R Z7660 u24 24) u104 104) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3355⟩,⟨⟨(R u92 Z1026 92),Z5441,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1838,(R Z6640 u108 108),Z1838,Z1838⟩,Z2748,Z3644⟩,⟨⟨Z1228,Z5935,Z1228,Z1228⟩,⟨(R u109 Z2116 109),(R (R Z6861 u68 68) u104 104),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2867,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4790,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1260 29),(R (R Z6000 u68 68) u104 104),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2192,(R Z6972 u24 24),Z2192,Z2192⟩,(R u113 Z2927 113)⟩,⟨⟨Z308,(R (R Z5118 u14 14) u78 78),Z308,Z308⟩,⟨(R u93 Z1496 93),(R Z6254 u75 75),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2395 45),(R (R Z7504 u24 24) u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z5302,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1754,Z6536,Z1754,Z1754⟩,⟨(R u49 Z2589 49),(R Z7742 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3462⟩,⟨⟨(R Z1116 u24 24),(R (R Z5635 u60 60) u124 124),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1940,Z6690,Z1940,Z1940⟩,Z2777,Z3739⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4872,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u92 Z1346 92),(R Z6036 u74 74),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R (R Z2240 u75 75) u108 108),Z7029,(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,Z2991⟩,⟨⟨Z353,(R (R Z5138 u14 14) u78 78),Z353,Z353⟩,⟨(R u93 Z1535 93),Z6382,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7543 u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3304⟩,⟨⟨(R Z933 u81 81),Z5364,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u103 Z1797 103),(R Z6570 u104 104),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2649 u60 60),(R (R Z7797 u104 104) u108 108),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3512⟩,⟨⟨Z1140,Z5736,Z1140,Z1140⟩,⟨(R u103 Z2015 103),(R (R Z6806 u24 24) u68 68),(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z2809,Z3800⟩⟩,⟨⟨⟨Z164,(R (R Z5069 u14 14) u78 78),Z164,Z164⟩,⟨Z1404,Z6092,Z1404,Z1404⟩,⟨(R u109 Z2313 109),(R (R Z7207 u74 74) u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3041⟩,⟨⟨(R u1 Z420 1),(R (R Z5161 u14 14) u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1590 93),Z6426,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),(R (R Z7605 u104 104) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3326⟩,⟨⟨Z989,Z5389,Z989,Z989⟩,⟨Z1826,(R Z6610 u104 104),Z1826,Z1826⟩,⟨(R Z2680 u124 124),(R Z7820 u108 108),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3616⟩,⟨⟨Z1181,(R (R Z5787 u60 60) u124 124),Z1181,Z1181⟩,⟨Z2046,(R Z6842 u68 68),Z2046,Z2046⟩,(R u103 Z2830 103),Z3855⟩⟩,⟨⟨⟨Z263,(R (R Z5092 u14 14) u78 78),Z263,Z263⟩,⟨(R u29 Z1472 29),(R Z6182 u74 74),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2330 45),(R (R (R Z7335 u24 24) u75 75) u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5188 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u92 (R u80 Z1649 80) 92),(R (R Z6466 u24 24) u108 108),(R u92 (R u80 Z1649 80) 92),(R u92 (R u80 Z1649 80) 92)⟩,⟨(R u113 Z2552 113),(R (R Z7664 u24 24) u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3375⟩,⟨⟨(R Z1038 u68 68),Z5472,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),Z6654,(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,Z2754,Z3656⟩,⟨⟨Z1232,(R Z5958 u68 68),Z1232,Z1232⟩,⟨(R Z2133 u97 97),(R (R Z6866 u68 68) u108 108),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2873,(R (R Z4751 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4758 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1237,(R (R Z5968 u68 68) u75 75),Z1237,Z1237⟩,⟨Z2152,(R (R Z6873 u64 64) u68 68),Z2152,Z2152⟩,Z2884⟩,⟨⟨Z285,(R (R (R (R Z5099 u14 14) u60 60) u78 78) u124 124),Z285,Z285⟩,⟨(R u93 Z1485 93),(R (R Z6206 u74 74) u108 108),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2356 109),(R (R (R Z7370 u75 75) u104 104) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3195⟩,⟨⟨Z741,Z5198,Z741,Z741⟩,⟨Z1723,(R Z6476 u24 24),Z1723,Z1723⟩,⟨(R u113 Z2557 113),(R (R Z7669 u24 24) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3397⟩,⟨⟨(R u29 Z1057 29),(R (R Z5507 u60 60) u124 124),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6666,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2763,Z3690⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4838,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1292 93),(R Z6010 u68 68),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2199,(R Z6980 u24 24),Z2199,Z2199⟩,Z2942⟩,⟨⟨(R u103 Z330 103),(R (R Z5125 u14 14) u78 78),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u29 Z1501 29),(R Z6286 u75 75),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7509 u24 24),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3244⟩,⟨⟨(R Z904 u17 17),Z5318,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R Z1759 u97 97),Z6546,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2604 113),(R (R Z7753 u64 64) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3489⟩,⟨⟨Z1122,(R (R Z5669 u60 60) u124 124),Z1122,Z1122⟩,⟨Z1956,(R (R Z6719 u24 24) u68 68),Z1956,Z1956⟩,Z2782,Z3762⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4895 u60 60) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1376,Z6062,Z1376,Z1376⟩,⟨(R Z2264 u12 12),(R Z7095 u24 24),(R Z2264 u12 12),(R Z2264 u12 12)⟩,(R Z2996 u124 124)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z5146 u14 14) u78 78),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1556 29),Z6396,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u80 Z2477 80),Z7554,(R u80 Z2477 80),(R u80 Z2477 80)⟩,(R Z3313 u124 124)⟩,⟨⟨(R Z959 u17 17),Z5373,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u103 Z1809 103),Z6580,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2654 u60 60),(R (R (R Z7802 u64 64) u104 104) u108 108),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3536⟩,⟨⟨Z1146,(R (R Z5751 u60 60) u124 124),Z1146,Z1146⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z6819 u24 24) u68 68),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R u103 Z2816 103),Z3818⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5077 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u92 (R u76 Z1445 76) 92),(R Z6122 u24 24),(R u92 (R u76 Z1445 76) 92),(R u92 (R u76 Z1445 76) 92)⟩,⟨(R u109 Z2318 109),(R (R Z7233 u24 24) u74 74),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3046 u124 124)⟩,⟨⟨(R Z483 u12 12),(R (R Z5174 u14 14) u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1595 93),Z6436,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2525 49),Z7621,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3335⟩,⟨⟨(R (R Z1011 u24 24) u28 28),(R (R Z5405 u60 60) u124 124),(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨Z1831,(R (R Z6626 u64 64) u104 104),Z1831,Z1831⟩,⟨(R u113 Z2719 113),(R Z7841 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3632⟩,⟨⟨Z1193,(R (R Z5811 u60 60) u124 124),Z1193,Z1193⟩,⟨(R Z2051 u39 39),(R Z6850 u68 68),(R Z2051 u39 39),(R Z2051 u39 39)⟩,Z2840,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z4765 u14 14) u60 60) u78 78) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1246,(R Z5980 u68 68),Z1246,Z1246⟩,⟨(R Z2183 u108 108),(R (R Z6909 u74 74) u104 104),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R Z2890 u104 104)⟩,⟨⟨(R Z294 u78 78),(R (R Z5106 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1489 93),(R Z6218 u74 74),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2361 109),(R Z7489 u24 24),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3199⟩,⟨⟨(R Z776 u75 75),Z5223,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R Z1736 u33 33),(R Z6482 u24 24),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 Z2576 49),(R Z7674 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3420⟩,⟨⟨(R u93 Z1082 93),Z5532,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6676,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2770,Z3722⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4856 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1307,(R Z6020 u68 68),Z1307,Z1307⟩,⟨Z2212,(R (R Z7009 u104 104) u108 108),Z2212,Z2212⟩,Z2965⟩,⟨⟨(R u103 Z336 103),(R (R Z5129 u14 14) u78 78),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u29 Z1507 29),(R Z6354 u24 24),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z7524 u108 108),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3261⟩,⟨⟨Z921,Z5329,Z921,Z921⟩,⟨(R Z1763 u97 97),Z6554,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2614 113),(R Z7771 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3496⟩,⟨⟨Z1131,(R (R Z5714 u60 60) u124 124),Z1131,Z1131⟩,⟨Z1969,(R (R (R Z6767 u24 24) u68 68) u75 75),Z1969,Z1969⟩,Z2786,Z3767⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5059 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1383 u28 28),(R Z6074 u108 108),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2297 45),(R Z7112 u24 24),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3012⟩,⟨⟨(R u80 Z381 80),(R (R Z5151 u14 14) u78 78),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u29 Z1566 29),Z6410,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2495 49),(R Z7568 u24 24),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3317⟩,⟨⟨Z969,(R (R Z5379 u60 60) u124 124),Z969,Z969⟩,⟨Z1819,Z6592,Z1819,Z1819⟩,⟨Z2670,(R (R Z7807 u64 64) u104 104),Z2670,Z2670⟩,Z3589⟩,⟨⟨Z1165,Z5759,Z1165,Z1165⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z6824 u24 24) u68 68),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,Z2820,Z3825⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R (R Z5085 u14 14) u60 60) u78 78) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u92 (R u76 Z1453 76) 92),(R Z6142 u108 108),(R u92 (R u76 Z1453 76) 92),(R u92 (R u76 Z1453 76) 92)⟩,⟨(R u109 Z2322 109),(R (R Z7272 u74 74) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3050 u124 124)⟩,⟨⟨Z531,(R (R Z5179 u14 14) u78 78),Z531,Z531⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R Z6448 u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2529 49),(R (R Z7645 u24 24) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3351⟩,⟨⟨(R u92 Z1020 92),Z5417,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1835,(R Z6634 u108 108),Z1835,Z1835⟩,Z2736,Z3639⟩,⟨⟨Z1198,(R (R Z5860 u60 60) u124 124),Z1198,Z1198⟩,⟨(R u45 Z2084 45),(R (R Z6857 u68 68) u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2852,Z3878⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4775,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1252,(R Z5992 u68 68),Z1252,Z1252⟩,⟨(R Z2187 u74 74),(R Z6958 u64 64),(R Z2187 u74 74),(R Z2187 u74 74)⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z298 u78 78),(R (R Z5113 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1493 93),(R Z6242 u75 75),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2385 45),(R Z7500 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3208⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z5292,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1751,(R (R Z6490 u24 24) u64 64),Z1751,Z1751⟩,⟨(R u49 Z2586 49),(R Z7733 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3428⟩,⟨⟨Z1095,(R (R Z5605 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1935,Z6683,Z1935,Z1935⟩,Z2774,Z3732⟩⟩,⟨⟨⟨Z88,(R (R Z4865 u60 60) u124 124),Z88,Z88⟩,⟨(R u92 Z1337 92),Z6030,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R (R Z2237 u75 75) u108 108),(R (R Z7015 u64 64) u104 104),(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,Z2982⟩,⟨⟨(R u103 Z345 103),(R (R (R (R Z5135 u14 14) u60 60) u78 78) u124 124),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1530 93),(R Z6372 u104 104),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2446,(R Z7540 u104 104),Z2446,Z2446⟩,Z3294⟩,⟨⟨(R Z930 u81 81),Z5352,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1789 u33 33),Z6562,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2626,(R Z7777 u108 108),Z2626,Z2626⟩,Z3503⟩,⟨⟨Z1135,(R (R Z5722 u60 60) u124 124),Z1135,Z1135⟩,⟨(R Z1974 u104 104),(R (R Z6799 u68 68) u108 108),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2802,Z3794⟩⟩,⟨⟨⟨Z160,(R (R Z5063 u14 14) u78 78),Z160,Z160⟩,⟨(R u92 Z1393 92),Z6084,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u45 Z2301 45),(R Z7155 u108 108),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3023 u60 60)⟩,⟨⟨(R (R Z402 u68 68) u104 104),(R (R Z5156 u14 14) u78 78),(R (R Z402 u68 68) u104 104),(R (R Z402 u68 68) u104 104)⟩,⟨(R u93 Z1581 93),(R Z6420 u104 104),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2508 113),(R Z7573 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3321⟩,⟨⟨(R Z985 u81 81),Z5386,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1823,(R (R Z6604 u104 104) u108 108),Z1823,Z1823⟩,⟨Z2677,(R Z7815 u104 104),Z2677,Z2677⟩,Z3613⟩,⟨⟨Z1175,Z5784,Z1175,Z1175⟩,⟨Z2043,(R Z6839 u68 68),Z2043,Z2043⟩,(R u103 Z2827 103),Z3847⟩⟩,⟨⟨⟨Z247,(R (R Z5089 u14 14) u78 78),Z247,Z247⟩,⟨(R u29 Z1469 29),Z6152,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2326 109),(R Z7314 u75 75),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z536 u12 12),(R (R Z5183 u14 14) u78 78),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R Z6460 u24 24),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2549 113),(R (R Z7661 u24 24) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3357⟩,⟨⟨Z1028,Z5443,Z1028,Z1028⟩,⟨Z1843,(R Z6642 u108 108),Z1843,Z1843⟩,Z2749,Z3647⟩,⟨⟨Z1229,Z5938,Z1229,Z1229⟩,⟨(R u109 Z2121 109),(R (R (R Z6862 u64 64) u68 68) u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2868,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4796 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1261 29),(R (R Z6002 u68 68) u108 108),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2193,(R Z6973 u24 24),Z2193,Z2193⟩,(R u113 Z2928 113)⟩,⟨⟨Z314,(R (R Z5120 u14 14) u78 78),Z314,Z314⟩,⟨(R u93 Z1497 93),(R (R Z6266 u75 75) u108 108),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2398 45),(R (R Z7505 u24 24) u108 108),(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z883,(R (R Z5310 u60 60) u124 124),Z883,Z883⟩,⟨Z1755,(R Z6538 u104 104),Z1755,Z1755⟩,⟨(R u49 Z2590 49),(R Z7743 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3463⟩,⟨⟨(R Z1117 u24 24),Z5654,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1943,Z6694,Z1943,Z1943⟩,Z2778,Z3756⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4873 u60 60) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u92 Z1348 92),Z6050,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R Z2241 u75 75),(R (R Z7041 u24 24) u74 74),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z2992⟩,⟨⟨Z354,(R (R Z5141 u14 14) u78 78),Z354,Z354⟩,⟨(R Z1552 u78 78),Z6384,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7544 u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3305⟩,⟨⟨(R Z934 u81 81),Z5366,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u103 Z1798 103),(R Z6572 u104 104),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R Z2650 u60 60),(R (R Z7798 u104 104) u108 108),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3527⟩,⟨⟨Z1142,(R (R Z5740 u60 60) u124 124),Z1142,Z1142⟩,⟨(R u103 Z2016 103),(R (R Z6810 u68 68) u104 104),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R Z2810 u39 39),Z3810⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R (R Z5070 u14 14) u60 60) u78 78) u124 124),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1412 u75 75),Z6094,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u109 Z2314 109),(R (R Z7215 u24 24) u74 74),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3042⟩,⟨⟨(R u65 Z452 65),(R (R (R (R Z5162 u14 14) u60 60) u78 78) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1591 93),Z6428,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7606 u104 104),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3327⟩,⟨⟨Z992,Z5397,Z992,Z992⟩,⟨Z1827,(R Z6612 u104 104),Z1827,Z1827⟩,⟨(R u49 Z2682 49),(R (R Z7822 u64 64) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3617⟩,⟨⟨Z1184,Z5788,Z1184,Z1184⟩,⟨Z2047,(R Z6843 u68 68),Z2047,Z2047⟩,Z2831,Z3857⟩⟩,⟨⟨⟨Z270,(R (R Z5093 u14 14) u78 78),Z270,Z270⟩,⟨(R u29 Z1474 29),(R (R Z6186 u24 24) u74 74),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2331 45),(R (R (R Z7336 u24 24) u75 75) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R (R Z5190 u14 14) u60 60) u78 78) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u92 Z1650 92),(R (R Z6468 u24 24) u108 108),(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R u113 Z2553 113),(R (R Z7665 u24 24) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3382⟩,⟨⟨Z1042,Z5474,Z1042,Z1042⟩,⟨(R (R Z1867 u68 68) u104 104),Z6656,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,Z2756,Z3672⟩,⟨⟨Z1233,(R Z5960 u68 68),Z1233,Z1233⟩,⟨Z2136,(R (R (R Z6868 u64 64) u68 68) u108 108),Z2136,Z2136⟩,Z2875,(R (R Z4752 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26467 ok26467)
