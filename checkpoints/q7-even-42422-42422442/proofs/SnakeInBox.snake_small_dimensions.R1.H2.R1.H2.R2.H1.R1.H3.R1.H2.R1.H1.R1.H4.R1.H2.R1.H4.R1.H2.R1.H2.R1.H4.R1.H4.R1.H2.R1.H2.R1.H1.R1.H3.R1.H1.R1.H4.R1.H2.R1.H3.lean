import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s29916 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375457) (lf 57349) (lf 57349)) (node (lf 10330573028832560971784) (lf 774702701744554008) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 855787295240175770) (lf 109962840309806) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 106994141370981130044981282) (lf 9003056017858387312648) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1122313) (lf 107212987236382) (lf 1122313) (lf 1122313)) (node (lf 8412526040113556504708) (lf 7895918118056491204636) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035937878814244998) (lf 13422805064) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906726059) (lf 127556503011396) (lf 15906726059) (lf 15906726059))) (node (node (lf 17043571204107) (lf 963880284506996808) (lf 17043571204107) (lf 17043571204107)) (node (lf 7449468967) (lf 6715389548831227346974) (lf 7449468967) (lf 7449468967)) (node (lf 130306960629957) (lf 85222083985428) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577781943) (lf 9076870032243798425638) (lf 16577781943) (lf 16577781943))) (node (node (lf 99516339626131) (lf 79173293244432) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424759956) (lf 109959619084328) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348821) (lf 1098986071620747332) (lf 53332287348821) (lf 53332287348821)) (lf 3178789))) (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (node (lf 1269907) (lf 7895981166252251250712) (lf 1269907) (lf 1269907)) (node (lf 4362592287) (lf 12080119860) (lf 4362592287) (lf 4362592287)) (node (lf 7047258149) (lf 8560036925811680657422) (lf 7047258149) (lf 7047258149))) (node (node (lf 7379382255801213173892) (lf 112163272884264) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 22542605918217) (lf 7822194192156302082076) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120437257) (lf 698140414741495816) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040935654) (lf 135255500439656) (lf 16040935654) (lf 16040935654))) (node (node (lf 711647915559436422) (lf 116554675683395) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 385069) (lf 7896026205547059920926) (lf 385069) (lf 385069)) (node (lf 114912724066449) (lf 11141341222) (lf 114912724066449) (lf 114912724066449)) (node (lf 134156258083004) (lf 1098979471933505592) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 7822230218758660702340) (lf 7895990169053459496976) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101717107859607) (lf 7895990184446622285868) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608356753915930) (lf 1071984265065775208) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3424567))) (node (node (node (lf 10000343173) (lf 3408255) (lf 10000343173) (lf 10000343173)) (node (lf 10551960982613777399822) (lf 7896026202248525037592) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1630403) (lf 963870381587300406) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 114359276273686) (lf 15369543845) (lf 15369543845))) (node (node (lf 24740957888523) (lf 900815593925050414) (lf 24740957888523) (lf 24740957888523)) (node (lf 7046766601) (lf 100066027552796) (lf 7046766601) (lf 7046766601)) (node (lf 128106595131529) (lf 10403020812) (lf 128106595131529) (lf 128106595131529)) (node (lf 1108019665060905138) (lf 882795692824231972) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 79724190736521) (lf 7822104113566684741648) (lf 79724190736521) (lf 79724190736521)) (node (lf 1466419) (lf 963857190132301854) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 16509788278) (lf 64327135043605) (lf 64327135043605)) (node (lf 3514795) (lf 1071984262045827160) (lf 3514795) (lf 3514795))) (node (node (lf 118207768879251) (lf 79173293441040) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772813353) (lf 900814488306450476) (lf 31339772813353) (lf 31339772813353)) (node (lf 6241820749) (lf 108860778528776) (lf 6241820749) (lf 6241820749)) (lf 3195205))) (node (node (node (lf 2617368583) (lf 819738698689306648) (lf 2617368583) (lf 2617368583)) (node (lf 29140078370853) (lf 116558433779736) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377247941) (lf 109959619084352) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257831) (lf 11006574628) (lf 15638257831) (lf 15638257831))) (node (node (lf 95117487743109) (lf 12214362166) (lf 95117487743109) (lf 95117487743109)) (node (lf 7315234853) (lf 918820094346887196) (lf 7315234853) (lf 7315234853)) (node (lf 44535388921925) (lf 747682759824424974) (lf 44535388921925) (lf 44535388921925)) (node (lf 16443547861) (lf 882796792335859750) (lf 16443547861) (lf 16443547861))) (node (node (lf 14161436819) (lf 711647910256951312) (lf 14161436819) (lf 14161436819)) (node (lf 64324987297813) (lf 954858784151683112) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106587159) (lf 1044926383417786406) (lf 48934106587159) (lf 48934106587159)) (lf 3195157)) (node (node (lf 7896026202252887867526) (lf 6641530511643681980440) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 499739) (lf 7896161321232462676012) (lf 499739) (lf 499739)) (node (lf 14967038111) (lf 9076545756577952743432) (lf 14967038111) (lf 14967038111)) (lf 3375445)))) (node (node (node (node (lf 155655) (lf 3490145) (lf 155655) (lf 155655)) (node (lf 101715094446217) (lf 10200875032) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094074925) (lf 112161863598126) (lf 4094074925) (lf 4094074925)) (node (lf 1876163) (lf 135249326424076) (lf 1876163) (lf 1876163))) (node (node (lf 79791760605864921497911300) (lf 10603749406) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88859811084653856798556166) (lf 819740897712603164) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453701) (lf 117661435084876) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315497005) (lf 13288276038) (lf 7315497005) (lf 7315497005))) (node (node (lf 81604190059559036492267526) (lf 954875276826345539) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131403384971431) (lf 7822194193255813709854) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707800064226900869260) (lf 738675561106538518) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023669) (lf 7674737348549831868472) (lf 2023669) (lf 2023669))) (node (node (lf 99516339658901) (lf 774698305040252944) (lf 99516339658901) (lf 99516339658901)) (node (lf 1499191) (lf 786472) (lf 1499191) (lf 1499191)) (node (lf 53332287332425) (lf 1044943975603830854) (lf 53332287332425) (lf 53332287332425)) (lf 3309861))) (node (node (node (lf 1089541) (lf 3277173) (lf 1089541) (lf 1089541)) (node (lf 10478164998020038606868) (lf 95667712540696) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228243487) (lf 7527172400960118521908) (lf 4228243487) (lf 4228243487)) (node (lf 7852564517) (lf 134150351650836) (lf 7852564517) (lf 7852564517))) (node (node (lf 900803498022609028) (lf 117660831105064) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 7046766631) (lf 783712101364776988) (lf 7046766631) (lf 7046766631)) (node (lf 57730333810761) (lf 828747552714588168) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449976913) (lf 6789149506826970382372) (lf 7449976913) (lf 7449976913))) (node (node (lf 783713206178758790) (lf 8456503363) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362461201) (lf 10603724830) (lf 4362461201) (lf 4362461201)) (node (lf 114912656949392) (lf 13154345028) (lf 114912656949392) (lf 114912656949392)) (node (lf 3162371) (lf 9076897063737167347768) (lf 3162371) (lf 3162371))) (node (node (lf 30238650343447) (lf 98965710602256) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968418983) (lf 7379508371979579588652) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810587) (lf 76974940848136) (lf 1810587) (lf 1810587)) (lf 3359035))) (node (node (node (lf 11074117765) (lf 711647910458277904) (lf 11074117765) (lf 11074117765)) (node (lf 999903581552459926) (lf 10201071640) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 46734412161093) (lf 112162400469046) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986815079) (lf 747680007421476886) (lf 7986815079) (lf 7986815079))) (node (node (lf 24740957888517) (lf 13087653934) (lf 24740957888517) (lf 24740957888517)) (node (lf 3020251147) (lf 900805692213428252) (lf 3020251147) (lf 3020251147)) (node (lf 8560226109437932765320) (lf 882790748511567884) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13724904574675183108148) (lf 1044925280483475492) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 79724123619464) (lf 6420169578360718196752) (lf 79724123619464) (lf 79724123619464)) (node (lf 16308936883) (lf 900814488306286632) (lf 16308936883) (lf 16308936883)) (node (lf 134704470319301) (lf 891802896575283236) (lf 134704470319301) (lf 134704470319301)) (lf 3227913)) (node (node (lf 100615582834823) (lf 900799098767605776) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339772715033) (lf 963864884029161516) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810645) (lf 6125057697579801018376) (lf 1810645) (lf 1810645)) (lf 3342661))) (node (node (node (lf 4765048839) (lf 954870333587488792) (lf 4765048839) (lf 4765048839)) (node (lf 55528894275589) (lf 7896161310237346398232) (lf 55528894275589) (lf 55528894275589)) (node (lf 8412634141899923931268) (lf 14227767360) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781959) (lf 101166210285606) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552868493) (lf 100062001127478) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739125901) (lf 7896161312436369653788) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928820162573) (lf 936833944174329870) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443547829) (lf 8707755006783841157158) (lf 16443547829) (lf 16443547829))) (node (node (lf 46731190509587) (lf 7822131135164449013776) (lf 46731190509587) (lf 46731190509587)) (node (lf 101716973740197) (lf 900819985864507432) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426781003799) (lf 882806692436803640) (lf 65426781003799) (lf 65426781003799)) (lf 3424537)) (node (node (lf 31337759301653) (lf 7526974227183351070744) (lf 31337759301653) (lf 31337759301653)) (node (lf 1007679) (lf 819750793988456494) (lf 1007679) (lf 1007679)) (node (lf 12986944728738600517712) (lf 8560117987306438590472) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408215)))) (node (node (node (node (lf 1106053) (lf 3195235) (lf 1106053) (lf 1106053)) (node (lf 828746454143238280) (lf 83571339755544) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12685058205) (lf 117659421818926) (lf 12685058205) (lf 12685058205)) (node (lf 1892515) (lf 9002839847275296391180) (lf 1892515) (lf 1892515))) (node (node (lf 84122371432583) (lf 107212987940894) (lf 84122371432583) (lf 84122371432583)) (node (lf 127005338427527) (lf 954848888546983964) (lf 127005338427527) (lf 127005338427527)) (node (lf 48933703852103) (lf 117661971955796) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676941) (lf 127557308317776) (lf 15906676941) (lf 15906676941))) (node (node (lf 87420906365067) (lf 14228676692) (lf 87420906365067) (lf 87420906365067)) (node (lf 1071961176664260774) (lf 7527055295275178770462) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1712209) (lf 891797948437413910) (lf 1712209) (lf 1712209)) (node (lf 2007273) (lf 9002902921859335503928) (lf 2007273) (lf 2007273))) (node (node (lf 117110136316053) (lf 7822194185559232315408) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772698647) (lf 116556688949288) (lf 31339772698647) (lf 31339772698647)) (node (lf 12691792317210438467608) (lf 114359611883600) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3227943))) (node (node (node (lf 4630585349) (lf 3309943) (lf 4630585349) (lf 4630585349)) (node (lf 846763051944411276) (lf 810731500105793560) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819292319) (lf 116560312827956) (lf 12819292319) (lf 12819292319)) (node (lf 16443580645) (lf 747678907909849108) (lf 16443580645) (lf 16443580645))) (node (node (lf 5033287691) (lf 878300894926897196) (lf 5033287691) (lf 5033287691)) (node (lf 3825541157) (lf 7895990175650529263644) (lf 3825541157) (lf 3825541157)) (node (lf 114912455614661) (lf 85221278679048) (lf 114912455614661) (lf 114912455614661)) (node (lf 909393) (lf 9002758795676143108132) (lf 909393) (lf 909393))) (node (node (lf 44531361898509) (lf 6346364587667236257808) (lf 44531361898509) (lf 44531361898509)) (node (lf 3020234769) (lf 109961766567966) (lf 3020234769) (lf 3020234769)) (node (lf 14295916691) (lf 1269848) (lf 14295916691) (lf 14295916691)) (node (lf 3227907) (lf 1044942872669519940) (lf 3227907) (lf 3227907))) (node (node (lf 47830836371475) (lf 7527091316375616405520) (lf 47830836371475) (lf 47830836371475)) (node (lf 7010591510958326464662) (lf 7896017206044386557996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728715) (lf 78074452492296) (lf 1728715) (lf 1728715)) (lf 3350935))) (node (node (node (lf 13221798021) (lf 783715955024183312) (lf 13221798021) (lf 13221798021)) (node (lf 319523) (lf 83571339952152) (lf 319523) (lf 319523)) (node (lf 55531042021381) (lf 117659958689846) (lf 55531042021381) (lf 55531042021381)) (node (lf 7449927751) (lf 828744800714293270) (lf 7449927751) (lf 7449927751))) (node (node (lf 81000834017446539126980612) (lf 98960341893155) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15772000427) (lf 963856087936139292) (lf 15772000427) (lf 15772000427)) (node (lf 1663051) (lf 1044920335097200652) (lf 1663051) (lf 1663051)) (node (lf 16443662549) (lf 7674674288259443916838) (lf 16443662549) (lf 16443662549))) (node (node (lf 114358941237384) (lf 7526974222785304559632) (lf 114358941237384) (lf 114358941237384)) (node (lf 1482805) (lf 963864884028997672) (lf 1482805) (lf 1482805)) (node (lf 1098999269653364932) (lf 1098968479434702884) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3178765)) (node (node (lf 118208171532435) (lf 116557896908816) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953443865) (lf 7896107278036934131756) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810589) (lf 6789149491433807593480) (lf 1810589) (lf 1810589)) (lf 3260743))) (node (node (node (lf 13355786375) (lf 783712100156727324) (lf 13355786375) (lf 13355786375)) (node (lf 88255274414894044026257412) (lf 6346391615862070296604) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027664485213765386246) (lf 963886874261880896) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1908841) (lf 135251071254566) (lf 1908841) (lf 1908841))) (node (node (lf 112711552966797) (lf 548928) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062952877763674276) (lf 783713199668396062) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827885064449117683724) (lf 1107970730014720014) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 69826975260759) (lf 936839987864404006) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 29139004465157) (lf 810727101253877776) (lf 29139004465157) (lf 29139004465157)) (node (lf 101716973625493) (lf 112155286831144) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151126) (lf 1044936279022436408) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3473693)) (node (node (lf 48932092846103) (lf 6346391613663047041048) (lf 48932092846103) (lf 48932092846103)) (node (lf 1548459) (lf 7896026214343152943150) (lf 1548459) (lf 1548459)) (node (lf 1585320401323098192) (lf 9076626821371245559816) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3277145)))) (node (node (node (node (lf 1597573) (lf 3539301) (lf 1597573) (lf 1597573)) (node (lf 253979) (lf 7379472332187444281368) (lf 253979) (lf 253979)) (node (lf 1548445) (lf 963865986225324078) (lf 1548445) (lf 1548445)) (node (lf 8929278100447367282850) (lf 90169483231246) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110510650499205) (lf 95668450738216) (lf 110510650499205) (lf 110510650499205)) (node (lf 1035927981061849222) (lf 6715389547731715719196) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166964745) (lf 963886876946251860) (lf 48933166964745) (lf 48933166964745)) (node (lf 1957999) (lf 135253889826896) (lf 1957999) (lf 1957999))) (node (node (lf 96217938927759) (lf 1597536) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781505959233624260750) (lf 7527082316872943042590) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750395921) (lf 1071941933532561430) (lf 53331750395921) (lf 53331750395921)) (node (lf 135256306679992) (lf 9002947957855609290808) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 117110136283269) (lf 7379481334988652527632) (lf 117110136283269) (lf 117110136283269)) (node (lf 65424633159703) (lf 7379481350381815316524) (lf 65424633159703) (lf 65424633159703)) (node (lf 761883) (lf 127553751547992) (lf 761883) (lf 761883)) (lf 3309867))) (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (node (lf 8117414155484147122316) (lf 819738699360550936) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 581699) (lf 900819985864589366) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 9076626827968315326484) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476787339) (lf 963877534184423468) (lf 11476787339) (lf 11476787339)) (node (lf 57728185999397) (lf 7822230220953321111580) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912455614601) (lf 1107970729612066824) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986913395) (lf 828752497295687716) (lf 7986913395) (lf 7986913395))) (node (node (lf 1140957193) (lf 684626312492679184) (lf 1140957193) (lf 1140957193)) (node (lf 368657) (lf 116558836432926) (lf 368657) (lf 368657)) (node (lf 64327403610195) (lf 15973179502) (lf 64327403610195) (lf 64327403610195)) (node (lf 3318163) (lf 1044949469739286608) (lf 3318163) (lf 3318163))) (node (node (lf 84023517546404981246148614) (lf 900799095143661584) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651826838) (lf 100067101294636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 6124985639985762959368) (lf 1810525) (lf 1810525)) (lf 3506497))) (node (node (node (lf 1543577607) (lf 954870333050617872) (lf 1543577607) (lf 1543577607)) (node (lf 1368227) (lf 112160387203096) (lf 1368227) (lf 1368227)) (node (lf 117111747322053) (lf 963870384271835190) (lf 117111747322053) (lf 117111747322053)) (node (lf 6912794663) (lf 101166076067876) (lf 6912794663) (lf 6912794663))) (node (node (lf 95118293049483) (lf 963877534721294388) (lf 95118293049483) (lf 95118293049483)) (node (lf 8633859947400709554314) (lf 7896107269240841109532) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772262603) (lf 698139315632504846) (lf 15772262603) (lf 15772262603)) (node (lf 134706483601589) (lf 8781478932684030279718) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10134659219) (lf 711647908646338576) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 95661806960680) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002017000365523092) (lf 882796796832153638) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3211535)) (node (node (lf 118209782210711) (lf 5829873772398985314328) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639129) (lf 918828890439909420) (lf 12416639129) (lf 12416639129)) (node (lf 6510338079) (lf 8560036922513145774088) (lf 6510338079) (lf 6510338079)) (lf 3391821))) (node (node (node (lf 11208417415) (lf 13087506460) (lf 11208417415) (lf 11208417415)) (node (lf 810742502000967812) (lf 7379409283991684235292) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 118210990497927) (lf 117656200593472) (lf 118210990497927) (lf 118210990497927)) (node (lf 128108541542600) (lf 135252279214136) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7527046286980976582794) (lf 918844288233209928) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1062952877763625100) (lf 918821190502776862) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 121510062301381) (lf 747682760227078164) (lf 121510062301381) (lf 121510062301381)) (node (lf 13798700558169410289718) (lf 1098969576328855590) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 83418980840614172431630340) (lf 918813493921382416) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702859460757) (lf 918844280247222312) (lf 134702859460757) (lf 134702859460757)) (node (lf 1108007568553951382) (lf 107758045659163) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3408159)) (node (node (lf 48932092846089) (lf 86871619387416) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564827) (lf 11677466670) (lf 1564827) (lf 1564827)) (node (lf 942183) (lf 7674737322161552801800) (lf 942183) (lf 942183)) (lf 3391835))))) (node (node (node (node (node (lf 90117) (lf 3408225) (lf 90117) (lf 90117)) (node (lf 84122774184073) (lf 83567179005976) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575925) (lf 7822320302841473335342) (lf 4362575925) (lf 4362575925)) (node (lf 1892581) (lf 78074720927756) (lf 1892581) (lf 1892581))) (node (node (lf 22541666230281) (lf 810734798842003486) (lf 22541666230281) (lf 22541666230281)) (node (lf 1368103) (lf 711654511487467548) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 7896161336625625464904) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1071986469458493610) (lf 134153572876356) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 17043571204103) (lf 13691543628) (lf 17043571204103) (lf 17043571204103)) (node (lf 7449468943) (lf 774706001621647390) (lf 7449468943) (lf 7449468943)) (node (lf 130305886822541) (lf 1044920335634071572) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577650871) (lf 9076897053841562697766) (lf 16577650871) (lf 16577650871))) (node (node (lf 117108525670547) (lf 6420241635954756255760) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002839869819446395028) (lf 13690830888) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106603545) (lf 1107993270875504708) (lf 48934106603545) (lf 48934106603545)) (lf 3195173))) (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (node (lf 1269899) (lf 774702707247513624) (lf 1269899) (lf 1269899)) (node (lf 8523358271) (lf 954862082686713908) (lf 8523358271) (lf 8523358271)) (node (lf 7315693637) (lf 9002839848374808018958) (lf 7315693637) (lf 7315693637))) (node (node (lf 900799099506311300) (lf 1335336) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 57727112241189) (lf 7895981168451274506268) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745221) (lf 10402988040) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407344877742) (lf 135255768875116) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 783705509597364358) (lf 116556688949315) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 4362461225) (lf 819742002056183838) (lf 4362461225) (lf 4362461225)) (node (lf 14027423944) (lf 12349300792) (lf 14027423944) (lf 14027423944)) (node (lf 14093884496544902398014) (lf 1107986671322464312) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 7822230220957683957892) (lf 783705508455759888) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802102669479) (lf 783720901618548780) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827037) (lf 1108013062084804712) (lf 1827037) (lf 1827037)) (lf 3178809))) (node (node (node (lf 11074084997) (lf 3441023) (lf 11074084997) (lf 11074084997)) (node (lf 122606218043535) (lf 819738703521300504) (lf 122606218043535) (lf 122606218043535)) (node (lf 1663171) (lf 100064014368822) (lf 1663171) (lf 1663171)) (node (lf 9003074085041038983332) (lf 10067050518) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 24740957921293) (lf 900815587818102830) (lf 24740957921293) (lf 24740957921293)) (node (lf 57728185999369) (lf 7822239228152575868956) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035209) (lf 738675560435449868) (lf 128107132035209) (lf 128107132035209)) (node (lf 2007157) (lf 8560172045895129923620) (lf 2007157) (lf 2007157))) (node (node (lf 114908697059469) (lf 684626316653428752) (lf 114908697059469) (lf 114908697059469)) (node (lf 3691421747) (lf 783720896249823272) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632900) (lf 747687708499165220) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3547567) (lf 1071986461069115480) (lf 3547567) (lf 3547567))) (node (node (lf 87421443301511) (lf 7527172381168909221904) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339772813337) (lf 918828887084367916) (lf 31339772813337) (lf 31339772813337)) (node (lf 6241820701) (lf 114358336749576) (lf 6241820701) (lf 6241820701)) (lf 3227973))) (node (node (node (lf 4764852231) (lf 918817891968114712) (lf 4764852231) (lf 4764852231)) (node (lf 29140078338053) (lf 117657945423896) (lf 29140078338053) (lf 29140078338053)) (node (lf 117111747289221) (lf 13690830912) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577847527) (lf 127554355527716) (lf 16577847527) (lf 16577847527))) (node (node (lf 112709673787525) (lf 13087719478) (lf 112709673787525) (lf 112709673787525)) (node (lf 7315234829) (lf 116558702215196) (lf 7315234829) (lf 7315234829)) (node (lf 42336231399437) (lf 828747553117241358) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443547829) (lf 8781532975879558823974) (lf 16443547829) (lf 16443547829))) (node (node (lf 7748434236364146507923) (lf 7379409277394614468624) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93089501971846011145191444) (lf 963865983540641832) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426915254343) (lf 1071947981182058534) (lf 65426915254343) (lf 65426915254343)) (lf 3277077)) (node (node (lf 7896026205551422750854) (lf 6715317487938654404632) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1007677) (lf 954857687458938924) (lf 1007677) (lf 1007677)) (node (lf 14967029918) (lf 7231952413996934955016) (lf 14967029918) (lf 14967029918)) (lf 3391829)))) (node (node (node (node (lf 548871) (lf 3514795) (lf 548871) (lf 548871)) (node (lf 828746454143238280) (lf 954846689523728408) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4094074909) (lf 7822338317239982850094) (lf 4094074909) (lf 4094074909)) (node (lf 1925351) (lf 7305658327697637818380) (lf 1925351) (lf 1925351))) (node (node (lf 79791760605869319544422404) (lf 13087522846) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 88859811120682653817520134) (lf 85766202261532) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166964805) (lf 13691240524) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726093) (lf 127556637229126) (lf 15906726093) (lf 15906726093))) (node (node (lf 9961448974183116652550) (lf 954875284275494988) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131404458746023) (lf 7895981169550786134046) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707854109071898132620) (lf 747682760361295894) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023657) (lf 891813887195267128) (lf 2023657) (lf 2023657))) (node (node (lf 117108525703317) (lf 7379472327789397770256) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339772796967) (lf 1032232) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287332377) (lf 1071965573368102982) (lf 53332287332377) (lf 53332287332377)) (lf 3326245))) (node (node (node (lf 872488965) (lf 3309941) (lf 872488965) (lf 872488965)) (node (lf 10478164998020038606860) (lf 7822203197156533583896) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8523341871) (lf 7896107282434980642868) (lf 8523341871) (lf 8523341871)) (node (lf 6778560549) (lf 135249863294996) (lf 6778560549) (lf 6778560549))) (node (node (lf 1138699) (lf 13087260712) (lf 1138699) (lf 1138699)) (node (lf 31338833174537) (lf 7527055294175667142684) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933703852041) (lf 882790748243132424) (lf 48933703852041) (lf 48933703852041)) (node (lf 909421) (lf 7305658340891777351716) (lf 909421) (lf 909421))) (node (node (lf 1187857) (lf 5756068777307456864272) (lf 1187857) (lf 1187857)) (node (lf 532527) (lf 954849988058808350) (lf 532527) (lf 532527)) (node (lf 5839167571) (lf 13288824902) (lf 5839167571) (lf 5839167571)) (node (lf 3187075) (lf 891820484265033796) (lf 3187075) (lf 3187075))) (node (node (lf 47830836387863) (lf 7822230214356251344912) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015642742935) (lf 7527082324569524437036) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827027) (lf 6124949611188743929864) (lf 1827027) (lf 1827027)) (lf 3391803))) (node (node (node (lf 13221601413) (lf 89619861667856) (lf 13221601413) (lf 13221601413)) (node (lf 999903581552459918) (lf 954846689523925016) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 55531042086981) (lf 7822338321638029361206) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047274567) (lf 8781397859094644441110) (lf 7047274567) (lf 7047274567))) (node (node (lf 42333143932933) (lf 95665967710243) (lf 42333143932933) (lf 42333143932933)) (node (lf 90068884478223274941366282) (lf 918820090991345692) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044945627757707400) (lf 891797947766325260) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13724904574675183108148) (lf 9003056033251550101540) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 936828446616682632) (lf 6641530507245635469328) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12282388627) (lf 918828887084204072) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 90170356072484) (lf 117112149942421) (lf 117112149942421)) (lf 3260681)) (node (node (lf 118207768879239) (lf 112159850332176) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953542185) (lf 94566456229932) (lf 35737953542185) (lf 35737953542185)) (node (lf 14832803997) (lf 6789140484234552836104) (lf 14832803997) (lf 14832803997)) (lf 3162439))) (node (node (node (lf 9597689991) (lf 963877532842246168) (lf 9597689991) (lf 9597689991)) (node (lf 88253503491431971867082756) (lf 954846692342661144) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670170696942895236) (lf 14362001472) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781927) (lf 108862791794726) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293049477) (lf 107214598553654) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304812884133) (lf 954848891365916700) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551661581) (lf 85221681332238) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443416757) (lf 8781541983078813581350) (lf 16443416757) (lf 16443416757))) (node (node (lf 29139004497941) (lf 711647914417700880) (lf 29139004497941) (lf 29139004497941)) (node (lf 99517816152213) (lf 12214255656) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426780905495) (lf 891813891691561016) (lf 65426780905495) (lf 65426780905495)) (lf 3375389)) (node (node (lf 48929945346069) (lf 85772107743256) (lf 48929945346069) (lf 48929945346069)) (node (lf 94905178124558540946620442) (lf 7379517380278345973806) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1585320401457348696) (lf 8707691939896383438856) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3424599)))) (node (node (node (node (lf 1138821) (lf 3309923) (lf 1138821) (lf 1138821)) (node (lf 101165338640520) (lf 6641602569237720039448) (lf 101165338640520) (lf 101165338640520)) (node (lf 1548469) (lf 11677974574) (lf 1548469) (lf 1548469)) (node (lf 1990891) (lf 882782498684698636) (lf 1990891) (lf 1990891))) (node (node (lf 110510650499207) (lf 94560953106467) (lf 110510650499207) (lf 110510650499207)) (node (lf 819750800901554310) (lf 85770363011100) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729796874311) (lf 14228111444) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676909) (lf 129756331606096) (lf 15906676909) (lf 15906676909))) (node (node (lf 96216999387275) (lf 14362001475) (lf 96216999387275) (lf 96216999387275)) (node (lf 1071952929991475342) (lf 95668115193886) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750395977) (lf 936833944711200790) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007225) (lf 9076689898154307928120) (lf 2007225) (lf 2007225))) (node (node (lf 99516339626117) (lf 774698309201002512) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424767508519) (lf 117654187327528) (lf 65424767508519) (lf 65424767508519)) (node (lf 778333) (lf 1044949473161969744) (lf 778333) (lf 778333)) (lf 3309863))) (node (node (node (lf 1409392645) (lf 3342711) (lf 1409392645) (lf 1409392645)) (node (lf 990878240020267148) (lf 7527082313574408159256) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819226783) (lf 117659824472116) (lf 12819226783) (lf 12819226783)) (node (lf 15638241477) (lf 9076545763175022510100) (lf 15638241477) (lf 15638241477))) (node (node (lf 9597722763) (lf 94562295316515) (lf 9597722763) (lf 9597722763)) (node (lf 2751766537) (lf 783712105525526556) (lf 2751766537) (lf 2751766537)) (node (lf 128106595147973) (lf 1044920334828765192) (lf 128106595147973) (lf 128106595147973)) (node (lf 893033) (lf 9076545771971115532324) (lf 893033) (lf 893033))) (node (node (lf 1140973577) (lf 6420151563962208682000) (lf 1140973577) (lf 1140973577)) (node (lf 368681) (lf 900806795349000222) (lf 368681) (lf 368681)) (node (lf 16309215443) (lf 1007704) (lf 16309215443) (lf 16309215443)) (node (lf 3260675) (lf 1062957271447437380) (lf 3260675) (lf 3260675))) (node (node (lf 30238650327047) (lf 100065222246416) (lf 30238650327047) (lf 30238650327047)) (node (lf 9076653869361651925158) (lf 810742499382820908) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728667) (lf 6124958618387998687240) (lf 1728667) (lf 1728667)) (lf 3375425))) (node (node (node (lf 7231862348606289805445) (lf 878297594512916496) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 352291) (lf 109961363914776) (lf 352291) (lf 352291)) (node (lf 97926090784102505085681668) (lf 12214845494) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449927719) (lf 8781478923887937257494) (lf 7449927719) (lf 7449927719))) (node (node (lf 86321394720907) (lf 918833285130903604) (lf 86321394720907) (lf 86321394720907)) (node (lf 11745452171) (lf 85770363207708) (lf 11745452171) (lf 11745452171)) (node (lf 7181279307) (lf 1071941932861472780) (lf 7181279307) (lf 7181279307)) (node (lf 16443662517) (lf 828753596807315494) (lf 16443662517) (lf 16443662517))) (node (node (lf 114358941221000) (lf 85771570872336) (lf 114358941221000) (lf 114358941221000)) (node (lf 31339638579221) (lf 94566456066088) (lf 31339638579221) (lf 31339638579221)) (node (lf 990909030104334484) (lf 1098968477287219236) (lf 990909030104334484) (lf 990909030104334484)) (lf 3195149)) (node (node (lf 118209782145171) (lf 117657408552976) (lf 118209782145171) (lf 118209782145171)) (node (lf 11511025036863824265240) (lf 112161729380396) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1826911) (lf 7231871349203642138632) (lf 1826911) (lf 1826911)) (lf 3293511))) (node (node (node (lf 10134610055) (lf 783715955829489692) (lf 10134610055) (lf 10134610055)) (node (lf 99517413499013) (lf 6420178592157042720796) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736542807803314182) (lf 116554675683392) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13282128667113555558440) (lf 108863999754296) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 6346382602072256233604) (lf 1597504) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062944631225090188) (lf 819741997224230942) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939109294114947084) (lf 698140415546802196) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826975260727) (lf 9076734924254977064998) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 46731190509573) (lf 819734300642836496) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702591025317) (lf 524328) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116066455) (lf 1071957876786708536) (lf 135804116066455) (lf 135804116066455)) (lf 3490077)) (node (node (lf 31337759285257) (lf 6715326495137909162008) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548443) (lf 819750798149206062) (lf 1548443) (lf 1548443)) (node (lf 843877) (lf 7305793433487435923464) (lf 843877) (lf 843877)) (lf 3293529)))) (node (node (node (node (lf 1138823) (lf 3178857) (lf 1138823) (lf 1138823)) (node (lf 221203) (lf 7527046284777389129752) (lf 221203) (lf 221203)) (node (lf 1564735) (lf 819754096684089396) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 114358739402766) (lf 7315726437) (lf 7315726437))) (node (node (lf 110511187370117) (lf 100059182333987) (lf 110511187370117) (lf 110511187370117)) (node (lf 8486322024707295297670) (lf 774704902110019612) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259986953) (lf 698134917183275016) (lf 57729259986953) (lf 57729259986953)) (node (lf 8523735147) (lf 15570108504) (lf 8523735147) (lf 8523735147))) (node (node (lf 96217938911371) (lf 1032259) (lf 96217938911371) (lf 96217938911371)) (node (lf 3154485289) (lf 98966650126366) (lf 3154485289) (lf 3154485289)) (node (lf 6510223433) (lf 1098963531296833558) (lf 6510223433) (lf 6510223433)) (node (lf 1040507) (lf 9076734934150581715000) (lf 1040507) (lf 1040507))) (node (node (lf 6641530511650192507012) (lf 7527055287578597376016) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93694038668630720082395158) (lf 7527055302971760164908) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778323) (lf 130849266401307) (lf 778323) (lf 778323)) (lf 3391797))) (node (node (node (lf 4630683653) (lf 3416479) (lf 4630683653) (lf 4630683653)) (node (lf 1302559) (lf 7527091320773662916632) (lf 1302559) (lf 1302559)) (node (lf 614467) (lf 918834384642506806) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 936830092259754004) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624270987) (lf 878301994572759086) (lf 13624270987) (lf 13624270987)) (node (lf 57727112224777) (lf 810733703289798684) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 698136016963354636) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577896691) (lf 9002839860469435924516) (lf 16577896691) (lf 16577896691))) (node (node (lf 44531361882121) (lf 7379382255796850196496) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362412049) (lf 117658348077086) (lf 4362412049) (lf 4362412049)) (node (lf 64327403610181) (lf 16375832692) (lf 64327403610181) (lf 64327403610181)) (node (lf 3326211) (lf 1062963868517204048) (lf 3326211) (lf 3326211))) (node (node (lf 84023517546408279781031942) (lf 918813493921579024) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653868811560468630) (lf 7822239236948668891180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321749) (lf 6789068426640514777096) (lf 6510321749) (lf 6510321749)) (lf 3522881))) (node (node (node (lf 2617319431) (lf 963877532305375248) (lf 2617319431) (lf 2617319431)) (node (lf 1400995) (lf 7822338305145354944536) (lf 1400995) (lf 1400995)) (node (lf 125907840344261) (lf 13422362688) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040927463) (lf 107763145932836) (lf 16040927463) (lf 16040927463))) (node (node (lf 112710479093899) (lf 107214464335924) (lf 112710479093899) (lf 112710479093899)) (node (lf 1417261) (lf 900805695837372444) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 698140415144149006) (lf 13758980235) (lf 13758980235)) (node (lf 2007269) (lf 9002839861568947552294) (lf 2007269) (lf 2007269))) (node (node (lf 12013707411) (lf 6346391609265000529936) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864357) (lf 900815587817930792) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269653250196) (lf 891803996086911014) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3244303)) (node (node (lf 118209782145159) (lf 702645107438092312) (lf 118209782145159) (lf 118209782145159)) (node (lf 12416622745) (lf 116559775957036) (lf 12416622745) (lf 12416622745)) (node (lf 8523604055) (lf 8707610875103090622472) (lf 8523604055) (lf 8523604055)) (lf 3440973))) (node (node (node (lf 13355901063) (lf 954870333855924252) (lf 13355901063) (lf 13355901063)) (node (lf 1026919682631049378) (lf 7526983236581629083676) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 127007083520135) (lf 112163608428616) (lf 127007083520135) (lf 127007083520135)) (node (lf 1925227) (lf 108864805060676) (lf 1925227) (lf 1925227))) (node (node (lf 7527046286980775231620) (lf 13423370312) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1433647) (lf 10603528222) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 882790749048438804) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577880279) (lf 1107976775717814310) (lf 16577880279) (lf 16577880279))) (node (node (lf 86321931657363) (lf 9664004112) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702322458773) (lf 13422362664) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108003719927611542) (lf 107762542116932) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3440927)) (node (node (lf 10330428896601853558792) (lf 7822131139562495524888) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1466539) (lf 954858784151830574) (lf 1466539) (lf 1466539)) (node (lf 843843) (lf 891787498916200456) (lf 843843) (lf 843843)) (lf 3490139))))) (node (node (node (node (node (lf 548869) (lf 3440993) (lf 548869) (lf 548869)) (node (lf 101715094462613) (lf 900803493189976088) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362575917) (lf 7896107279136445759534) (lf 4362575917) (lf 4362575917)) (node (lf 1925349) (lf 90169349013516) (lf 1925349) (lf 1925349))) (node (node (lf 79790579942186610048679940) (lf 900806791725080606) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 30239724216359) (lf 774704900767809564) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035945575395639430) (lf 954873080621727816) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941613) (lf 135253084520516) (lf 1941613) (lf 1941613))) (node (node (lf 25840603766799) (lf 13690830915) (lf 25840603766799) (lf 25840603766799)) (node (lf 61026049777679) (lf 7527046288075924013086) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132676) (lf 1071941933398343700) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 135805189939383) (lf 7305793459875714990136) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 117110136283283) (lf 6641602564839673528336) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857884217955877012) (lf 954875276826345512) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348809) (lf 936857584546742342) (lf 53332287348809) (lf 53332287348809)) (lf 3227941))) (node (node (node (lf 1597587) (lf 3178869) (lf 1597587) (lf 1597587)) (node (lf 1286173) (lf 783709902341521432) (lf 1286173) (lf 1286173)) (node (lf 4228309023) (lf 963869282075672628) (lf 4228309023) (lf 4228309023)) (node (lf 7315693605) (lf 936826793724870670) (lf 7315693605) (lf 7315693605))) (node (node (lf 900803497552822404) (lf 1597480) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3825541159) (lf 774704906270769180) (lf 3825541159) (lf 3825541159)) (node (lf 48933166948361) (lf 738675560167014408) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040935598) (lf 135255903092846) (lf 16040935598) (lf 16040935598))) (node (node (lf 783713206245908618) (lf 116561319805012) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3154452497) (lf 900806791725056030) (lf 3154452497) (lf 3154452497)) (node (lf 14027423888) (lf 13153894427) (lf 14027423888) (lf 14027423888)) (node (lf 14093884496544365527102) (lf 9003083065844430651448) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 7822230220957885309060) (lf 810727102059282448) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135802102669463) (lf 6715425585324827770924) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810643) (lf 1099009161364930670) (lf 1810643) (lf 1810643)) (lf 3211577))) (node (node (node (lf 13221568645) (lf 3506559) (lf 13221568645) (lf 13221568645)) (node (lf 855771350710796430) (lf 900803493190172696) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1728707) (lf 109963377180726) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 135249997512726) (lf 1892455) (lf 1892455))) (node (node (lf 42333143965709) (lf 918829992434565166) (lf 42333143965709) (lf 42333143965709)) (node (lf 1400875) (lf 7896026204447548293148) (lf 1400875) (lf 1400875)) (node (lf 1044949476249747652) (lf 747682759690207244) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1675403390463279156) (lf 891802892078989348) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 114908697059465) (lf 5829873768000938803216) (lf 114908697059465) (lf 114908697059465)) (node (lf 12282405043) (lf 810742494416699432) (lf 12282405043) (lf 12282405043)) (node (lf 102762089264516544363790356) (lf 828752501791981604) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3178761)) (node (node (lf 100615985504407) (lf 109960827043856) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953558569) (lf 11543248940) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241755165) (lf 127552476479496) (lf 6241755165) (lf 6241755165)) (lf 3260741))) (node (node (node (lf 2617434119) (lf 10201096216) (lf 2617434119) (lf 2617434119)) (node (lf 55528894341157) (lf 10201333784) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172896167502018) (lf 954875276826345536) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911047) (lf 134151425392676) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293082253) (lf 954863182198366262) (lf 95118293082253) (lf 95118293082253)) (node (lf 59926403915789) (lf 117658213859356) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162629) (lf 882790748645785614) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443416757) (lf 7674737338654227218470) (lf 16443416757) (lf 16443416757))) (node (node (lf 1220629) (lf 7526983229984559317008) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337380) (lf 95665967710248) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106488855) (lf 1098969578946330662) (lf 48934106488855) (lf 48934106488855)) (lf 3162391)) (node (node (lf 1253401) (lf 702645109048705048) (lf 1253401) (lf 1253401)) (node (lf 516147) (lf 963864886713696300) (lf 516147) (lf 516147)) (node (lf 53332555800657) (lf 7674674271766769500168) (lf 53332555800657) (lf 53332555800657)) (lf 3424597)))) (node (node (node (node (lf 548883) (lf 3539297) (lf 548883) (lf 548883)) (node (lf 84122707067016) (lf 963853888912687128) (lf 84122707067016) (lf 84122707067016)) (node (lf 4094009373) (lf 7896125293534955274286) (lf 4094009373) (lf 4094009373)) (node (lf 1990887) (lf 7305739392490930634764) (lf 1990887) (lf 1990887))) (node (node (lf 79791760605869320014209030) (lf 954849988058832926) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 100617059360903) (lf 918820090991149084) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259987013) (lf 7896161338824648720460) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726061) (lf 135253218738246) (lf 15906726061) (lf 15906726061))) (node (node (lf 9961448981879765196810) (lf 112156629106755) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 131403384938639) (lf 774706005782396958) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854107422429315212) (lf 828747553654112278) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023609) (lf 8707755016679445807160) (lf 2023609) (lf 2023609))) (node (node (lf 99516071190661) (lf 7527046280379342618640) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424767508531) (lf 963886874261880872) (lf 65424767508531) (lf 65424767508531)) (node (lf 53332287234073) (lf 1098987171132375110) (lf 53332287234073) (lf 53332287234073)) (lf 3162407))) (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (node (lf 85837127663780156267462668) (lf 7895990173451506008088) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8523341855) (lf 112162266251316) (lf 8523341855) (lf 8523341855)) (node (lf 107598678076773038304034852) (lf 6125057704176870785044) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 1006739467) (lf 783720904101576748) (lf 1006739467) (lf 1006739467)) (node (lf 57728185999399) (lf 95667980976156) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874249) (lf 891797947497889800) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944145) (lf 747687704002871332) (lf 7449944145) (lf 7449944145))) (node (node (lf 9346855575561) (lf 5829855753602429288464) (lf 9346855575561) (lf 9346855575561)) (node (lf 385041) (lf 963857187447767070) (lf 385041) (lf 385041)) (node (lf 14430150867) (lf 13959913552) (lf 14430150867) (lf 14430150867)) (node (lf 3195139) (lf 8560181070686570725444) (lf 3195139) (lf 3195139))) (node (node (lf 47832447000599) (lf 819734301314039824) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505322663) (lf 98967589650476) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827019) (lf 7674476113383164837896) (lf 1827019) (lf 1827019)) (lf 3506491))) (node (node (node (lf 11074183301) (lf 107212047712272) (lf 11074183301) (lf 11074183301)) (node (lf 8191210140077751713934) (lf 963853888912883736) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 46734412128261) (lf 918834387998048310) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047274535) (lf 9076545764274534137878) (lf 7047274535) (lf 7047274535))) (node (node (lf 42334217805837) (lf 819754092724666420) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745468587) (lf 10469507100) (lf 11745468587) (lf 11745468587)) (node (lf 1044949476249747592) (lf 936833944040112140) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1675403389523623988) (lf 7231952430489609371686) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 936828446616682632) (lf 6715317483540607893520) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16308953267) (lf 11543085096) (lf 16308953267) (lf 16308953267)) (node (lf 121510330671253) (lf 1044925283906158628) (lf 121510330671253) (lf 121510330671253)) (lf 3293449)) (node (node (lf 118209782161559) (lf 7822338300747308433424) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953542169) (lf 7527172396562072010796) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810637) (lf 738665111585325064) (lf 1810637) (lf 1810637)) (lf 3211591))) (node (node (node (lf 10134560903) (lf 107212585287704) (lf 10134560903) (lf 10134560903)) (node (lf 88255274378863047984037892) (lf 963853891597418520) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172895966150788) (lf 786496) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15503777959) (lf 114360350015526) (lf 15503777959) (lf 15503777959))) (node (node (lf 112710479093893) (lf 112163272884288) (lf 112710479093893) (lf 112710479093893)) (node (lf 130303739076749) (lf 963856090620674076) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947140) (lf 1044920335231418382) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 134705544077493) (lf 9002902911963730853926) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 46731190542357) (lf 774698303698042896) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322573461) (lf 963870381587218472) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038939215151174) (lf 936849887965347896) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3391773)) (node (node (lf 31337759301641) (lf 7895909108658213191704) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564861) (lf 100067235512366) (lf 1564861) (lf 1564861)) (node (lf 1585320401457348688) (lf 8781478916191355863048) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3490135)))) (node (node (node (node (lf 1204357) (lf 3342691) (lf 1204357) (lf 1204357)) (node (lf 101165338624136) (lf 6715389545532692463640) (lf 101165338624136) (lf 101165338624136)) (node (lf 12684992669) (lf 7896161322331974303790) (lf 12684992669) (lf 12684992669)) (node (lf 1925315) (lf 936825694213242892) (lf 1925315) (lf 1925315))) (node (node (lf 110511187370119) (lf 94568939094056) (lf 110511187370119) (lf 110511187370119)) (node (lf 1035927981531652258) (lf 6420241642551826022428) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535120453641) (lf 14362083414) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906480301) (lf 130855843250256) (lf 15906480301) (lf 15906480301))) (node (node (lf 87420906365063) (lf 14362894422) (lf 87420906365063) (lf 87420906365063)) (node (lf 1071961176664260750) (lf 7822203200455068467230) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5436448841) (lf 85222218203158) (lf 5436448841) (lf 5436448841)) (node (lf 16443580601) (lf 936849883469054008) (lf 16443580601) (lf 16443580601))) (node (node (lf 117108525670533) (lf 6715398548333900709904) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424767508503) (lf 6715398563727063498796) (lf 65424767508503) (lf 65424767508503)) (node (lf 761939) (lf 1071971070926241872) (lf 761939) (lf 761939)) (lf 3326247))) (node (node (node (lf 2483134469) (lf 3449251) (lf 2483134469) (lf 2483134469)) (node (lf 990895282651873428) (lf 98966247473176) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1441187619047702584) (lf 12080627764) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241445) (lf 7231952420594004721684) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476770955) (lf 13087637548) (lf 11476770955) (lf 11476770955)) (node (lf 7046766629) (lf 7527082315773431414812) (lf 7046766629) (lf 7046766629)) (node (lf 110514274869385) (lf 1071941932593037320) (lf 110514274869385) (lf 110514274869385)) (node (lf 893009) (lf 7231952429390097743908) (lf 893009) (lf 893009))) (node (node (lf 44531361898505) (lf 6641512492847125954576) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362444817) (lf 112160789856286) (lf 4362444817) (lf 4362444817)) (node (lf 14430134419) (lf 15570526312) (lf 14430134419) (lf 14430134419)) (node (lf 3285391) (lf 936857580050448454) (lf 3285391) (lf 3285391))) (node (node (lf 47830836371463) (lf 7822239221555506102288) (lf 47830836371463) (lf 47830836371463)) (node (lf 9076653869361651925142) (lf 819749694476828716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1663131) (lf 639585919782993928) (lf 1663131) (lf 1663131)) (lf 3408193))) (node (node (node (lf 1105927) (lf 9664225296) (lf 1105927) (lf 1105927)) (node (lf 417827) (lf 7822320290746845429784) (lf 417827) (lf 417827)) (node (lf 97926681079912863791333380) (lf 7896161326730020814902) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798663) (lf 9076626829067826954262) (lf 7986798663) (lf 7986798663))) (node (node (lf 95117487743115) (lf 12080144436) (lf 95117487743115) (lf 95117487743115)) (node (lf 15772016811) (lf 7527172387765978988572) (lf 15772016811) (lf 15772016811)) (node (lf 5167996939) (lf 1098963530625744908) (lf 5167996939) (lf 5167996939)) (node (lf 16443662549) (lf 8560118003799113007142) (lf 16443662549) (lf 16443662549))) (node (node (lf 1543675923) (lf 7822122127965194256400) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864371) (lf 810743593928343592) (lf 64325255864371) (lf 64325255864371)) (node (lf 1098999269653364884) (lf 1107975678689460260) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3244301)) (node (node (lf 100615985488007) (lf 9664708624) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107974297) (lf 7822338316140471222316) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510338135) (lf 7674593206973476683784) (lf 6510338135) (lf 6510338135)) (lf 3342663))) (node (node (node (lf 11208351879) (lf 918841536836894748) (lf 11208351879) (lf 11208351879)) (node (lf 125906229502117) (lf 6715326497336932417564) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 116556688949312) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257865) (lf 114361557975096) (lf 15638257865) (lf 15638257865))) (node (node (lf 7526974222789667537028) (lf 116553870213155) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1062952877763674252) (lf 86865713889310) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100344827939109294114897932) (lf 10403086356) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69826975162455) (lf 1062940778773020710) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 46732801187861) (lf 79169132494864) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025301) (lf 116553870213160) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108007568553951430) (lf 891820488761327684) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3522845)) (node (node (lf 48929945329673) (lf 711652308303462424) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564851) (lf 900815587818078254) (lf 1564851) (lf 1564851)) (node (lf 942181) (lf 882780299661443080) (lf 942181) (lf 942181)) (lf 3342681)))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 1204359) (lf 1204359)) (node (lf 1286299) (lf 94568200896536) (lf 1286299) (lf 1286299)) (node (lf 4362592311) (lf 900818886352961588) (lf 4362592311) (lf 4362592311)) (node (lf 7852597349) (lf 135249460641806) (lf 7852597349) (lf 7852597349))) (node (node (lf 110511187435657) (lf 109962102112296) (lf 110511187435657) (lf 110511187435657)) (node (lf 2751782949) (lf 7527046286976412385308) (lf 2751782949) (lf 2751782949)) (node (lf 48933703852101) (lf 698136016694919176) (lf 48933703852101) (lf 48933703852101)) (node (lf 8523735143) (lf 15972810840) (lf 8523735143) (lf 8523735143))) (node (node (lf 96217938911367) (lf 1597566) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362461229) (lf 819741997895434270) (lf 4362461229) (lf 4362461229)) (node (lf 53331750363153) (lf 1107970730551590934) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007277) (lf 1062950674377670712) (lf 2007277) (lf 2007277))) (node (node (lf 7822122132367603810436) (lf 95667175669776) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93696104730989123407855638) (lf 95669054717996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778315) (lf 130852286480472) (lf 778315) (lf 778315)) (lf 3424565))) (node (node (node (lf 4630814725) (lf 3359103) (lf 4630814725) (lf 4630814725)) (node (lf 10551960965571011592206) (lf 100065759117336) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 680003) (lf 12214337590) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 90170020102166) (lf 16443547845) (lf 16443547845))) (node (node (lf 7453250302387237781643) (lf 95661806960675) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3825541129) (lf 819740898383806492) (lf 3825541129) (lf 3825541129)) (node (lf 128107132035269) (lf 698139315498287116) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443662515) (lf 9076626836764408348708) (lf 16443662515) (lf 16443662515))) (node (node (lf 5435957261) (lf 7526956208386795044880) (lf 5435957261) (lf 5435957261)) (node (lf 532521) (lf 10604232734) (lf 532521) (lf 532521)) (node (lf 48933972254741) (lf 16509747227) (lf 48933972254741) (lf 48933972254741)) (node (lf 3350935) (lf 1098992666073038928) (lf 3350935) (lf 3350935))) (node (node (lf 87421443301523) (lf 9664200720) (lf 87421443301523) (lf 87421443301523)) (node (lf 1515577) (lf 7896026213243641315372) (lf 1515577) (lf 1515577)) (node (lf 6510321741) (lf 90169080578056) (lf 6510321741) (lf 6510321741)) (lf 3547567))) (node (node (node (lf 4764803079) (lf 79173293203472) (lf 4764803079) (lf 4764803079)) (node (lf 1466531) (lf 7896125281440327368728) (lf 1466531) (lf 1466531)) (node (lf 112713432342661) (lf 954873077803057216) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577798375) (lf 108862657576996) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552835723) (lf 100059853537315) (lf 112711552835723) (lf 112711552835723)) (node (lf 3020251149) (lf 112160655638556) (lf 3020251149) (lf 3020251149)) (node (lf 15772246155) (lf 10403037198) (lf 15772246155) (lf 15772246155)) (node (lf 2007253) (lf 9076626837863919976486) (lf 2007253) (lf 2007253))) (node (node (lf 14161191059) (lf 6420178585559972954128) (lf 14161191059) (lf 14161191059)) (node (lf 64325255864341) (lf 918829986595848232) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 936839992360697894) (lf 1761367) (lf 1761367)) (lf 3293455)) (node (node (lf 6715326495144419672198) (lf 6346382606463792283672) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717040857240) (lf 117659287601196) (lf 101717040857240) (lf 101717040857240)) (node (lf 6376054815) (lf 8781397851398063046664) (lf 6376054815) (lf 6376054815)) (lf 3457357))) (node (node (node (lf 13356032135) (lf 963877533110681628) (lf 13356032135) (lf 13356032135)) (node (lf 1026915284114751620) (lf 86871887822876) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127008023044231) (lf 918844283602698312) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040960235) (lf 114362363281476) (lf 16040960235) (lf 16040960235))) (node (node (lf 7527046286980976582788) (lf 954873085252239432) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 7449468971) (lf 86869874638878) (lf 7449468971) (lf 7449468971)) (node (lf 114912724033677) (lf 891797948303196180) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577880247) (lf 9003056034351061729318) (lf 16577880247) (lf 16577880247))) (node (node (lf 99516071190675) (lf 954842291477217296) (lf 99516071190675) (lf 99516071190675)) (node (lf 6936804533563976614036) (lf 954873077803057192) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568553853078) (lf 1044942876092203076) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3490079)) (node (node (lf 10330573011789929414664) (lf 7895918115857467949080) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1466523) (lf 963865983540789294) (lf 1466523) (lf 1466523)) (node (lf 843811) (lf 936823495189987336) (lf 843811) (lf 843811)) (lf 3539291))))) (node (node (node (node (node (lf 90119) (lf 3473761) (lf 90119) (lf 90119)) (node (lf 101715094462601) (lf 918817891967893528) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362575901) (lf 900815591442022446) (lf 4362575901) (lf 4362575901)) (node (lf 1990885) (lf 114358605185036) (lf 1990885) (lf 1990885))) (node (node (lf 79791760533807327459983364) (lf 918821190502998046) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88858040197222780681601030) (lf 783712100156768284) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646665) (lf 116561923440716) (lf 1646665) (lf 1646665)) (node (lf 7315693645) (lf 114362497499206) (lf 7315693645) (lf 7315693645))) (node (node (lf 25840603750411) (lf 13691805772) (lf 25840603750411) (lf 25840603750411)) (node (lf 96218744414351) (lf 94568603549726) (lf 96218744414351) (lf 96218744414351)) (node (lf 8117504253868195217548) (lf 10403102742) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1112522164304265398) (lf 882806687940509752) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 86321931657349) (lf 6715389541134645952528) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857885867424645268) (lf 963882476215304232) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348761) (lf 108862053744710) (lf 53332287348761) (lf 53332287348761)) (lf 3260709))) (node (node (node (lf 7158066364012550996100) (lf 3195253) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10478164980977407000588) (lf 7527055291976643887128) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8523341879) (lf 98964502741044) (lf 8523341879) (lf 8523341879)) (node (lf 7852564549) (lf 107762072190996) (lf 7852564549) (lf 7852564549))) (node (node (lf 900803498022609030) (lf 116561319460904) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 2751782921) (lf 6715398554930970476572) (lf 2751782921) (lf 2751782921)) (node (lf 57729259970569) (lf 747682759421771784) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040902830) (lf 135256305746036) (lf 16040902830) (lf 16040902830))) (node (node (lf 783713206245908614) (lf 117660831432790) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 385065) (lf 918821190502973470) (lf 385065) (lf 385065)) (node (lf 14027391120) (lf 13154607172) (lf 14027391120) (lf 14027391120)) (node (lf 115457101795695841518534718) (lf 9076870042139403075640) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1237015) (lf 7527082309176361648144) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 810742495222071340) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810635) (lf 1108016360619688046) (lf 1810635) (lf 1810635)) (lf 3277113))) (node (node (node (lf 10000375941) (lf 3539327) (lf 10000375941) (lf 10000375941)) (node (lf 999886538786652302) (lf 918817891968090136) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1613893) (lf 7896107283534492270646) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 7674593214670058078230) (lf 7449944167) (lf 7449944167))) (node (node (lf 42334217707533) (lf 11678277678) (lf 42334217707533) (lf 42334217707533)) (node (lf 3154485291) (lf 819740902544556060) (lf 3154485291) (lf 3154485291)) (node (lf 936859236700815496) (lf 828747552983023628) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1675403390463148084) (lf 8560181053094384680996) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 114908697043081) (lf 702640709391581200) (lf 114908697043081) (lf 114908697043081)) (node (lf 12148170899) (lf 94562295316520) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632852) (lf 882795697320525860) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3211529)) (node (node (lf 118208171548823) (lf 7822320286348798918672) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953558553) (lf 954857684640202796) (lf 35737953558553) (lf 35737953558553)) (node (lf 14832804045) (lf 135249057988616) (lf 14832804045) (lf 14832804045)) (lf 3293509))) (node (node (node (lf 4764917767) (lf 13087473688) (lf 4764917767) (lf 4764917767)) (node (lf 55528357404677) (lf 10201579544) (lf 55528357404677) (lf 55528357404677)) (node (lf 7822338331541218279556) (lf 112158642372672) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911015) (lf 135250937036836) (lf 16040911015) (lf 16040911015))) (node (node (lf 112710479126669) (lf 954870335600754742) (lf 112710479126669) (lf 112710479126669)) (node (lf 130303739125925) (lf 10470015004) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388872717) (lf 891797947900542990) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443547861) (lf 891803991590617126) (lf 16443547861) (lf 16443547861))) (node (node (lf 29139004465171) (lf 86871082516496) (lf 29139004465171) (lf 29139004465171)) (node (lf 93091568025198314593337364) (lf 12080021544) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254295) (lf 1107976778201088038) (lf 65426915254295) (lf 65426915254295)) (lf 3326231)) (node (node (lf 13745439023113) (lf 7379400274593406222360) (lf 13745439023113) (lf 13745439023113)) (node (lf 516123) (lf 98967723868206) (lf 516123) (lf 516123)) (node (lf 12986944728738600517712) (lf 828737104132898824) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359063)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162467) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101165338640532) (lf 83569326489624) (lf 101165338640532) (lf 101165338640532)) (node (lf 12685058221) (lf 116559910174766) (lf 12685058221) (lf 12685058221)) (node (lf 1892547) (lf 7674674273965792755724) (lf 1892547) (lf 1892547))) (node (node (lf 79791760605869320014209028) (lf 86867861594142) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 127005875364007) (lf 10469310492) (lf 127005875364007) (lf 127005875364007)) (node (lf 40136939708425) (lf 954875279644983372) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307900154029) (lf 13959364688) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9961448981879765196806) (lf 14227767363) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 855780147877691534) (lf 783713200876404766) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8707854109071898083468) (lf 882790749182656534) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577798329) (lf 8781541992974418231352) (lf 16577798329) (lf 16577798329))) (node (node (lf 117108257235077) (lf 94567664025616) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638441930791) (lf 116554675683368) (lf 34638441930791) (lf 34638441930791)) (node (lf 12691760790363645214744) (lf 1107994370387132486) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3211559))) (node (node (node (lf 2483101701) (lf 3277175) (lf 2483101701) (lf 2483101701)) (node (lf 103914386137229) (lf 783709906502271000) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819292335) (lf 918833288486420532) (lf 12819292335) (lf 12819292335)) (node (lf 15906709733) (lf 6789149498030877360148) (lf 15906709733) (lf 15906709733))) (node (node (lf 2885804043) (lf 810742494416699427) (lf 2885804043) (lf 2885804043)) (node (lf 57727112241161) (lf 7822203199355556839452) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333745161) (lf 936833943771676680) (lf 57730333745161) (lf 57730333745161)) (node (lf 909417) (lf 8781397866791225835556) (lf 909417) (lf 909417))) (node (node (lf 1140973581) (lf 684626310882066448) (lf 1140973581) (lf 1140973581)) (node (lf 4362444841) (lf 86869874835486) (lf 4362444841) (lf 4362444841)) (node (lf 16309199059) (lf 720923) (lf 16309199059) (lf 16309199059)) (node (lf 3219847) (lf 936856480538820676) (lf 3219847) (lf 3219847))) (node (node (lf 30238650327059) (lf 7379517363785671557136) (lf 30238650327059) (lf 30238650327059)) (node (lf 135801968320663) (lf 7822230229749414133804) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826971) (lf 9076428662987640897544) (lf 1826971) (lf 1826971)) (lf 3522875))) (node (node (node (lf 13221666949) (lf 783705503086960656) (lf 13221666949) (lf 13221666949)) (node (lf 303139) (lf 83569326686232) (lf 303139) (lf 303139)) (node (lf 55530505150469) (lf 116560447045686) (lf 55530505150469) (lf 55530505150469)) (node (lf 7986864231) (lf 7674674279463350894614) (lf 7986864231) (lf 7986864231))) (node (node (lf 81000833945388945089052676) (lf 878301994975412276) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11611234443) (lf 954848888547180572) (lf 11611234443) (lf 11611234443)) (node (lf 1044949476249731208) (lf 85221547114508) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2007283) (lf 7305739406784581795878) (lf 2007283) (lf 2007283))) (node (node (lf 114358941237388) (lf 702640711002193936) (lf 114358941237388) (lf 114358941237388)) (node (lf 8929043885775664726162) (lf 954857684640038952) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704470204565) (lf 1071946881670430756) (lf 134704470204565) (lf 134704470204565)) (lf 3326217)) (node (node (lf 100615985488019) (lf 918813497277120528) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339638497305) (lf 109962706092076) (lf 31339638497305) (lf 31339638497305)) (node (lf 14832738461) (lf 9002749773083725561864) (lf 14832738461) (lf 14832738461)) (lf 3227975))) (node (node (node (lf 11208302727) (lf 89620666974236) (lf 11208302727) (lf 11208302727)) (node (lf 88255274414891845003001860) (lf 711654505716105244) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 1032256) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 127554489745446) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552835717) (lf 524323) (lf 112711552835717) (lf 112711552835717)) (node (lf 846771849111306380) (lf 774706000279437342) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344237589254090412032012) (lf 1071941932995690510) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2023543) (lf 9076689888258703278118) (lf 2023543) (lf 2023543))) (node (node (lf 46732801155093) (lf 783705503087001616) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916265447589) (lf 100064014286888) (lf 103916265447589) (lf 103916265447589)) (node (lf 103366625961301253300994070) (lf 101165472350264) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3440925)) (node (node (lf 48929945346057) (lf 702645113209454616) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548467) (lf 7822239238048180518958) (lf 1548467) (lf 1548467)) (node (lf 1585320401457315920) (lf 9002839845076273135624) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3211609)))) (node (node (node (node (lf 1335429) (lf 3457381) (lf 1335429) (lf 1335429)) (node (lf 237595) (lf 774702703086764056) (lf 237595) (lf 237595)) (node (lf 1548461) (lf 954858786970566702) (lf 1548461) (lf 1548461)) (node (lf 1925283) (lf 1062926485121859596) (lf 1925283) (lf 1925283))) (node (node (lf 84122371432581) (lf 107213926793256) (lf 84122371432581) (lf 84122371432581)) (node (lf 1035923583015338118) (lf 6641602571436743295004) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333745223) (lf 14362329174) (lf 57730333745223) (lf 57730333745223)) (node (lf 1067481769849749676) (lf 134154378182736) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 96216999387271) (lf 786499) (lf 96216999387271) (lf 96216999387271)) (node (lf 1071961176664227982) (lf 783713205037154334) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510223437) (lf 1044920335768289302) (lf 6510223437) (lf 6510223437)) (node (lf 1908921) (lf 8560226100085774745656) (lf 1908921) (lf 1908921))) (node (node (lf 117110136348821) (lf 783705504295010320) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424633258007) (lf 783720897457799212) (lf 65424633258007) (lf 65424633258007)) (node (lf 761931) (lf 1098992668690514000) (lf 761931) (lf 761931)) (lf 3195179))) (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (node (lf 990895282651873420) (lf 810731504266543128) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 565315) (lf 963869284760207412) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 828743701202665492) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624254603) (lf 954870334929666092) (lf 13624254603) (lf 13624254603)) (node (lf 31338833158153) (lf 98966515908636) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107132035271) (lf 1098963530357309448) (lf 128107132035271) (lf 128107132035271)) (node (lf 860241) (lf 7305739405685070168100) (lf 860241) (lf 860241))) (node (node (lf 5435957263) (lf 6715299469142098378768) (lf 5435957263) (lf 5435957263)) (node (lf 532525) (lf 918821193858514974) (lf 532525) (lf 532525)) (node (lf 1744981) (lf 15838961772) (lf 1744981) (lf 1744981)) (node (lf 3293443) (lf 1044943972181147718) (lf 3293443) (lf 3293443))) (node (node (lf 47832447049751) (lf 819734305474789392) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 7527091331768779194412) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999920077649821850) (lf 8559928836122088685576) (lf 999920077649821850) (lf 999920077649821850)) (lf 3440961))) (node (node (node (lf 1006706695) (lf 13087408144) (lf 1006706695) (lf 1006706695)) (node (lf 1351843) (lf 900803496814116888) (lf 1351843) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 954863185017077814) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798631) (lf 91270471270436) (lf 7986798631) (lf 7986798631))) (node (node (lf 112709673787531) (lf 954870335466537012) (lf 112709673787531) (lf 112709673787531)) (node (lf 15771984011) (lf 109961632350236) (lf 15771984011) (lf 15771984011)) (node (lf 12175328511995280900106) (lf 1107970729880502284) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16443662517) (lf 8707691956389057855526) (lf 16443662517) (lf 16443662517))) (node (node (lf 82814444134824463330082835) (lf 702640715162943504) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64324987412501) (lf 819750793317302312) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098995421161226388) (lf 828753601303609382) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3162383)) (node (node (lf 118208171532423) (lf 954842294296150032) (lf 118208171532423) (lf 118208171532423)) (node (lf 12416639157) (lf 7896125292435443646508) (lf 12416639157) (lf 12416639157)) (node (lf 8523620447) (lf 747672310840082440) (lf 8523620447) (lf 8523620447)) (lf 3195211))) (node (node (node (lf 13355835527) (lf 10469531676) (lf 13355835527) (lf 13355835527)) (node (lf 125906229436549) (lf 711654507326717980) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023060679) (lf 117654187327552) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241481) (lf 12348751928) (lf 15638241481) (lf 15638241481))) (node (node (lf 7527046280383705464964) (lf 918844280247222307) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 900806791724859422) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886871749) (lf 738675560972320788) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826975031351) (lf 1071947978161979430) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 46732801122309) (lf 900799095143464976) (lf 46732801122309) (lf 46732801122309)) (node (lf 103915996881045) (lf 117653516058664) (lf 103915996881045) (lf 103915996881045)) (node (lf 999917328870719638) (lf 936856485035114564) (lf 999917328870719638) (lf 999917328870719638)) (lf 3359007)) (node (node (lf 48932092846101) (lf 7526983234382605828120) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564843) (lf 918829986595995694) (lf 1564843) (lf 1564843)) (node (lf 827427) (lf 8560172030501967134728) (lf 827427) (lf 827427)) (lf 3359067)))) (node (node (node (node (lf 1335431) (lf 3309929) (lf 1335431) (lf 1335431)) (node (lf 1302683) (lf 7822194189957278826520) (lf 1302683) (lf 1302683)) (node (lf 4362592303) (lf 918833285130879028) (lf 4362592303) (lf 4362592303)) (node (lf 7047258181) (lf 6125057700878335901710) (lf 7047258181) (lf 7047258181))) (node (node (lf 684626317392527492) (lf 112161125400616) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 31338833174565) (lf 94568469331996) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874309) (lf 698139315229851656) (lf 57729796874309) (lf 57729796874309)) (node (lf 8523735087) (lf 16509747288) (lf 8523735087) (lf 8523735087))) (node (node (lf 6420178585566483398790) (lf 963886881576763476) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3154485265) (lf 7822239229252087496734) (lf 3154485265) (lf 3154485265)) (node (lf 6510223377) (lf 11007123492) (lf 6510223377) (lf 6510223377)) (node (lf 1941725) (lf 1071957873766629432) (lf 1941725) (lf 1941725))) (node (node (lf 7822230220957885309074) (lf 7822203192758487072784) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101717107957927) (lf 7822203208151649861676) (lf 101717107957927) (lf 101717107957927)) (node (lf 680011) (lf 134150821412952) (lf 680011) (lf 680011)) (lf 3359031))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (node (lf 10551960982613777399830) (lf 7822239225953552613400) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1614019) (lf 954863182198341686) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 108861718052886) (lf 16443547813) (lf 16443547813))) (node (node (lf 1155085) (lf 900815587817930787) (lf 1155085) (lf 1155085)) (node (lf 7046897705) (lf 7527091322972686172188) (lf 7046897705) (lf 7046897705)) (node (lf 114912455598217) (lf 698140415009931276) (lf 114912455598217) (lf 114912455598217)) (node (lf 16309182643) (lf 7305793448880598712356) (lf 16309182643) (lf 16309182643))) (node (node (lf 5435957257) (lf 83572547584016) (lf 5435957257) (lf 5435957257)) (node (lf 532497) (lf 954849990877544478) (lf 532497) (lf 532497)) (node (lf 64327403610133) (lf 16510050422) (lf 64327403610133) (lf 64327403610133)) (node (lf 3449251) (lf 1062977062656868440) (lf 3449251) (lf 3449251))) (node (node (lf 100615582834835) (lf 954842291477413904) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953558581) (lf 819749698637578284) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321693) (lf 91268592222216) (lf 6510321693) (lf 6510321693)) (lf 3178821))) (node (node (node (lf 1543626759) (lf 783709901133471768) (lf 1543626759) (lf 1543626759)) (node (lf 1351717) (lf 918817895323631640) (lf 1351717) (lf 1351717)) (node (lf 117111478853765) (lf 963880277192015936) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257863) (lf 114360215797796) (lf 15638257863) (lf 15638257863))) (node (node (lf 86321394720901) (lf 918834384642531382) (lf 86321394720901) (lf 86321394720901)) (node (lf 3020201997) (lf 7822338307344378200092) (lf 3020201997) (lf 3020201997)) (node (lf 1679437) (lf 738675560569667598) (lf 1679437) (lf 1679437)) (node (lf 2007221) (lf 7305793449980110340134) (lf 2007221) (lf 2007221))) (node (node (lf 12013723795) (lf 6715326490739862650896) (lf 12013723795) (lf 12013723795)) (node (lf 64325524299797) (lf 11677319208) (lf 64325524299797) (lf 64325524299797)) (node (lf 48934106587207) (lf 91269867700262) (lf 48934106587207) (lf 48934106587207)) (lf 3490067)) (node (node (lf 7895918115861830975622) (lf 6420169582758764707864) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 499763) (lf 11543756844) (lf 499763) (lf 499763)) (node (lf 8523603999) (lf 9002758780282980319240) (lf 8523603999) (lf 8523603999)) (lf 3490125))) (node (node (node (lf 7305658333200028598407) (lf 107212853723164) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1026919682161262724) (lf 7822131141761518780444) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 963880284776317062) (lf 117661166649416) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906726091) (lf 13154058308) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171471) (lf 963880277192015939) (lf 1171471) (lf 1171471)) (node (lf 3154436111) (lf 6420241643651337650206) (lf 3154436111) (lf 3154436111)) (node (lf 130306155323533) (lf 936833944576983060) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577781975) (lf 9003083055948826001446) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108257235091) (lf 963849490866176016) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424759972) (lf 963880277192015912) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798001593970114710) (lf 1071964473856475204) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3522847)) (node (node (lf 10330573028832560988180) (lf 711652312464211992) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1400987) (lf 95665967857710) (lf 1400987) (lf 1400987)) (node (lf 942147) (lf 1044909887320686600) (lf 942147) (lf 942147)) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p29916 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x417e12882a720bd1d9e3d88766a11f18bc046508d8e9e1ec43ea8471887211c23e0c43703ee1f02418c4410cbe12ec24047f584b23e323f9c703076d156e10180a48aaf155c2d2855a8f8314f401d858f0fde1fcc41c87ff0f8220c422b85f50df106e60aa853d0372163c3b387b10fe9422e02080a4a1131c0c2bd446b887e11aa843c473210b042c3ad87cea107172c11950818b6216b42ba4765807614f40aa845703721efc41b8764a0ff17dc2f98391051541d621f804b20e941c602e9071011541f61ba819ea0f7183c3088026a0f30bec091505988720e64826906520b21f4a83bc4410c5e012c25990758a0611a2408c65108e50eb602e905c87530ea41d684008f8f12cc33c473990722044300408f8e721f1a046c67d0d2d00060468001011d41ce1d18298a0e31d3c3d887d5202941be33e86a29f8f08147e3506d8cb61a8a835c2d50801401e80387c0a0d308bc0d15067806215f2832c2510cb20a2a831c6611fa1418612c8298a0bf0bfc144505d887219542b18474a0b7207c33950598ffe1e4a82bc74f0f621f5423950558ce63fdc40d505386020a222bec4370c4e14ec22b457b8af616ac2be477f80fa1dfa828c52d0af1413e29e84568f1b10fc3c6504187324102826c6550ad611d2825d03300ba412640f874d81160ee63ff874c876f0edc1fa83b8a08f00fc0a09028a0830944820482d8f221d6e416875aa08b005400881dca087094415582892016022a820c64d00ca0a2a1c3c07709010e0e1c383ef070540fe10c871b0bae10b4391877d047d3e3603e8f8ca07b071c2f08578a077062c2e58554a073095c0248278a06f05640cd50358046036c7ac50338c9619ca818c641050140be2a585b6853710c4219829aa05b10bc1d842e582b2077a136c24f006a0b94136502b82b20682814c0b301ed409e12c866b0535409642387af87d61ef43d75023873a210c3d0c8350f4108de10e8236a04302cc07a501f8446087407a501d8a5e1b02413c839104d406e0598120a033096c1678026a0070174801501785f61a8a80ac65908e710e42395013887201a423a46cb8c5209c43658787105320844145011868a1002807c3f307fe0bba806c2590cce1862805c6a50e890a5e333806f052d36be09e813f1b5d402604487838f06401e41c8746a00b1a9440d5003887211cc800c0890f971f2c41b87449fff147c4bd47e5906a1f927fec8030bd53fee203843488ab10dc22a4ff98f023fde41b87ca9feb3fd4737829d1cc53fd615a82a91cad3fce2d485b50a0d3fc6127826c9fdf0c3c3514fed886e187c24f84549fd71d543c24fe98c3e128c33940fd82b2067207cc0f9002603f2407c431101d3f9e2e384590a0d3f9610c8425035208fa7f1c6e70daa186227ac80910161ee2124c21f049113c6278859709e906962e486dd0e41067e0cf8015034902a612b80430c7e0dcc13f40a7815200440534fe180da029a7efc04f08cd3f76011801d0bc20482397c7470e5b003c397872c890b01ec2424fdb8bda1c947c2c83d10011da641a87688ae7002c0008f84890b11042b9866909093f6631a86789faf18841364fd584b20a5a7e8c2591fa13f4e12c866d052d3f461d082989f9f09643308296817302e4183811e9f9b0d342004fcb8dca1c627e4c34507651fc602781a08e6b1cd43f8858e9f8f05640f047a790421e9a149c25905253f1621f825700a2009a7c1c5370b1d20ae2598fb8801300240008f828ec320e43b047398e7220aa677ccef0b6d3f0e7de881c9f83190402884689f7f1ffc3e34f8382f23e0c2c74fbd90721e0a7ddc4b71f73197c7d94fb782b610023c5c04d06f6068239ec73d0f1502f611180bc9f0b163c7c284569f6b20843f8447f888211fa7d9c44109013ea6332866d06213e7e12c8f9e8eff11047d447438efe17b43a1880c9f3f0a64330866d09951dde7cf87769f631a6418a4faf900217b27d6c63b0d2d3eae33e86a09f5319b42404fa78cd60a627d2c25905353e8e0ac81dc9f43105411a4f9f907e20027cec1950306009a7cdc17f031e009a11ac5cb04693e662e385529f2f11042424f95888219b42424f9384b219b414d4f918f861d5641687548ec720843b14f839f061d827c7c8390f813e3633682988fcf20fc3f347ed8eda200a3f5c80b0fd91cfe39f87ea9ef708747bd4f8b8f8e1ffc3c44f898b9a14327c3c58f1f0b1f047c1c8390fdd3d262e78f489f031e7441a876e9ef717447bd4f7f8f8220e440e4f7d843e088c0904f7b883208da7bcc2cd06213dde30686130d413dd630186050d413dce0cc84630ab53dc61dd8f6f87f60c627b6c0ed046d3dae12d825d08013da616682f49ecf105c34a87209eaf10747ab4f658f6a1db641d876c8f3720ec3cd4f63888611142db4f61868a3d7e166840f08013d7619b833f13153d6e20881891e8d3d6611b8233082206827abc34307393d560c88214901f087c0e282488f1b18f423546a78f021a9641b878c824f1a9430586a6824b049400d81268f771d0c3dd472b8e56203c3004f5382b2009a125c21f04953d4629685549e9f1ecc7a6c83f0eed1df6422880b0ef920f641f883c9e9720f441f87b29e9308740788415046d1d063a08772846b08740c582349e8f087411a4f45842e16fc20382288be308642ec8421047d17be2f885930bdd) (ReplayFast.packedGroup 6 0x1f1603390a285d31ae42be86f90fee1f1216cc2d91c3102d61748681016939962f587971005397603188110606421272dc34506f932561a6901c821f0b5430c410d821e001c08642d985b2398232ac54f08d90ebe181899c85b30b6409b8e5e85b30ebc7328e5d08de397c16c8447098a195472d856319291956037866120c20e247ea82fb090e195472dc70b1ccd1956031865520ba158c3e687cf0fa23e3c3ad87f702161be400185f50a2e115216cc2d9075e396c2608e6285b31adc72f40b5816a0b62732ce191cae397c09b8e5d075e121c87284c11cb63984031901505fe1f3c3ad810b00061f347c7857d1d8a0a9472c87151cc943961d784871cba3b141548e629f23188c056803705c603447c884549cbb0ebc72e8e5f0d6e398a871c53d08a50f761a883dc9cbb12ec72e50e18eda3d1286fc3f1046d4376156897aa1b70dd42a850d982b60eea86bc7bf21ab3fdc80a50558c9611cc30f9054a1a7206c81950d19f1e20747f450cf8c3a19ca7b9c0371ee543363138456a19706b423a4af7940a2dfc0d58af6a18f0bfc14450bb87da0eea398c73102154286022863308d1426e2198244a0ff10c4122505f868e058a82ccc11036e2fb2826c06f01451cc63ad87309c7b171c2a985b10a0d20ee1ec83b6875f410c41d83af18fe397473085651c79412e2a7878ca08701c423f4f5980e220e241dc83b00e23d6241dc83b10723d667ac8e5e9077397c82180711075410e72f847f10753dc626d80bc9d8f35242db4ebf885e3dc241fc4e708a90ebe75f806d075e00540f081df086220fc01f804520853b0e31786789d7f20fc1d7803f1d86397a41fc06d1d7e20e41d78045107e397a75fcec700da0ebc00a81e103be10c472f8045007e3afc821ce5f0496168c2d6850718f6396c2738e049d8f397c1d78045007e3afc761c097138a38640988e049d7f01b423f8ec31d8e127c75f43af80da0ebc05282071cb13fb603082ff0c9a0a221d7ce5f00da11fc7308f591cba31fc2b18e6716f60ebc7ebc2a51cad3dce2738fec9d87124c2448ec286f30de42a84ec580c63b121cfc39f20293db631c84689eb339842488e5c9eaf034c0134ec5a02a196417f839e905b042c4168288907720ec76284931d910e7e3ea839f051120fe41f8ec509123b0241fc49d09223afa41dc4a909223b1a241c66d090520e632f84828ecb07ac3b241b983d606e241bc05b208520d624d904a8d97093c365482f843a3d62411c43f218d208624b909a9033015c85048178cb619e240ac05b20bd204e032907e901701a482c4809887241323ffc24f1fad1ff62e38f728453085c1144241843209023fdc5cf1ed909c6127827084d7093c135426f849e09ba115c217045508b610b822c844f085c1134453886e114a3fcc3bf1ead08fe10c823e847b086411e428784a20a1a23ac43908e90a2612882888e4f1c6c39347238e361c8a392c71b0e491ef625190ba8eeb1ef43ba479990161e620abc80b02ad1f7e40588088f63202c3ef473b8f621cea3a7c7b10e9d1cde3ff87368fa71ffc3e9475d8ffe1d723ebc8230fad1f7641187dc8f3b20d43ce479790761e5a3afc83b0ebd1f6641d87d88f5720fc3d5479f907e1e7a3fbc821105d135e41c84d68e6720e4399475390721d4a394c8370e5118b640c862c8faf205c3164601902a18023d6c8130c0116863fe85a08f571fdc2d047998ff616823cbc7f90b41135e3eb84d687d71eb41f5475f8f560faa165c79905951cce3cb82ca82af1d7c0ab400f8e66003a398c731001d1ca6394800e8e6f1cdc007473b8e76003a841c21d210520460318810a0cb01a483243ad89320eb21c3c441070d0a6e12c829aa063095c818426d8c4a09b280ac06920293f7e21f8fde9fa301e47e850c98cc23f6205cc0750171058e110816285b3096c16c429584b20a52118c21d046108ce10e82328473087411c428184ae0a0213fc25704fd09ee12b827a84fb095c13e4467887e119a236c43f08d9120e2208482869f09741a7427984ae09e2123c21f048d093610f824c848b087c1224469887e11a2232c43f08c90ebe03c83aea0c701e48314f9380fa3e4a7e0c43f1f813d9e2e68f669c3f018c0348e1ea18f13f423450c587f60fdc1d950c3861a049a860c1bd004d3f8608880269eff128c7bf42f9840e3f82145c64d04a23e9c14542f385e60fc417c50bf896a3eca827c4a3209d42f6056810aa17700ec82750b980e241d63328fb29ec318e483a4773885e3d8214cc77307d6202c3d6429780de096414b866706120c2c14c50b786a206823cac8030bd10e7e3d8879485330a641cf84009eff00ec7f48f7f209d42d603780a49f4f401433943af84b20ebc7d350b384b20e8c3358294a06b173c81a507384b241ca2a1c5432163200c3f1c83b0fc542be1a88178a09f10dc30f904ea14710e485150ad80fa3e52817c15d0b6d15362a6902e88af10dc22b50ab84a20a2a854c64b08e5429e09680889f1b09647c650a5805a07d404550a38aca11d2829c25120a53e361d08f8ca143193482f40b7816e16da84fc0771f2d427609c8088a137187481950738cd641ca84cd0070115422e104908aa12f402c04250958cbe121c7d950938b8e1552240c65f088201c42404fdb8bae3f6a848c6270a821b223abc8370ead1ea641f87a907d5)) (q (ReplayFast.packedGroup 6 0x2632922d2451a6d49f61eb9060a4f701640f38084a4f302b409780d0a4ef34ac2468d34a48b49143598d34a4eb121c25691831b1149ce3c483b9230d49c69388d850956361a938c49509323642937c45524db401c044526b8c6619e2934c223043e0c3409452678e2235427c8c4eb1f2141161d09044a4cb088410f81e503e6079c6a28d0907420772931c5d9243149860278cf6a4bf496c0a452478446087c923525da4ba0c0c17f8d62a4bb16d42d785a90b6633841808ceea4b7088c10f8128a4b3356417f8ce4a4a708841119252a4af088c10f81291efa0bec0959136a4ab402c044525384fa095c3048026a4a3108421a524fa4961304926d24d053a0acc653524d9a860a9c652524ba4960ad41548d42a497353414e8d60a49305147be5247828a047a922c5a907e6490e3888720a483088c10f8001233a04ac0908cba847b06ac11e47358ac61cd482e427b86e609ea91fc0cd045548f631c86370aa11ede2f0870303b215e21cdc41d073610d43d087b6a477096c12c830ea47316fc8e151078332441a91bcf7b008e47f291ac1d103ae009a907c5d70e36085c2df87968dd30dec90746d78dae1ba430c5233886217840ec8248a46317542eb8c78a45f133c263865f1f2d48b621881c5048948ae2f081c7048d48a62f081c70491489e21881d5048948962df921524471fb42f552218b7e485490fc7ed0bd9487631e904b08d603b411c521b8b6216b42bc52198482485e3bb85eaa42b1034061822aa427175c2ec8b2ea3fb17448fe521183120e0a907c63f050148362e88f5a89c3167c2708544862f148c0a84313862e0fdc189520b8316420a8f8c41123e148260c58552a40f431418852058396084a901c7bb0b4148064218722a3ff039c7bd51fd88323d1a8fdc0e7046547e63358294a3ef14d40b151f58d3e47ce21685df0e4947c60c48230a3df18ec13e4fa3874201e47d14fb181fe3ec21efc3df073547b603c8292a3d718ec13d51e989e616742f351e78c7e18ec39051e5883208d28f1c70d0af547860b28544a3bf0a3481647eb88461c8a2b8c7eb0ae1035607080d4a3bb1a7c39240d581aa009a8edc3450701476631c846aa3af01d418a51d5907a1c928e9c53102c5474631d827ea39f14b42bb51cd81ca3dea8e5c1910701472603a8026a38f0dc4026827ea367053c0a982ef00d646ca8e2c0e905e91c9e38d86f706861c9a8e1c16b045147062968550a37f167427951bd832e3d1a393d0250e4d46ee37b8722a37310242e080cd02ea08b28dbc119062946d67ba8816a367010c05247eb8fd621128d8c44709d946be0728236a35b15448d5c04f1ed909e60268278a353069c37783b4a34f18d413d47cb80b6126432c808b0f9611d28d2c62b224d0b9610182e49f0f07dc29e803b1f0e115a8d1c635008609f28d0c2b1224d467e7ac84bb039a02927acc4bb1eb1467602b81330109466e0f991250f0600028ccc03d22823e2c2be4f5380e63d4a8cbc6590511465689381392011464e1dc8000a323056c1a74fa580ea3e928c7c15d033546360178139201245928c5cfa5061a0764094518983f2461e09c8000a30b04ac801518380ee41d28c0c65b1fb1426601881f9213215f28bfc15312f143362a090cca2fb19343395069808e41a40d18f6b1ead45ee056828722f304240d7872ca2ef1d143528818a2eb00b42529108a2e7012413e51718c7e09ea135c35904d51f1e31987c6a2bb19048ae516f856618a41b0808522db1e0c137514b809a452a851c62b214545ae35e834ea0d3011c8345169809a18fc1bd827e8fd31fa42b651678266400a8b2c621224d458e320805108d945860159002a2bf00c404550a78056015c853515d80a211aa82dc3b920b5456e2588822a2b318ac88451578c5611547f884df05b640a28aac633097a208a8a9c0512201412e027904a9047012c41151518062400a8a7c629224d44c63199130a0a7194c829514d85be03428a5c63506e209fa8a4c07d1055451e3298814a2830d6c8a0514589be450e3158454a26b197c89a51418c5209ba41fc62b107d44fe328802b0276400a89ec4d90d0544ee32f8678a2730d141da51038a7a440a89bc08920160a2289ac4b7070d44ce03c9100a26312cc234512f805604b4896c05710221f2c043512b8ea20342894c4891d892de62738b789fc301ac0a080b31fc1449e01a82df1fe1449601d912386b209ba032c065072242aa890c63f04fd443e01e848d221e09ba878d0f11039447e1a2842f076944762d18578a237180c13e511981d2142288bc1c102c5445603682070149444e021806f2201444615490c7200a3fa2887cfbd103a40ca886c03d0c5644241ac910b8f921cf413751098a7a115a883c6e50aad4416101809ea20718ac7f88f8b08ad4406330863521ff41847ea827f0ee609f287ec64104fd43ee320827ca1f31f142b287358e6a1f4287bc06d040e027a87ac04304f143ce02280a2a1e33ef413750ef80e212ec05150ed80e220c2875c0450982028a874c3bd041d2db61de83b707222db2873c4b901454396035809ea1c7062485bc4110b9e3d1a851c03d08ae09bc29b90b68a1f193415782888a1314242d3850e873f19640348301073d41e601d90e29fc3196403486a520f20a227d2c30d0cce3e9270cc1591fc20b923fbc4310769) (ReplayFast.packedGroup 6 0xffc94883f9062a088c11083f3033e0bbc7e2872b04ae4914317821d0b5216cc69d8fd524ba23240138273009a154c7cf82a700b62a1c5aa808916c21d140ba86a51a0a451c66c4f9f998a358c6ad8d6519c1232692e88c89a7712dc33c4d01844608841f983ff033e0bbc7e292450c5e121c89d929c87470fcc1ff819f05de4a441fc83a3090e43243c2c31124b51cae015803119910e8e89a822304420fcc1ff819f05de3f149488d271a563304018805d02721cac1d187cd0faa3e3c3a78089057a348c38a914b1a0234ea1d1cd39226a34ac3288221043e0e8c2ae81df1a0e1594698472ba26a34ac02e822304423f14693803107fe0fe410f81e5010e1d1c7c78129062243247cf8d3107b2419c10a91691a7519ee29e8734833f49148d3867b1f4a4a4492291a70cf6067c395862f07fe0fe43c2928306211e16948925f24b61e12395c5210e563dfc1ff83f9062a1e163c28fcf24b91e164c1833312dd067e38b92a7248a469c33d819f0f0a46aa0cfd2a70f0a067a680d0cd20ce34020cfd2450b520fcc9538223044218bc34b86150c2e009c01491a70cf608741fe85b300a60dfc8008551033e0794243929f1986351c6a58d51230e401c833529f9f4a4a7a800d245234e088c110862f0d2e185430b8027005219ec3859001029214a294fc4b7253e4a843a38fbd228236048d28cd4a54f1c7492252a58ca2400a950c089000201740fc8d86a53f46ac6638d6b1ad2351402e862b232946ae15982bd1a89400689a929d20023d745e08339137140060958d3f1a56400469851a78c5e16a42d984fb097a46ac94084648cf74a4464d867b24893fae7f580d0a3430c547ea472b8a423df233dccab196a18bc1ff83f90b5216cc33d872b194e0c4418091a104f6452c65b8c9f0ab215045cf833316c1468638e878587e60ff48d39253009a0e02395c3f307fa19848d3925320c21b7c02683d7070119ee65a8ca5254219ec365c2b1253d19ee3178ca523421e1426f86970cf618ac16f824f006e10dc1f983fd234a1e049538ca90e3a4a9465b837f0e560d6c32886cb195a112425b8ba8a54f16bc2d990731fa232e465085791962159c5a852a58e3a32dc35c92a38e1632e2950cca505be32d41ff83f9194e0c4492683011685468665286450cc2197c653924d195a0c0403491a50d4e0a223c2c62b0f0a468494fc71719511e1631582df006e1e143c487551f7e49e422a8c9d226a32b42458cb0a53b4a7424c848f1af54a766ba84a51b0d4a6e017802b19851ba602686e8a523001c9488d34a003017480083ac90b715741d1485990b6160442c52918cb64a3e7d59244a483196c3504007a48a0ffc11083f30446001c920928f25223f141778646a523121c83a9291252f12bc2538d7aa52332b42468caaa51f001c9478caf095232c2947c007095e12b46c85241800e490425786af1b3949063578cb4a3171abc6bf4007800e34c28c4c05719d545963578d8aa0fb3324323c6390c8d40de17d925a9fd3192c8014fc3827e04e46664fa5827233027bfc133027232ea6d3c1531ef93596056812f1cb919263318faa890b0ad48b2437588ba009a003c22104460dd40038c9b19563f1465282b522ca1abc7de8cb5103a088c1108fc5194a0ad431090330d6e32b42428cae800f349c160924507fe08841f9821d04463f141778007198618840178649103a207c7de83b904de49041a881e503de07d465f8cbd0cd3013c81b4649844608847e28cc30c421abc81986b719a6332c6668485896241d2003c6390582192424280068c93088c1108fc50c721abc35b8d4f1cbe191e27d808c890b18848b28fc3251d001e09c802b05820b7c8b2918d0d5e1e143c4800700ba016c3aa83b901a2137c34b84850cfa362a1bac3752489121624286650cd2369a1d1c05d08e90dd632482c106ea1d1c1dc8f8f103e4a5c7f443758c920b04323861f06ea3e3c40e86af1fd24a3c81986450c9a35942428ccb1b16363c6ad90a707463e9467344858b5e16cc1118f97090a359c2bc8da719ae462c8538cf0890b12147d58cd3252234626b2cfab1ae50dd616080310c3e1ef422b857d0a6e348c1ba8139230e02240f28f7f00b608746b2907d19f13dfe7bf8375843a32f466a8375033e0794102808b00b232fa7bfc21d043e04e48c3808903ca07bc02e8f7f1f46067c1ba8d1a9eff33f47c68cf28c93191c64d8ca9006e3dfc15a82a9194a329c32487bd0afa327c8b48cb68c9341cc65c86490b5e16cc3df8ff70d5e32d43338fd1194215e43e28f9719593dfe7bf86490c9a32e48398ca69eff00dc30f8221043a19cc7bf881d193e3e3c7de84570afa469429b8cb7194a0dd402681a28c8f187c110821d057e191c3398f7f103a207c7c78fbd07724a6464d8c9f006e469422b857d194a14dc65b804d06f6068a323c2bf0c8a191c94d87471f56462294dcf8f252d4a6601881f9230e49028c4ccb52312334a94bc6470c8a4a5c7d58cb4a52f419c38e8fab1b494a5633e900ca1b7088410e85a90b66067486d819aa52718e4945529183de461a947c6490ce54a3613982eea51713ec234528780ba0adc943528985564a1e0fc808aa0f70884111907aa50b0ffc1fc8223043e196c330831102512e162a9853d17094a0e3308678a5031b742aa5273a4e609b293fc13d09ce))) (q (q (ReplayFast.packedGroup 6 0x3060cf87c724e2067c7e180070f8e0e8c11082230182332c1ba82a70566331413d8cc286eb0174110822306ea330c7e2872b199202243a38f8f08a50dd602e92450c5e00bc04487470e8a3e3c7fb914319921ac4669867d1072405466240c1833e03042fb82b307e60ffc12f82ef0442088c44a8b4b112e2d241ba8ff28bef0304015819f1f86001c3e383a3248a16d41ff822107e616bc2d485b3044623e41778ec700ba2b5415e924d235617dc12c906320e61f54684857f1aaa1d3c2b5808711722f5c932802724c23fca56ac05d00563f0c317913f0112353c3a2867d211e3fdc64f48f98b6a067c2d4822304423f1428387c7044608847e28809898e31ea13dcfc5098e4322060c02b033e491400387c7074618bc2da82210b52088c16d82df11f21d1c3a28f8f1fee03042fb8fc50a0e423c11182211f8a1ac46bf88f71ae6433413d8da48bef16d42d785a90b663b1c6a2805d1852418c8398d0910123552060c8f90e8a3fdc3a382df05b600ac0cf8fc3248a001c3e383a30c5e0af456a80c1227e17dc6a7867d211e327e7f98839185340546a14839887e0ff42d98d3b201917de89f8f8f05b600ac2da82210b52088c7e28507211e35fc229c83908a903067c782df05b616d4110821d0b52088c6a48fc50a0e35d421b84550bee189c6c686e919fa2a34060845295ab0af40cf8fc30f8e16d411085a9044601746a48fc50a0e45fa47cc2df05b6067c7e180070f8e0e8c47c805d00b601646ad8d491a22494c831804d1ad633f415e81f3000123e6015819f1f860ccc04448f79a9e35cc8a58d04874716d4110821d0b52088c10f8cd11966364c6c4802b1f86125421c805d193e30a416f8d4d04ae3f1428384c91afa2b5447b88f90182009c0268d0308a61d1c0448087054e0af40f281e71ac20e8c6b844539f1e1cb40b48452985333446598d931b123f0c64f805d092a00ac2da8221043a16a41118ca71a9a095c7e28507099235f456a8bcd11f2009c02682731a0630a40b58175010e401c2294ca7993e017424a802b0446087c159913f011246546d087470be61d4c93c8ced24ae04a41868d60993f017424a802b0442088c2738d7d1f8a35341598c15a32a20e62f990028f8f001c69a87c7248a20e431784410cfa40341fe85b30fea1bf45c2c6cf0d812d5612c8d0090731f1c0cf85af0b6620ac5aa8f8d20e615e4917883896ab42545aa4b5d96ba35ec2508d9096bb12942558d7696ab2d544158223044211043e38259004e00a45ae8cc71992333c15e92990e8e3e3c2be871119a92d765aa882b0446088422087c704b2009c014819f16ba35dc6b68d91057a4a643a38f8f0afa1c446cb4b5d96aa20ac111822108821f1c12c802716ba1ac46bf4b5d96ba1ac46ce4b5d89ce00a43588d73057a4a643a38f8f107e41e46a7804d1a092d5641587c7196a32ac65882230442110412c802700521c2c38887f51f2a32e465b83890aba193c17447c796aa4254800819f182a32bc64d84410b6a08842d485b304461f1c12b8fc5004e141c655804d09ce327c5c28cb08f8f49145aa8b5d0cfa067c31785b507fe0fcc2d482ef0f8e2e66283869696bb400460a8ca7033e326c5aa83ff04420fcc1fc8223062232d41808b5d1f8a12cc1778ca505be2e625aeccaf193616d42d485071956139c5ae5001982a329c0cf8caf19362d5432f9245088216d41ff822107f216a42d98223054a493465482571f8a452c2838cab193e154c65884e70a7a34041888cb50602302a680c62f07fa16cc33e86190e2a1c3c3604c1596aa067c2da82210b5216cc1118fc3182a0a9c15e924d198a35746ab8fc52296141c6ac855319f2357c273853d02a6273260ac19f1f862d5432f92450c5e11042da83ff07e616a46808cc500b6400460a85070e56332404487470e8a3e3c352905319a619f434b82ef199e095c2be86190d9e335281bc0892016414a800cd01033e33342508c15199134065aa90951a013e9602d909720a53dfe76192449a03067c7e18b550cbe491431784410b6a0ffc1f985a907fa16cc60a85071a0219f434b82ef04ae186469dc6cf0e161b02680c02b088208841118d0104ae009c0268d3b00b602243a387451f1e1a948298d951afe341427390791b3934ee68082230442110412b8027009a35746ac8cf909ce34ec3a38f8f20f2357a69dc00103ea357a680c02b1a0235746ac8d43234a3e2c41f4d018056016c04487470e8a3ef435290531a9e46946bf4c9d9aba35646a184e705be2f3260ac82b16a91f1e32f87c696ab11bc0cf800707fe08841f9822319a232cc6c98d61005604e4153805b0d6236845aa8d7d1f8a0bbc6a682df12da053493a91950be6495a5aac05b054e04e401584e7094202243a387451f1e1a9422a85f3102a0a2481b8cec919305244b7419f800e067c69a47c1857a35c21d1d0451a2d067e948924507fe0fcc317819f05de0e8c64d88c91a7632b465a8651044608847e28cab006e0ffc1fc8679090e35946588c9d24b60c448308389254619e4243856305d232dc38a916919521f0464f48c9996a088c1108fc507fe0fe4330865f0cba41ec6538311009a0c0464f8cb9195a32ac2d785a90b6632c42ba85530a7a158c60a43a39a020e8c1ff929107f20c5446486610cbe49747cf82a716bd232668083a31efe) (ReplayFast.packedGroup 6 0x4974049899c912b22540034ca987fe0fcc8d980a694d329a40a3800700de329e38b886e94d30e8c0d385af0b5216cc053809f098612e4037857721b6154c65082a91afa340c6c48a691b3132862d985a90aa616bc0d385771abe356c6ac8cf914d3159429e81eb14d1327617d8c9c993f07d441a4c9d8d4a0a2264dc2a705fe07b41c8919d20160a1a614c3ff07e6087411180f501f201241784c15891e11ca5ccc147007e028a5bcc2210446096403e8026969318ac01e90091fe12b561508088905b0c14329882c914b177c12048a19b2a414c6ae489f9e9e10d244ec07d1fa5225e92e899c912b01bc437cd3505523482425c2a705823582404c2bd1aad007e00f80210cb634023e3c1ef0aca1f2a061c007198204bc09c8cdd00d6328a003d245000e04841d180c28c2300f431587c723490e8e31c8045097e4a2a061c8971012048400383ff07e6228412b825905de492c44a83a301860b7c9248259198a0fe491d8cbb05fe2262061c21d10de184412b8cc3019a030c44f884b0a423ecc5a4889c9143001c45080410052225c4528cc11a4e33d424287891f7e413c69848a58086347a450c897000e08841118027114a0afc15a82a91142027c3048ad49143225c1118221004e229415482bf0c1241ec0908007248a0ffc1f98b7911420bbc13f8d2324fa34825bcc2a9056a0afc56a80a4969312346a44ad5a0f6347c6908d2304fe0f5483048eda4ee349a450c6150c12148434b48979a6a20260908007248a0ffc1f983f90c5e130c33c865b0cc241ec1888043248e0bbc92e8b5f07fe0fe4188833317391f1e7c58454833f199c7d54121833e0484333928e824334b4003819f04b223e411082230242010c01387c71a4e139c66047c78b6a16a428388a1067a23b2090c007033e04843e3825911f20ffc1f982ef0b6a16a42838bd3169a20242738cc3056a3342404cd7d056a351a3e3c2db01821f1c4048cd10d5a334a404c2df0d62353a3e3cccd05be397a1d1c7c7199104861ff83f9033e19840038fd5062a088c10f812104b2088440483a3013220e6452802690130ffc1fc819f0cc2001c7ea831504b20884111821f02420e8c04c8027067a23ca1d1c19f0cc23dfa1bacd1f0562348a0cfc3750f0a0dd440483f307fe0e8c17780071072492c44b8ad51172067a56ac4b52305225e0038d2d07460fcc1ff82ef107216d42d485071982349c69a849f112d22e62da85af0b5216cc66582df1d8d20e641c837587e60ffc1d182ef1a5a001c92283f9061e22e41ba925d10e6492c45682df118a12143c48fbf033e3dcc92c419f808a067a462cced05fe3582456cd4305fe337a439c67d20d90dd645c83f907fe0c3c40483f307460bbc003821d06ea1844456887305be03346a488c5217e3fca481cd4324963fb46a643759a5a22e41fc83ff061e20241f983a305de001c47c8375090e240c9258b4305be351c24f8d4c920716d42d785a90b662d7c7dc890291f30884111843f008a009a1bacd2d117204f41fc83ff061e20241f983a305de001c2da8221043a16bc2d485b30446141c1ba802711f2492c56a84bb1207240c6ad4ad5a49616d42d785a90b663ee464e8903853a3b1a47cc8f916b522e61fc83ff061e0e8c481480987460ffc1fc88b9061e2024481ccc51976330c14e88c785fe2d7a404c3f907fe22e418785b510120fcc1d182ef1a5a001c2d488c71692141c56a84e712062de416f8bcd013249fa5bcc13d1a86387c66f8659015a0bfc84349038442088c481802696930fe41ff830f118e0884111804520f6009c30b8b490d4649725a4c8c1249e2262463c2210446122456a804520f6009c30b86a324ba231a56acd4719ca356416f82ff173922e61f983ff07460bbc69680070b6a16a46608785107222e42838897092612246be4897a49604f410e889711f22de469348f98132251c4bc80cd12d9225e92588969173492c02288979a3e0b7c0cf4839a48a0fcc1ff83a305de001c3179285211e3fcc26086788f0b0ffc1fc878490130fcc1ff83a305de49142da85a9087e182430a8b988f8f0b7c6a343a39a5a088c1108fc50b6a16a428380071982088c11082570086009c7e28d270b5216cc27388a11a420aa41528d351a46452c2a98d3119ea14f44854375888234aa0cfc2210446225444b80268183010c929400787fe0fe4111821f033e03046578fc32522365400383111aba04a4180814d1339001e0cf80070f8e0e8c330929107fe0fe47ea8da7062909ee15386592005030613d80c10442088c94d8fc50e55030613d87c70182332c24a819f1f86491400383a306ea191432885f79f56334a1bac05d200611cc15382b3057a1f546628cc3198e1d3c8a59063010e32f40f38cbe8183001c0cf87c7074603042738375248a1ac46bf84538cfa49021bac27b0056067c7e180c109be001c3e383a3248a0ffc11083f304463f14177908f0d6214546a78d8b0566017460a427b8182137c003819f0f8e0e8c92283ff04420fcc1118c9b09ce32ac7e282ef211e1ac465a40c1833e1f1c2da82210b52088c060827b194a3f142838cad044608847e28cab0912202213dc0c119361f1c6568007033e0e8c1ff83f30b5e16cc12f82df05de09ec158924d1952418c8398ca10afe32e42b58bdc84f703041f983ff04be0bbc64d82df1699)) (q (ReplayFast.packedGroup 6 0x16c02c81e51aea33f46a48d5b1a22187c8cd90451ad522e600f8d371f7a22e467d8d470c4209bc34b83610c6e360245ccf8f113633f43de8d868e7b1cf43ff466380fe198c0958d370b6a16bc2d485b3026604fc3578cef1b2a32a40088f7c8cc701fc33191651137007c7f4484b85b603ea323c67b043a088c32380f501f6050c405c2ed1cbd19ee27f85031aed198e69b8029006200bc357866286e316d410e85af0b5216cc1118ec706e235d2331c21d044635fc1b88d4e8c8f08741118ce506e2337a256c1431ef90dc6281810985da03ea03fc00700fe01d408486cb003e001c03f8075021234dc1b884ad0c8e198c01586af19a5198e00380550186007c04487450d4a143c180801f0c9a030c8018d8a8c8f001c02a80c319a235846d0802b206d04261b88d37021212b6323884b095a3622084c07f1a6e19f4003807300ea0dc402a80c3003e042433d8ccb1ab6344401580890e8a1a94287904105f6198c6c7467b803e030c003805506e201fc03a80731a6e19f40848cc10c96007c8b041099b1233446b08d170056196440580891b461d1464e866280ff0dc400380550186007c69b810900fe36246738ccb015a12b485387450d4a1d5c7f68d5b02160bec1818d8b0cce41ba256c4ad1b0a121c25383731ae901fe00380550186007c03f849b0c964584325849b003e32ec82b867a8f83187c22a407f800e0154061801f19a233b4015884b01121d14352807f1a2e01e46b0824f8cb2205203fcd3719da3344003884b1aca368433e80c306e202040d3807f0cce405c4258055003e00ac04487450eae42f2084c371000e0154061801f1a6e0ffc1fc821f201e4a6c32380890e8e1d147de8ff7117210e43e082fb061e0a3418a8079021235346688ced1a2e093c8ca82df015a1cb42f98aef036211d2084c4390186001c02a801f253602243a287571fee403c32584751192337c6618d09015a04240d881b711361ca2464c0c3000e015400f864b1a6e463435b915120fa333245ccd8911721ffc6a44647a01e212c6c484ad094e36146ba864722c9212e24d84991b311f0600f900f0f81202666f88111a9d1f065a6832116bd15fe061801f0afd1d2625892928d9735843578d628cf7429c660457f829a25ea1b8c00707f201dc1ff807d061e030c040801f06e24974464437389f63f021b8c3f9000e01dc1ff807d061e34dc0dcc67d0cca1a8a060cd5d05fe33a200fcd37003e06e442583730242001c03e801f03720dcc09080070182212c03a807907fe16bc1fc85b30582362468b8ced06e223e418a8da10afe368c1818caa86e70b041598d4c86e319f400f83fd0b66212c33380c11fa20b041598d8919da345c6a6843900ba04cc31d8121000e33440108011005602b4806827f04fa0dc41b982db1a061b040f3815521660bec08587590eb61d4c39687cf0e9249e42fe8c15010e137c6be84871f81030616087c0803f328432e8fab0182328c652801f057a35ca00fc0c10d96328c6528809003e121c864401f8d96048400380c119463294404807500fa007c15e867a994b1c3c650cca1003f030436581211946001c03c8809003e001c03983f900f20ffc18780c324ba05244ce4ca19942030465186610e2e2022650c7170c5e1b2c0908007002209fc01080c11946095c1ff83f907fa16cc1da880900ea0a5418a867d0c321b4c3604809854e2022090c04902411b2e0608ca1194a03043654ca18e2e46aa47cc3ff07f242cc8eb90728cf734346718d6b1ade331c0f7912e86eb18e421f8d4b095e09642da82210b5e16a42d98223009e2de40138ec700f2192c68481ef0aca1f143e88fb51f06476423684fb09990c16023814a8413023c84841b98182328a090c63b05da09f2060c1b91a4201bc090800701820dd20dcc121054a348a090c5af0b6604840f28209040e0c14653825920e623e42bc8ca10372120c4768d071a5634c467a8d271a7e019c33d41b984b223e410382090442088c243809b20f6009c83084410712341c6958cf500ce349c6988565037132a627f901e994319841ec906090df3df41d2c141000d0c16090820700d601bc038886f0b5e16cc2bb83ff07f20ff400f870f06320eec1d28d211942339c6c78d8b1b0e0c141cc856717e1328669c821f194233ac678856507323142650c30520b22c4a1d2c5af07fe0fe418c85b30aee345466d8d0b1a22346468e8563060a3042090c3ff07f216a42d98121074a0044035806f00da0c3c6858cdb05520a7417f8d171a12452c0548ca919e6346c2ac8d0f0a82303a1d2c1210442087c003803f014a41ec0608cad1a0e077c0ee83a5194132b69258fd11a120ad468b40c185da0302650c5af0b6612ec2ba4121824229a6008803f000d2256317913a8c2f088411186150c2e009a090c89514d232b4090806b00de01c40d385af0b663282090ccad112a29a40d385af0b66029404f8121028232bc92584bb194315dc86d8ca1053a0b62657c1a7044216bc2d9822304b241cc01384410afe0b6415a87171a6932b644a8a69195a029447c8259249d32b60d383ff0b5e0fe42d9806b00de01c4187924b003e1c3c2bf82d9053a49746ad8d67195715ac608489594d218ec44a827c8cc7198c3514ca98b5216cc260855523b12256176800700d60fe41ff806f061e030c44a801f1952) (ReplayFast.packedGroup 6 0xa5400f8125000e030c02a8d3700fe0204665802b01121d14352837500ea356c82984531b150dd606183ff07f2339c0a684531b160c541d74295800e020403b857e824b005c03f801f1a6e0174092802b005a042414a80c3253632f4666914b199e331c0fc80010e8a3fdc82e8cd70cba1ac42fb4295824a00bc68f81211a6d04260178031043a088c08f872b1a8e13fc084412580ba005c03f801f1a6e087411182950e96049408f84ff1952050c07d812b05b60bb404487451fee20245a48ce5102235fa092c74b052a017400b801f1a6e049409084ad0e9a02243a28ff71012017400f80890e8e3e3c69b821d0446400c1ba865105b603ec26f8503228635fa256c01f043e01d480d812b095904961ff83f9043e0c443a48785230a04923c2c74920061d3609f87bc8e9701fc2298d368d77349c33dcb491a3d0a5669b807f08a60a522fec0ad22f10a5602e801f018602243a587a70e8a3fdc3528747000e10e400b8d3700fe18bc2da83ff0b5e0fe42d485b30cf60c5435d866100f2400c2f985fd0ca2334c6778d19232a02b4404872d04fe055414a835111ee0e240f683d28cf7030c00380750cf51d2632886591ac51aee2378f9f24ba465a33dc27b200619446b1466388aa3e2c7f8411f897a4a4a046c4df1095005e008807f07fe0fe40468661023e005c8d046578cf607cc3a6878886eb1d1c3a28fbd1fee11cc2f986511fe2353a00bc017023e0dd40088029003e3df40958d2b095b4a9469c43758022001c025929c823f01fc04686611f5634da046c08d002e34dc03f801f08a60044003804b1ab2356c24780291ac61e14328916719c1023600b8011000e012c03f801f1a6e0a0c02d929d08a61e1492e808d0e8a1a9482982890cb2362a046c011000e011c0148089011604cc33181f519d5005e008800700fe34dc04681df00b6197c0248047009600a400b8011003234dc317801f16ba047c1ba8cf719fe04fc0448b490e8e1d1416d8f8f0d4a450c82984df211e34121bac04b16ba016c0248029003e34dc1ba87470e8a3e3c3529053095a04fc32b917508aa352c6ce84df16920b6c84746578092007c69b85f30c560a246a7854f85f641ba256ce5f22b236421bac089214a04fc6c8411f96ba016c00f8d3719f6351c6bb8d7b023e04fc8528fa522de1d146bf8d810d4a19f430c86bb1b06195c40a925719c9023603f80111f76023403f8011000e0124023804b003e12b409f871706e912b603f8011000e01240468d21009600a400f84ad0a9e1d240fa80010e8e3e3c7de87c11ad245646a247c18022001c025804900521f046a390cd24cd1f0600f867b22821c446c047499af6352c6b786cb8c56466a33dc62b2249191e323893502da252a323c17502de24aa2a7c5b30022197c00c8d370b5e418c5aa88f90af23e52256c011000e011c67a43759aee33fc72f8d6d221a36420efc65f096e3b0a08fc1f51af50236008909500ff34dc03f808d090e3d8494b8d34811b34d403f8d37043a088c08f86b7011a00a4018802f0cf6077c07d87491015023635b811f00fe34dc1ba854f0c8e12b42a78d370cf6110400f8b7924d2012c023804919ca33ec6a38057026635ec04481f50e8e45bc7de808d1b01191e03f811f06ea11043238b790096462a323c07f023e1adc1ba854f003e34dc32387490d5e3652323cd590c8e016c67281330d9602223a4c63922b51b2e92e86ca8a9f34dc33d801f0022015403e8077203e1f040958749011235648bb8ce486eb1adc08f807f003e34dc1ff821d07f2088c2a783750022015403b830f0f8213fc0dc8ca901f604ac16d82ed01122d2445686ca8f8320646ae43758a9e1adc08f807f1a6e0dd4256c4ad1aba016c3e044ad87fe0fe40dc84ad061d1f0632687c0903333a4099925510311f0600f8d3707fe0fe40dc9257061d0dd62a786b700fe007c323925d06ea015c365873d82660222365c7450d4a143c365454f8d6e047c03f854f0e7a01f409983748e7b11045bc8049008e01f493486630e7a1ef60998ce88e7b04ac00f8d37043a13fc07c82db0266337c8818cea8cc704cc66c454f80fe047c2208b79008e19b469b854f0d5e3eac682454f803e047c2208b7900fe012435b8d370a9e1d1c7c78fbd0f8243343de8663003e34dc6a58d9f011b1ffc31b82db0119198e03e83ff07f2191c18a889c8c8f03fc1ba454f80fa0224000805703ea462493483758d5e16d42d785a90b6633bc2568d9486e3016c69041df8242351a08fc07f010234dc331811f005200c4017802d06e2077c28883750a06349a1bac21d044603ec1768d47099a3d820efc081003e34dc10e82230cf6191c07d82ed1a8e33dc31c846d0a9e352c1ba8d5112064014410411f803e34dc10e8223023e1adc0ef812b01ea32a407987c105b60bb43e4873d1cbd077e35b811f1136077a3e0c4df0f8219ea0efc01f1a6e08741118d8509fe32a40a180fb19ce0b6c17680571a9202243c187fe823f34dc33e801f0022011c0ef88b909be038c08f8f8f0f821adc33d41df8092011c008801f05b6038408f8fbd0ffe347a08fc11f0442087c3a387cd0112022c09981e51a56192c23a855d1efa077c66c81e719b5047e111821f00ba016c02b8d5b19ce0c3408f48b98092011c025801f043a087c07c812b11721d1c044800100ba)))) (q (q (q (ReplayFast.packedGroup 6 0x327418a410f9ed6043c2004c9d80ea418264dc2371e8e011c8144c15869210025f5c105048123de47b838496f3227c7f24b5d8492092c039812296b7012c236436986d210025aac19704711aee2e586ba95ef0b4489e4a698f7610d24bfc43108012056208881492f706dc2ee823e929716c428249358322155a22dc45b0c85240e22c855691f31864380828f076523de1fd82f68e031bf438086188fef0d143fb48ed88223d1a464c2b32329231e01c916e918b193488848c38e363f6a460c4c32505165e02d8c9a89c3165c27048bf80b64a2245cc499250d22b615a918c914318ac887489b891a415244cc0132069185e31e8616912f10ac8ee429b80fa0a6a00bc629002d22562969208847b177411e486f805a49ea429c12f1f21214620591c284d700e4135483f806a20fa425c03b2211086e03090c682af086c0ab42cb84a60b2a399c2530e65135e21d84d68e9b10343a6467b8bbe19ea32ac4270ca920e601e9142906b1294833482d80764332102c2051f450b9603682e4903310548d748158b9646f23fdc2a91fd90ebe10e87fa86db18ec1d7415b86da056a07dc63d01f5202e2208b789013014487d47c189824282241c07d09051ef602890308f0b16f428b85ec8e9b171491f474b8b8a10d47b2923e8e933f047b082ee8e5708dc91b80f68d773d1c11b80b31f391a8e0ca82388cf710b4391466383221bac1c046558bb646ea30bc4650b9e48722fec5df1e9a20f411f83950e450fe62e283f88bef175c2f545b581ca47c22d9c8010bd516be2ea85bf0bd515fe2ee81ab047d143e2c385ee8a0317ac27bcf850e4512b60e284310761114e1888315016647221fec5cf046d0fe6062822a875f01241768280874b13dc28085b685b318dc94a429b8cda3e5c2f0829b04910a5601786211069056e0ad916a824b016c287411f8c760bac13e41099f1e3ef485140fb809e1952061c4c109010306036815904060782046c08d05820a9c710408d9b660aa46db401f8cfa1994350401786c209ba003c0171946030c003806b0749001e1fc83ff1a6e03ec003806f061e007c0468ceb118e357a046cd37018603ec003806f00da01c4095808d07460422046c5af0b6615dc1fc83ff061e121c00f8d37023e3d840468d850182344c2b28b62811b015400f8d37092212a46738ccb1ab636240568453105a362a003c48714d2001c83d808d1ec23ecc08fc11f1b0e361424e8d74823f047c6bd84911aed047e24584891b2104266938d31091634aa07dc0c3003e03ec5348221044620e41fc82592476226469082ff19b903ee1ff85af07f216cc10f8071012601bc0368091061e15dc5ad8af70bed030e534801f1a6e088410e8223024a121c0618007011a407c079857f09be140c16d810904b2009c43780fb109904260618007043e406c061800714d234dc2bf8125090e407c2818223043a03cc16d84df011a007c1ff822107f20c3c07d8109115a214442980268213007c09284871a6e29a40618007011a407c26f85030446087407982db095a0ebc25d83fd1af903ee08f83af01f5030e092848714d2007c69b85af0b6601c4037809500d601b42bb82950186042480f857f0a0612b416c429587f20ffc187821f12de24bc4ac897f035617da092c01f024a001c06183f900de0ffc035830f12de0a540388d37118a16d44bb45f79a160bfc66d45b591da0e8c06084930952361a14ac1251a6e114c003806b07f201bc1ff830f0186225a092ca691a6e08742d785b304460234079857f1ec20b6c14a907b00aa01c4037806b00da15dc16c84ad11da196c09244ad8446087407982db203e137c00f83af09590a5669b8a691ec20a5405143af8c560eba14aca69203e34dc111821d01e61a3c16d808d00aa01c4037806b052a04921bac62b007a0dd22bfc21d04460bb407944ad9aea35647628ce487fb1adc6bb43af807a198a1bad0cd06c2442a1b8c65900d21a9480b8288824b007c1b88d37043a088c07982ed02490dc62da85af0b5216cc6b18d7f1b2a362c8948cee824b49741ff83f90622267407d811f00fe1e043529053114204dc670411f9aee04dc67240fb9cbe04dc66f408d828e32a203fc03d0c563fc200bcd37002e023407d807f253a047c9384109825632a406140fb811a121c69b889500fd023600b8d3700fe007c1ff8221043a0fe4111808d023e0424092844116f212dc89a830f03724974460802700aa01ec1b884ff195203ec09582db05da1aea1b8c3f907fe0c3c92e88bf11860ff406180890e8e1d14352875706e2414c6628ce11a1617f438b83b117d50dc62da85af0b5216cc6698d6319de45ec68c408d811a04960928d2a852b0ffc1fc8fee811b0a5400b807f003e34dc2208b7920ee12b41ba8f7d02560dc4693844116f2088c110802704ae023410e803101121d1c7c792570be6115426f80fb05b619ea046c08d1ab10dd6220801716f20dd402d805719c10dd61fc8441002e2de41ff830f04460884256802704ae185c14a807f1a6e41dc32f801f0d460eba046c21d0446350c1ba808d169112b614a807f1a6e41dc220801716f2007c1ff83f900aa01dc18784ad02420eba256c65f20dd0ebe3a683af0d6235dc450803124a90ebe10e82231a9e35fc0178b4901120b6c3a380fb1f1e45121bacd431ab200bc9369142852b) (ReplayFast.packedGroup 6 0x162c4f74fa59f4a292c2c38c709f4b162c2c08a4c9ca3394479183991da53e8e2df85bd0b762b7a47bc05111ed242e2de85bb121537a620986d70e413766496858b12d114062eb85009a0334046ec82a9057e37426eccd011bb20a946f445058b9a14127cfc3db04293e66208825d07020dfc12b8cb29f2b2c0c3a68a769f27038c01349a1868e445a4cac99512f626826e1c133026e370a7c8cbf715520fe44cb46d98db24072656c04719593e2e3b6874c9f033cd479c849b1bf936a631c846496b718e45ad4131826604bc6d4412d9f0204c4703812d1b8504c609881351b513e0e3bb823e9f03386c701813b1b613dfe2ec9217047d0dbe0218cc086d30dbc1b44f7d8baa17aa47bc40f0096013c47b413d827a381c09c8dc2827b04f409f8da89ee70fec1f883849ed70ef41094e1f838e15da6dbc07300ea0ec218dcdb70635329e7b58ca708012d663ef85ec864b04cc09b8dfc86372d64192831b168d2d665cb8b590662265a6dbce1f1b6d3d7e039806b04210ff607383fc9dab176421089758bda1ddc120431f913e090218dc31b063e25d2763c5a502c538862ec8421243136de6db8983065e25ba70fc33506520cec5a149c78b16271a6dec5d50ad936de18e832312d90c96192831b1311332641e8f4d059a10bc6644db38b9620626d3c80923d640e42844da59f3608521b3c6c306cd362e1a18d8a9b47072414683b69b43062c11c48958b96225232bc0310cad367e04587831fe136760758187046135666ac8cec9b33010c04f4019803209fa6c6d1fd02f636349164d978b9215426c7c5cf030e363a6cac1cb00d6084a652c41519491a8e2e5841501d61a8a6c9c5e120a135b62178d6c84f345c48f590390f7a09e46a44d5b8686356a6c8c04d05dd363e07682329b1b48dc6574d8b858e10243af436782ca0d9a6c4d1fd246e06826b4c41708011b863708d689ab7102c6ad85c280a7118c029479d881605ac3ce88508d9b105c34a86cd1ecd33962168ce486cb0d0c1b24cd5884633521cdc343077e0e6a6c3cf4d107a33226c2c6dd1ecd360e1e68d0b10a1356e0ba8d5a9b0306b46634d7f86960ed26bdcf4d107a22948f980ff1af520de24c8659106d35f61d285509aa30fc46a84d7b8d320c62686c4311a19331e21386f720461952256d22d038a331c2564d77851a0c3a6bac34b080135ce31a827e9ae31b4480e4d6f808609fa6b6cf4d107a33341fd8cc8913b1c0c0e687f3113a15ea6b5cd350b623f9a6b4c4610c85359e02182108b87102c2e181750451358e20e8434999310b4664497b884a25ea6b0c76d0451357e02890fc8f3b1dbc3ce83629abb01ac0914d5b9f020d9a6acc015003a027a366c2f505e2012489046c78dbe17346ab437d8092011c1be45f58d9a17d4363419d802206726abc4131a261c82696c0fd1a5935561c0804d06fd354618a831100ea406a6a7c5df085a08fa6a6c4130dd6172439045fd885a17f2452c42d1149352e23181991f3135262e3850d0b6215626a3c06d0489346e0c48d1b23e1339621a8f4f19c935162d5824c9a870b4c06d8f709a770b1418c4d398d3203fc1894d378a5a34d622c8f988327064c13bc277070534c603c831299ab3354392425b84b609641884d2d86fa18fc13e4d2b868a1b8c36988f89a4f14b42e384590aa1348e0ea81cf004d348667a8079061d347e2e38f50872f109c2ef867b072e08fa68ec04700920e0a67ac315061e199c8304ca19b8a36fc1518dbc913333d401f801b01e51dee3bd876903fd0ebe40a8411043a173c87183af113232844764d158dca172c68a4d1b8c7e45cc1be4ccd8bbe10b47a6883d199918fe1be863f0701346603d81e092ff0d144bf4d1783fe05948fe4d15832e3d42689c37f0c7632a2688c5e10499343e2e385049a1b17840ec824c8e831d04422472f8e5e022a663ccc70769342e7b2843482db170c0b64d098b86101c0b6c16d0451341e0e491de99cf103c1398ce69a0b03141134d038b5a036405e4d01857a0b041538ed499ff0a946e946c18a661bec36986c0999f10b42ef8ccf23e50ec61a283b099fb11247974cfb813e33d4020823099f316ac1244cf786023a9267ac03f013d33ce01f80a0998f19ac6634cf18bba10b432a81b7199d1df6214877c86d70dac2004cef881e09cc0c9837c99db01b40f04ceb80de41825f5c04107051df634f8beb0efa47ca674c4331ebd339e07582ee96ab172c5aa4ce58bbe3f92149d1f91f260a4c03c857a99c710741e3843499c31bbc33d4cdf838e083a66ec6e503220e0a66dc6910e41336620383f899af01ac039820c99ab29a44234cd38fea15ea668c1cb08f215ea667c77d047d333633d91a9047d332e2d285b10a19097612e8ca6999347cc7d888a4998f01d47ea42d185a2100213ac40f04ea1b8c1bf4beb8bbe2faa662c5fd14d1330e0e190c0998301ac0514ca581e2329265fc1bd23a532f6296903a997710a41204cb984420d1c7af4caf823a32ba65bc273031a0e0a5aecb5d23e132d6139902096bb092c0598b5c996706040c98026821f0fec1f883ff021d32c61fd83f106fd32be08d8026995b05f40134cab899a13ec26546c186921b02104c209105932a61bf8381009a09f2653c347004d252e2e3845912961542652c5cf0471328e0908384994306040134c9d8622)) (q (ReplayFast.packedGroup 6 0x18546c44f639b2e242e4858443227921d610f91051ec617342e4914310ea456e401876d10ce21e4684891090eb21d448385ec8c2b18543048697203d110e2908442a2b3101c4344657856e195a8abc5d7112d454621587a4a1fb175c87e514782ca08a245ac16d081a22d28a2c40d02d9239e492891f0caa239a812c42b20493ebe2eb85d5124d361e6c38faea287175c48e5005a00a397a6e5cea9054e372a894c1191a19236e46d8924a1f3046487c4443888610fc8945141885a37fa448c5d70bb2224289fc6150c1e1a82894c5cf22513d3e7018f4f24a121d62dc8875043a3d8a42bc51f10ad44f62df85bb10f541de28b90768eef161c3bb8e02a277161c0d58f7ea26f13d421a4f8b9f16200a897c5a30ab13c5e15a8f168eef1ddc2f4479d879209841a1879c90eb16fc2de88749c3f10c40e29138926b1b9449a4445888211142f08e1ea253039c28351258bc64412890c6ef227140760738b5483bb112473e4021888200940108445203a077288bc5cf01ce08e2888c5cf23f5443e36f910b88260e027c4c443087e1a540748f88a213027410a5105843a17447b14f659eca08a2881c7ed0bdd3df62158dfe9203147c2f648fd834e1bbc2bd48598cf22404220843f0bd617b428884c710b223f2480c90111fa3df287ec5190bd9436e6b18435084623aa745c5d70fd53a067c285e68f0f23ec33cc78721b6125c74584870c1e182421f86791d01436e21f8e8b088239ea745c7870916128c22090db1d15428631290a0a1f70b8403f4f2d886648a2414c5a31e8d1e1e2208e89090e183c3048679087e3a6c2468e7e8d8b1e1c41486c491b7236c43f817520a93cae7958499095e12947964df78916125c6fb4d978dba10fc2228d969b6317642128db0a03b1104222901ca1f310cc12550db890e183c30486789bf312742458df890d7094c12a875e90d3108c21a485990d2247c2c5851f10b221aa434c5810b0e21a428f8859813a2162483c517120d17e631285f8a19719f43408314a117180c3058696a0db19849354e8380de422a676c05919d938fe3528ff7219642aa676c02f03da0adc0454207840e33b2714c6eb20d918462738610895312a474d8e8f09263a22713ce271c7e159c7464e278aca158c722453d8a7a389c29d8e288a7b14fc29e8e82a1a3145c63d50cd9f8203a440444a989523a4424b8e86895312a42488e8a9e2f0ac478b50c98152471c84950c780da4412180c30102494306153813900b644da854d0d10af930068548c00801307dc2b180090e6915ce2b185730e6942f60f890f8a1670e242ae80c086df05141b743b38cc20eca854c69f1901395e35c8e5686f70dec1b650a7805604ec04450a5894e457a462c0611189428e37f85748d4f196414e821b0d4e01fa850c2e11fe1425e03190a88d9314ec31386c89caf0d741044d9f99420aec1578e56860b010418247ef8bee13d46b147a58d3e230a2fcc2e10566367a2c7d0f90aca17e42c786c9104e1fba2adc06d0082156a3c1c78322811e8e1c883d30f461e9435288128f4b1e943d188270d4a425a3c8c21b24f21d543c8509d80560a9c84e4ad5805e2b52809c6592025425e36485f900c942561e283c7140942462c085ae96b3175c5ac87eaa10f0a7c6ea507d8bb217b47c2867aa0f716c42d3855089ef175c27b50798b8e154283bc51b0a3e270a0cec01d033941ce0d484251efd41be0098011013636926c0c3431b0141b61a283d52395407e36f901ea0cf3e142f750598b7e254a82bc68b22791b9e34886e70e41409638d82c7204a225a82ac40b045134162e28d04852b0aec14a48b9805e22e265fc17f197d005e01c801687ff102c91c43f387fe001c34283f305e9413e0349056a08b00f48ab445384b6114a393c4270e4d2db60d38b6c9c3301cc70c4765886e1d92659c411196609741c25041a08231742c58a44a08316342c48a4aa06f109c5f44de3880e378a80ec7030ae937fe2eb901d0bd537d6211841f083a2fca5becdf50b1a162c5be4df594161624502449f9e563e046fa849f1bfd40d6206822a9ff707348444fd3963a195459748fd9fa624042c088fc99bb0f6c66e4fd38b0a162448f4ecd8e9a2ed26f1cd0b045526860be89a099ff33fc76682a71bc533fe15e8cfe9683175c2ec85d516813e0e31e846c9c4b175c2ec896a9c0710842bf4dc388423fea4cac99512b932ee0828cba9b6b200c2f64db19f0617b2098c1311b6204e47014b5b8a062d6a4e3cfd3138d23de6e18db1027e386a192c3251c4a04fc6da446791ee119a712c3251c4937ee7958df51bf637fa818c5b10b4e1552811c40d0451407e209872096b32d6442244f789ee17b280ed1d51001405e630858918e9403e197833b132540361fa83ed06fd4026011801501ed401614e82b31ba932d620782f1196a0bd2800c5d10e413fce21188c29fdf34748104fed87f60d1464e4b5588222d5236cc3490db125fe10f897e8e9710343a549c7938e24ea7f4c2ed242107760ee85769fbf32cc7a34f37817e3cc6203822a9e573cac798848f1e6d37ee2468dfa9e57126c2538f2a9fb716f42dd8c649fa716342c489409137017444d49a18a6a26827e2c5bd0b7627327e1cfc108ca3f7c31e83829937174464d46318c6218d41bf4fbf809e0e0a7d9cad318ce03144e04fb195d6) (ReplayFast.packedGroup 6 0x15fc29685510a063dea2bfc4211e9a1b747b38935066e15fc5a84f638b7e2a3a5a3cf530b7e2d1a7abcf7b0dba06942818550968f0cfc19c8a8b1e922d1a7a9c5bd170532960c58ca499bb1b7420c818b034a280e48185571ec237da49aca03066e2802404ccdd101224d27a7d1370bd53cee20b869523890b8e17192509b7f00d47f58ff08a2b095c12c85150e2e3fd228ac25904ae36fc1588fd683bb14540ee4f338dbe3d9a740c8030f0939be20583f88f4b147c3d2489d87b22272734c4070b8a08a2731c69f199d39662c08f7e9c0b1db44018cc085c71ecc7a6883d1a710b8617182e11c0938662ec8fe49a17101c6858d089a73229469c91f29c2f17642df84351bc61ecc3dc80bf1e9a1f7c12085ed01fe3856288814c9c27175c3924df98b16293a6fbc5d104650bf641e87a905fa1c926cfc5d919750a6614c91b89943367c6508e6f0542398a6f9c5dd035631da6f4c1cd0fe5371636e8f509b07102c6c14dbf84b2095c72c829d1cd1356e1df8d5a9b6f146c4e24da58a2e29626cbc31511ce0c3a24fcf2b093e37e46fb8df284b70c5412d88ea81eb006c00880f4913f227c11f4d8d926a3f0466e4d2b868a0f541c0459f89de167c2a24d2385aa415a28ec51d0bdd33ce2198119048933962c385ea9987175452745798a6a07442bc4cc18b0e16ba659c5bf0bed17a62c0852b0bd2151e858854689d70b342754caf859a219c275c30f1ed213ac1774cad87b6083a653c4071eca4562334c5550cd2154264ecf4d0be131de210877b8ef608fa639c4230a010bae17382eb08012e4e04d8095004d2e3e1539052971b00dc22b48e38062128402d926e8dab0b8c06840478166011c00c460d84960fb411b460b8c160f5c1a2860d0c06238a16cc6d505b11cf602b873c95ab1fec805919c94d33a6470e81351b8d293e2dd85ea941f06fc0e4860e9417050c814492780962d6c236863d0e41006600c8f52924b0064837491f80323f7a48ec0191f31246600c8cb2922b00646f4425d80320972488c0191b49242e00c8ca6920f006465648fd8032348a47dc019198523e600c8d8c91e7006469543af80320eba475c019195d043e00c810e8d77006435d44538032114a473c01925290b6600c82d891c7006447c470180321c0246dc0192469236600c8f9a8daf006436b48d780323e72467c01920d1035600c80d49177006470c48b780324062458c0191fc5186600c8618804f006401348ab8c9a016c31082b7005e22ac85588b101160f0c878917c9163188482d48ab8c9a188415b8fa69153051466048a780e242fa448c13520052206026910090ff00bc02c808a821305641018041021121f61df8d62906f07e441b487b878e339243cc83f200e429a42cc05b15a9215e64b869f18211ebe0a38cf28f0f0f347a7437d803210bc16683450ee632e411183f306fa009c6db8d768c1f006406b8f928c13006406f8f56860b0064182802701a6066a2c1c6090b062e3c2c38b8c8b07162c2c18b928c13282c5078581141911067d2844089d7006431d929489d3146c8684445888a13a470a84e51c2513a627484eb1e5d111679d8e1709ce3cca220cc7318ee160c527443f887e37141538e6e887f0b041548dbe86830f5488f4021877a35b200cc919003216ec6cb88f3067a229a00cc0210f0e0d04400891900322244220843f0bda1444263809d10ad0d0648c88f3068216fc2208021123a20f474586ef1e9a11142f881a70af600644488d9710b2200c406876d0f763d148ac816521d10d0622088f31232247441e8e8b0dde3d3422285f1034e15ec6cb8609068221f42b58e888c1311044798919123a20f474586ef1e9a11142f881a70af60064892444591e6006419e88808033365c00c434190f6160443e4019915221e448c8021088a3ebc454913d10b2200441e88f310061db440687bb10fe1fac37784230e4a1c6c10b840722b23d1411583bd02ca02fc3078431038a0ed489c834107de0fec3d782dd00320bbc45885c3116d006630480188c1f23cc3dd8423080e45641de82170e3644fc30788e70b86233c887834107ea0fec3d782fd122a195464e88ba90ff44f4479802110fe236c2038f4507b6104c36f816507020d1447590db078a22aa454c0211232111422088a91d1223ec48a48a980422464222920d1f5e23cc46b891f124e23642dd842308062164454880d079629a246bc021123211149068faf11e6238c49288d70846100c45383cb086a1ecc41e87eb11ce158c1ec8e7691c700842228faf11e616ec2c085eb100220f448e86550fd6238c2b581c51c85233e46c8655119d23ee2c08910909b046491647db8fca1f6a010c8f3067e008419e884c89eb16fc2fb84f522b122d63b688031117147c2f74875a1c2200a436c1190866219e16683148c2b100c30a46799e9a20f42f888fd0fd518561e684348bc710cc8db44438a363a0444b40258bc243e2010c679123223cc22188fb1b2e242c44885e30042168c43388011e9a20f430a802490cf242c2f589110b16219a30ac4410fd61bbc2bd81a70be2222a2f1c8910bc62164882915a888721d42d185d30bc2185447d40259b2e249443688030eda110c0128d0910fd110e401876d1f12110c45a887e8c2b3d8c6cb86150886456c42c46159b2e3d8c012890722b617b2012c0251032))) (q (q (ReplayFast.packedGroup 6 0x3ef47fb847308e217cc713807920c6454c73c8e670562448a001c0611c3a04dc7158ea5028e121c2608e5d1b8e3a7c00181f52259051e03085111c3a04dc0a381df008a1f04826814f209a01bc330825919d602941ec8a0f041d077e70e81370a22371c0a884951389051e70e8ea5060639c41898035133a399c0a8814f098243320a2c49511210186715814500e601ac03b80751c8a371c7468e71005a0a9c03041459d3e20ac74681451cce051c6e38d3f22a639c471581f5005a12641539070828f34fc8a98e7100a2030c26080a50c6a22a47468e9909220f6c0618e8d098218cc73c82a5073e205c75241459c56051474c9155226a12f47048e8d1d3e02146e380451151021616f8039056604e40fa805d118e021475387471f7a09ac38a8e78828b3a7c71580351ce205140a381df21e6371a0efc2b3027e12ac4bb41479c5600e424384c10966371c74682b3027e4a948618ea4828b14443308259007204ac74f906d090e13042598dc702a63a3415981f500ba4a942fc88c71d4a3a8c753867d11622d6a092c1f51d3d01863e38e9e806b00d474681251b8e018474280c31d42097c0928dc7006a3a340308e8501860512030c061028e3a62030c0611c3a04946e380351d1a1ac4752918309760dc20a3c0611c3a04946e380351d1a44d40a2cb511d4201fe3578ea480c300d474681251b8e01c40a28e09007e0184095813721ce3a62030c1251b8e00f401a8e8d00e2018474c86b710623a82030c1251b8e0514704806105fe03fc22380351d1a01c414e828309722d443d781471d4a0c4c82989990f1e3ef4850807f1d460b6c27f899b01f211244cf889520850516030862b024a371c01a8e8d053a0b7c8d2812f015a1e046df86a509ce414c74c8b511d4904960ef8e850146049475081df1d0a18ac017805b006a3a3414e86cb1c12051470e91351d3204fc7d388e316923a9426f84e505b6423c751414582660512092c1df1d0a00d474686b3024a1abc75182fb03723a920efc05b006a3a3414e81df1d42086c82987fb1d4a38748c1826d8962097e35b8e98843700bc3c786a51f7a1ad424290a1090e38247b08ea283bf00bc02d80351d1a0a7425981df0436387417f873d0e8e1d147de86a521420a2475185f31ec2449c704421b806a3a3489a91831d323e9c75241df806a3a340ef8e1d226a3a642558e9e83bf00d474684b30cbe020414e825f01fe04cc74f84ab1d324554704814905be3b0c179896c828b0bfc14e862b028a428403f8ea305b6086c0928ea1211e077c7528e9909422e3a092c05b053a129c09286a50d69077e01a81df1d19086e26f84ff11c63a620a2c78907721cf4051c4a51d3d00d601a80a31b8e126474f40a3806a028c742814389163a7a051c03501463a642488e9e8147028c32c8069053a0e8c8aa8ea31c1209b40a18780806b028c32c8069053a097c10d8dc7028a3a6401a84c305f23a141d191551d460bcc70482e104da262c3c086a5065a0a2217cc0a30436371c0a28e99098600d4237829d1f5e3f5c17c8e788437028c32c8069005e123474c821b1c121b2c09c90c10c4a2e3c17d8ea310e63a92246c02f01461964034829d073e04fc75288590cb61d1c3a28fbd0d4a4284144854f1d45086e01780a3053a4554742862b04361d143c087bf0e7a3fc441c8e1d05b6137c505421b8cb201a40a1c6a520a60a2475282fb024d028e0348ea10c42028c10d8dc70d6e1b2c0a18e9884373a8405181451d321a9c24290d50f01028e7508659053a121c24d8493091a371c74c8e85006a1a9c02280a3090a01ac3c08e1d0d4a086a353cea10286125c74f41439c121964034829d0d4e371c01786b50d4a093c0928e1d05f6050c059812300e6391471f904f01151ad601786210e8a1e0404483391fe11a9e310829d21a61a947f087fb1c3905160a283718d6e3a820a2c29d1d8a387403581451c1200fc7f081410f021efc82290eb1d09051614e839f1d4a1adc750865b053a1ad4751867d0e220dc47538781229d00d632c829d028e05147048e1d05be00d410d87910d4e1e3c26f8e851f7a1f043ff8ea09faf3f5c715910d1d3d3f5e32c806902121e3c3e690ab2166404a7d7c29d1d3e15ec7138b7e9f4f04fc5c7c85920162e3a505ca0b028648dc07c487990f2195c70480471c553e760fa81ef1c56011c7224f9b8dfa0d341da4f99883240027c9c4a52131005600a801103c13e2602190b49ecb088406a83f29c0b38141ff4d5f85e6357c2844f179e2e397a657c42f07de0d2c1a680d5195d35d621782cd061e0a3420b8f6501aa08846ba4f65882e10bc16683f31ec73f346574f53813a084a714c3f507b6443a0f5c4070f661ed47a6876d0be207ac114457f9ea62d1c2dd85bf0afe2a448ff897c91e70f5c479478788061e1a674c21f19d137a602d909c9b030f0c6c04b8f80b62e3a6e2c3d91bd136a62e48dc49adf010486345798bc215e25b6c4131c512bde24990968dcf1734373410f87ee043a31ac6351add1a3e3478af696a312e485c48f3885e23ca393c5db0e4d24d61418b6c88cf36a4233491f8822247a464c3f51fd90e6e201839a8d9700d44644663856e1b2a2dcc3db0cc515fe7b1841908422d1c36e8f6719ba15fc3d989350c2a0cdc4b68b45032e445a2bfcf6319ba1b7420c81a50b72) (ReplayFast.packedGroup 6 0x3a14722911f076a07c41a580270156000c24384c309763a647468067003238740598e090562184200cc0011d0a11c43e687cf0fa23e3c3ad8fb51072042c28c85908007010412c806f0cc233ac1a580271f9e34fc8898e671d3e0004742904d022632bc0fa846f091615ec5bf8c2b04c22f42000cd3f0006013c0008dc700323a340168ea10c66130474f904b1d4e00bc738866122262304741806f1faa33ac7338e991cf202942ad83411ff60d6c2488e27185500be00c8003005a3a8474f80011b8e13042ad8e270af6391401a8e67229639e41528934805b00046e38039005900ae8198e8c803300046e380c3024900060008ea100c2391400c8e8d00f620aa00cc00300023a840178e67229639e469f804f00c239148998e710556016c12881591d3e07e412b81651a7a350421c84990116387403980470032382405580bb0056461c39788370f961d1c3a2855d0abe1d4c352906507120e3c1c581e302ae090c2a6915d22c612f426f8e990276033c068840d058e0faa045c02f1cce00047508d3f0006013c0308e45226639c474f8499229639e415581f9049e04cc8c9879280c3000c0008ea11d3e00bc733914b1cf207e404081a7042601842bd8e27057a2832030c00300023a840178e67229602040d382131d3e39e40fc8633009e12cc41591492262412c235801d1ce23a9c29b82ab0f460d443de8f49033500be0008ea1005e3a348a48084805f0acc74f849900ba11bc01780611c8a389c0f7908d0115018601a8e7104b2000c0008ea11d3e017409784df005e0204027815920c601e473c80271172018405587470e8a3a9c3a98fbd0eae412c25e8e9904d638745348145021617cc1908ff084d709640238e091b5e4532097c085000600047508e9f009e44c474680fb1d4e018473c863308d2121c8318e451c4e0acc0f7805d211a21fa030c629005e22e41ad82b722d90006001802d090e09ac738812f1d1a192c03080fb1d4e3a7c0008e6705760a5441081f903de206c73c8e451fee01e41d0885b1f8d018612f802d090e000c27e84fb1d3e382475180011cce0aec93981e503de0184722426b8002086e01a8e6680c30564027845909fa13e441780fc800300040308002840b22fc74f4001805a121c73c82c300060004704821b1ce219344558de91cce0ee48b48204843700b4243812f1d1a0174456821b1ccd0006016848704d604bc000426b9cf239c4455819f833e399a000ce790d5e3a9416190c30001086e160812f1d1a01743258259005a121c0018d3f0c82471c73c86af1d4a086c704802b02721acc0448ea30772239c40f90cf1d4e1ba435e82eb0616049a10dce8d0c96020401684870ce2086c7228e9f099a13f485e853722c5086e1608003008e000670e81331d3e3a343258081005a121c338800303f2133400084fd077203ec102c81f219e3a9a0a3c0471c1104be136802d805a0ef4338800320961c62016c0031cf200b40308e66805b39e410d8e71025e371c135802d0006013c74f81471c8a3e341028fd100f20e843018fc708d617842a590a284d7079414a83d90fea3a3210dc12f1b8e00bc016800320963a9c30e805b0436079474f84af209245f210dc12f1b8e016c017802d0006412c753861d1d3e12bc8be828b103a0e247de83dd04dd051e25781ef140904be0018e83010b00d4738402d800600b473c80611cce0aec1518dc71d0639c2030c641238d00b6001804f05860ae41568dc71cce39c47c4864122ba064413f40178efe39c2001c0031d4200b401c801680a340547384017800600b40308e670c8201448ae8fc1002e43247e5827e802f0184733915d0a6e021474680031d423a7c24b80171c3a00b4035864100a21524753861d0e32445413f80a51c8a0d440f2858e810b051c016c0171c3a000c0168e8d1d42086c042812e8437097c750402d9b8e000c75082c1043638ac01680031d42327c74f421b80063a8430e861b1d4e1c74751412f89620e1a030c0171c3a000c01a8e711d42430c03f401780063a8409780171b8e00e625f825e802f04bc24380611cce00d473880031d420ad4715803900ae1cf4456821b0e8e38247518fbd16b6005c75382d900fd086e00181df8d663a82097c0611cce000c75081df1b8e015c3598ea31ec23824456812f0d5e126c0088ea520ea3a320efc045025e077c70441f58efe3a32097c2b50c4204bc05682df1b7e1acc26f8f6d1d45077e7b0814e80c3000c7508e2b00c200cc704819f8242053e3598ea280c3190402880031d4234fc0308dc7029e01bc87f866700fd053e0308dc70c82000c7508e710ff61e3c3c987530fa6051c7468af71d3212fc1d18fc110463a8c26f8e09025e02b436a41478006049675088a7010b199403f406180063a84715812500c202141368e8c810b018424382c115aa39c409986b3225a3a8c0cf8ea480c30b048ce87451fee2b547388fc10efe3a343598af71d4613ec74c40039c56018470e80031d1a12cc0618dc7005a04cc8a48e71006a0a9c73380511056457403d85371c8a079c0aa886f0e8e1d848578d72800738ac0018e9922aa12f470481470f823f046e38e67010a3a7a0a3c4bd0c6613ec7518817026f1aac752400380c2387403186331c5604dc001881708de34fc24384c11b8e3a7c016827b03ea39c404387470e8a)) (q (ReplayFast.packedGroup 6 0x5c25c8e9f1d1a42a442587c51d4e38ac7228203021205643c58e66805f000474280031d4200dc704803d033d00b60018ea1005a3a8c03f80031d4234fc16082a9056a0afc6e38e711cce39e4021811f052d005e0178dc7002e000c1608ea0802f005c40f83b910361a9401d8e8d00023a140178dc70062000c750873d1c3a460c1c38ea50cda0c04738403b80023a140178dc70006226c750401780023a140018ea10c3e40cc3398e8d00063a843268016805f2dec0018ea1005e0ad4733402f807600bc73880031d42000402182bf1cf23a7c05491151d06389c2ab853d0af6320a01dc02f002d00e61a591f6805f000c75082a900023a140018ea1005e387430f87fb0d4a206c8be402f806a399c017836f1d3100be0018370805b000c0ef40198c261a5a001c0031ce2086c74f80191b8e43b474691a304ae00b40018e7100023a1401c8e2b229645a40178ea70aba15ec313853b202601b40ac8d6f0f9a03547c7805080731c4401680011d0a00e473c8ea70c4e3e1c2ae803a807300646e390ed1d1a00b40018e7100023a14054803880a32e34704403b8032371c0018e7121da3a3401680011d0a00bc715871100733a9c86b882c805f39e40018e710032371c8768e8d0cb2468c31a840f005a000474291691d4e14ec85e8e4501820b94862897e805b00646e380011d0a121c74f848b09023a3200cc08b000639c40008e850062006401687930772081200cc0191cce00047428487091e3a3432f8fd8805b000c73880011d0a00c401680390f9100b600c8e67000639c4155805b00023a14018802f1d1a00ec722807b1d3e3eec41a8e991d4e01442f98623051200b4751405180023a1422a884b09ca139c7158ea306f6382201dc02f1d1a000c73882ab00b6000474280310722019440982870ca6115417d8ea510e63a8c2728e99226a165c70e402f800639c40008e85006200bc3ea80398e9e0812017c00300a100b617d80031ce221cc67b4019810a000e01c8e67005a016400c8dc700023a140018e2b02660acc70e91351d1a123c02e865706ea00bc73c4039805a00646e38d3f027204cc7048e1d009201d4880402d807200646e380011d0a000c715803b005a387402b80610f921d3c051808680c300b401c80191b8e000c715866100023a140338ea31d8601842438e79042a198c15e892f1cce04840a440678032371c0018e2b00023a1431191751d3d018e03e9100805b016401c80191b8e000474280031c5600ec89a8e8d091e017404387471f1e20b40164059807200646e380011d0a000c7158d3f1d32128403180591cf2198c73382bd010201d4880804902a6019a040ce990032018c02c8e791b8e0af4001803902a2019e10a892e80c73a6409f8dc680b300646e390631c8a01640008e85094200e40018e2b0076021c3a38f8f105a00ba01cc0191b8e000c71581f303ce39e48318e448033000474280031c5600ec3308d3f2226399c00c8e09007238740318e1d1c123a640008e8509ce0b7c93c87550f8620fc24e8e9e80c7130c7618ea300c63a345a8813680c70004742814310a500e633090c31d4a1ac474c84c31d861aac751401980023a1469f91131cce18ac0378fcf0cc233ac2178389000638ac01f80630032430c183814108a643bc826809f1d1a121c0df8e9f1c8a019c01c406389862e6200cce1d00de3a6400c806310623a32031ce4500be00047428d3f2226399c315866119d60e240018e2b08de122474f80399c4e1d9200cc03f00023a1469f91131cce1984675806f000638ac8318e79233e3a342448e9f05624432001c66104b2000469f80030aba00e400c8dc700de33ac0208f591d3e3f3c2178e2702b2080c6b782e5074e009c45d824b05a616ac2d185ad080202f4117830506f203f200cc0391d3200047428d3f010200c425080191c8a01640318e67229622048b48e7900ea3a9c0f68a690c4e021c3a38f8f08aa13942738ea302423822031c0191c8a00e474c806301171c5c73c406380023a142508031011600b200cc0030aba198403c80191f2e3a3200ccd3f00f2220473390631cf20af40008e8500723a64250808104b211bc02e88791c3a131c00c40398006000474280631b8e00e425b8e9f1d1a389c02e90631cf20af47c9802c811733b415b878280733a7c0318dc700023a14001855d09063a3424786611d863a8c12c8d3f1c4e418c03c8e79110200e415e81f91cce3874939814680c7000c2ae84c31eb23a7c2ad8e2680c3000474287151d3e20d4753402f8e2a3a9a001c7170005006674c813501fe000474284a1010205444bb4003805e387400c80031b8e00e673c82bd03ea19847618ea300023a1424780310e7a1d1c3a28fbd1fee43ec4088e6723023a92017c0190006371c73c866100023a1469f80752186220475282bd1cce00bc74c91351d863a34751848f00ba194487d8ff908e900be8618ea500023a1401884a1027e4a940fa40198006371c73c8d3f090e0064746807d1d3e220415e8e6700023a148cc802d8e223a9a00cc0031b8e01742438e7900023a1474f84710f9a1f547c7874f106a22e475391691ccd000e12c806f00823f3c17d80030ab605646b784870976009c09581131d1a02ac70e8063210a11c2001c06f1f9e0bec3308ceb085e34fc8898e671d3e010473c82590002) (ReplayFast.packedGroup 6 0x92c0e785ad026a023c1424297822a489a14ac43d0876086473240a18baa10f421c8dbd01421cfc1f3920084db09b443b428b887a10ec2f5829710020f8c1f087aa84db245c145826d11e2243c0d581ad054e175414e85bd052a221c8ff833f10910a560d382a9052a0912154c5d5035606b4153829d0b7a10c446f91ff053d0a9e40a81a71106233483f829588320a54045429f867e215214ec403079a0a5e21e843b1e9e0f9c1f48e64852b01dc21c8e88851723c448b85d5087210f42b7873f100a17bc421891b0513108c143c6b10e490a1603d908284f716b4047426f883217444938df7009e03ec23686391f3109b6136891683cf0f5c0f3426d923634bc2dd85db0e3610f421d8e6484d702fc27787d90f29028621e84390141097e27787db0a890966040802708c6154a12bc5670cf5094681e85770dfe0e1a050c1450fd101c602280710141093e2118d82848702740e3903d0e1a084a118c6851f31086e1de821484130594102c09d0421080e2f091ce8107020c1e7820083f3028c12641ef9a9a1bac65141ed8dba280c7cc41e7868a442a0acc069029f1fb47374145887610f43cb41218b8e1b7483d85511a1e14bc3458064814b39dc1ca8e42811f04d486f80bc80d705ec09a40698b7a43f202ec58b1d1d00de20c8c9a801300dc04787110e2e056433a865d0cc2196c02e833d00123b4c76d8e2f1db214fc35886ab1da23b5c62e855707460dcc6e882b31d510026193833d00d20ac415e80a500d6377c0048db8814b3bdc77c8e311d5a1ac43558e571de23bd41b98ee080d701ac71680091d6101ae31a91a3081e0e041fa8f7917e901a677d8f011dba38cc78186b10d560c9c15e82b10a7e3bcc7518de100d23aca02ec0370e221c5c0ac86750cba198432d805d064e0a9c152829d1be238e47918f271e523af429f86b10d563c6c751806986de0dcc1898557180501760478069006e1c4438b81590cea1974330865b0cbe180c02e82a7053a01ac71b8de71e3e3ae479086b10d5618d435c8f151e3a0d4410483731e0d01ae193905d0f9a3e3c0358dcb1bda37bc6dd86b10d5620b46f28deb06e633fa035c56300d602947928ebb0d623c641b78b991c46359470840a5a0ba1f347c78121014a079439a85370a7e14ec2358e34824300a42be812080d701ac03683130af63012090c043008a3ad202ec2a502b1002629f835d001100de0ac8037054a017404780370e221c5c0ac86750cc2196c0908069054e0a746f38ded1bde372c82e86b10d561ae40f387cd1bca37ac1a8882706e61b2467f412180ba00dc047871702b219d432e86610cb6197c2ad83b70af6053c0a282851ca2394c2b186b103da393a02ec037011e1c5c0ac86750cba198432d865f054a3c8c7938327054e1ac46f88f1b0ab607b42b28e54806f023c38b81590cea1974330865b0cbe00dc77d8f011dba1ac419382bd1de637840f6855b0aca393201bc08f0e221c5c0ac86750cba198432d865f0c0619140fc80370ab60edc0a78395064e392c72486b10ac607b4723403780ba0af46eb8ddf0ac60ac435886ab1b9237546ed804d06e604840f78cff1b56189c01b82e9079215ca0fcced31db63b6419385630d621aac7688ed703da374415983ad1d521f341b98f8f106a33fa0f6c55b008215ec45483131809017676c8f011dee3bfc0f68ddd00ba07e439a85370a76457477141f583ea379c1508eb883eb0a7c1558dcc83e73ab415b8ed283df14dc29d846b1ba507b676c8ddd056e3aba0f3c04d1ae5077e20a8236811f198432f8e6b011e197c0ac8717055639ca047c65f011e37020dcc3f51edd023e388871702b21974330865b0cbe06e47678eed1dce3bac77782b10d721ac43558eab1dca3ba431a83a302420d4476f808f1c1506e6152829d1e1e3c2c7888f131d6e1ac435586b90c6a3c247868351074604847828e0d011f189c29d86c9011e2e320cfc1190625056633a8b7a82af1bdc639414f8cea31120a3c51f244105161cc8c470ace15ac785405b8c6e19fc032403580b600d20a1c05b1ae9050602d8f64808f016c023413f80b62e4a09dc05b141d04e602d860a826f016c1be413580b61822099c05b0c1d04be02d8924824b016c48f411f80b62462084c05b1229035602d891081a3016c48340cf80b623f2061c05b11f502ee02d88f88157016c47940a980b60eba051c05b11d5022e02d86ba810f016c380408580b6236a040c05b11b101fe02d86d680f7016c46b406780b60352032c05b0c31009e02d802680c30bac13e405b8a2a228a02cc23104660fb42d1824880af10441fe40518dba349a01ec42b0f4900ee2198d68806b172c46b8f5080631734390402f87560e9c200402d84ae009c16988b722363f5200bc15500be1ca2001c05f015a1cc2000c0031d420004742801709463a7a015c8290491005e74f80031d421abc752814f000600040158017099600bc7388e851b8e00c401681b9061a387439e87471f1e20d438e8ea6805f0004742802d00063a8430f917d0056371c0008e8500063a8474f80351cce095c02d802d1036207c35283b90ff642946f48e1d1f3a3822015c01700063a84015864b1d1a12e412f402b805a000474280031d42187c01786af0d6e3a9474c8b510056000474280031d42187c40e8f8f08ae14dc40d8ff7005a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d619f835b082a08d40238f491fb647f47bd826f02f603643be80270752072c21685d90bda230c40086991e9a20f4452867b01fe1bbc2bd807d06262fe2023c33f01662ca402385e10ba247f47bd923701b20ebc03a40778b16324a03ac0850492091c0938123003a01dc03a86c10dbe407c349868d05da019480686ff0e2e19ba1dcc3cd0b163d3a1d7c5e10866092c12481d101450e8628c8c62816702cc28f833f06b6105411a8f49165647f47bd826f02f6036401383ad19a20e9409f847907410eb65938b250a520e8a1d5c02719a21c341d243a98a2241dc09f83a788f2131a1d2c027027e48121d1c58919f90e8638784ca873f20f48ab4047882a172c0ef80471e8d02ce0ad835b24561c3466f8d9502f6009c0598f7a82b70d6c91581c70af615e481e80770b4a009c05981de8033056c8c88f990c0e00621cccf8522ad007600e801103410e5e536858b19310e561468ebe8723057c187438b885e0f646d1838a871f03ac01342658d22116a131c26304ca0c2a1c5cf7b076a03ac1a58026870f17440c486df07b6407c7f48df686fb10bc1eb8345076a0ea4816422f8a6208ba1b9c37313a50dee1eb911e85c301e417043798d261a3403243758bb21d0c6cf402b88660b3420a835b00560aac05180c31a06092a015c1bd02f600aa1b9c33f18d50dc6205822a86df1fb466c406d80da078a07ac0f520350b9621182e486b710546ce430b85fe0c2a1a6c8031201005e211841d18b10016002801680070014001400f800a003a186c0050e750c2e00287ac860b001439c4301800a180217fc0050e6d0be6002872c85d33f9456242e5883e3062170ccb90ee6078216cc3c716f10b0e2eb8900857f0d1425642a9907a338214fc5930b3a1bac6a685570d0a46c20afc15f053d036e8fe817b1ef648dc15580db01850a7e03c81e0851310b438d82191e9a20f41cb87a8845f060c69a41b39f161e12057c5df0e36108410c840306863354928889f0d361ecc0d98f4d0f522294057810b0eba0b2a002c005123502862ec85eb10061db405042038dca349a002c8f1122e175c00285bf087a10ec90788030bda210414441fd869a2e120ddc6ff0df601920a2c2d3019d028611481651b5102563498720811305946fb40598a4235aa023c22f032a0164023808b00ee080a005c5e1010a0932002c91710ee00140fe8089000a07f40dd800503fa025405082c30bca002c21b843923fa3dec0bd80ed08f239ec27e8e86814307f404a80a10017002c09584370a3e149c73e40a1923602540a2851f0bae1c6c21e843b0bda02844004145a3fa071c7bd9237245605ec059802708f2478c6ca409583fa001404a80898112219204ac91b03fa001404a81bb0bae1c6c42a91ff05b23dec8fe843723fe01ac13784791a4a05142748db4812b07f421b8439012a002c73d40958832174421b843923fa3dec0bd8e7b04de2d6c27e809524861332005c4190016185c14f8df6852b072c14a4095812a0a567bd80ed81b603b4013427b826a3dea0fec91b000a07f48f2886483fb161c2c6827b0832069436e85cb043a244c2968d150aa207f41d284590bc222120fec8f10bae1c6c46a81fd120909ee20c81a50dba172c7bd829512263454693827a852b3d848e088fe83fb16f40fe878485171164290907b0a0d09ee21682190bae1c6c21e843b11e2235448286150b7a480a0fec43d0876200440687ab0f760f9c30a41bb9226160448740fb846a482c1f783ed01be034c15f40b7a222039c2e78d8f02f609ea050c7ab04322222006c00d2456061c0bd82b08113162c48740598bc214b42e5821d048e183405b8084801b071c914922b00b20fd41f681151e8e3b1c09a40058142244c170891b122e21dc050841905ca23c4002800d07fa147c42a400d801a34542f7880d0f762354211861510c900362f7816510061f8c4878437087a16ec2a2400b809e412c8ec8f98800b108c0b285d70e3610dc21e843b000a002c2de85e71002200c3d587d909da1a147cc80fb1af1002e43182a90bde24244068d150f761854469400582ca24142de85190a2621942eb871b052a17fc006800b000a17ec2f58c73051620141e383d10ed21be4419874f0ece02240dd81fc85cb47f443b42e19236245c43b91fd0bae05940c5890f055310dc21e82a8853f2d6c7cc426d8a6a07440c0905e84d714b436e8d7d0349028643b8917053e241405088550baa10dc21d85190b7a09ac7bd40a184da479405042df837e072409a42bf997e0ac40618244814309b414f82bf23fa48dc0bd82c305be0b8444682b91246239438d80a085c347f40b28437087a10e42a287e10fce36f444491fd02f648dc15c891b0dee238216fd1fd02f6059491b8437087a10e4490888f0a8a0ae43f0892911d21f9c2ed86f70ad90b0e16c89210b822432050c6f701410afe14f82bf05860b662dd85bd12110b0e14f82bf0bba16cc2ee8219087a10ec69987aa857f177410c8437087a10ec490890d23fa09bc2e081650a8a1f8469487aa853f47fc14f427b846e0fb415882450c1a070c13d80c28563045415842b9a45a0a5c158c111004d0ab60c582351b1e482c1f780db197e030c01383ed19ae0912155c43301460912154c5bb0a8a1f8c7fe42a787b235b214fc29f11e109b61368864853b0a5c21885cb048a) (ReplayFast.packedGroup 6 0x17842198cb904e20f6c0e38cb703f102be02380ef1e663e8c00092130bda200420782c30dbe0a9413884650a520f6c73e8e7503be02bc1a685fd202d0dd62c58a48869b30fc61d844918710b0e0778f33058504160828b28858700044de80ef0d820004023851f08ae1b7c7d1839307b6227465b83a300520b3c161837524260fa446185ed0d32200441e87230dde1c641d483dd0b4e1c7c34142c38dbe0f6c65b8029059e1b0491581c705861bfc1a643a38a5211940ef8e971cfa405c29d8470872703bc22b805d80020172149c6df05250bb62628045099909c6000904103bd00a64d083db074900060008047067e4164077840f0d823ccc36f8457054a14941c584731d2e00a471285ed100209c41ed8cb705da1a3438f869306f206ec23687191cfa0ea432f853b08b619e44eb42ed8dbe416480f8e9305da1c2c3598e9085db168c2d28e9708761c642ba81a7226211f473e853b12d109c6023833f20b238942f68801107a03bc20780010dbe0a9436089c71bb210f423e867b0cf2069c377847708760de480f402986a20b6c21983af245200a4139843d1cbe2d6431486b90d8a09c2152c3450e0610bc1eb82ed22720a4e1c08d5501f9000624c80ef08aa0f6c4d08047067e416444e80010e121c2c22b8cb705260e9400d90270a4a0e2c73a8e9121ba39b2149c52920ee077c1d184688003115444e800101de11541ed833f0a4a0e2c73a82931cda0a941c9897288e714941c58e8e88ab115422b80ee88ab0cfc292838b08aa3a3a233ce9b1cfe2284744446588ca18f423342c388760b0a1d1c4751f860e8c239449b81de115c24ccf3301dd115e3608d4d08ae17246d483790752066437f84771f9614942bd90f70999117e22f9106892f1b042968d4d08ae0de423b90a28927108c20e8b22871f1074629434d86f232d2161c3a90e3104262e68108850f175c57340ef858626f402382c312a60a1c077834d1c4a01446d489cb02ca21d43c2434d808e0e3c143c047058641644d4895313a2170c3b5876d107a200c4ea85d708460a1c2f642c381de011c19f84910586124c5948acd0bb216fc24b876d0699125e737905518c612560b28d3689270b0c023838e8587011c19f849118d22b342dd85c30eda200c1618c6e89230cfc610448d8bae2cf2242c41d1b0503be0778db7008e03bc4a989a908ae27144e88589090903be07784578a5a172420b86dd1b5206947b391ac81df147c02380ef0a4e3a3c19f921308ae122e2df85bb159d115e2f68c69100616243b684568913170c6104105820a2fe2243cc75184e170c569445798ba2b242e18c1c84a3071c2f0825081df011c1c785270a3e3a3c02385270a3e0cfc82081c701de3cb47d18c5b0b12115c238d15117f500ee166803a81df3d9c34a85cd08e2486c282850b01de1e32242d1030b850dd65978c6717fe14641ba448381de357a1c7c483038e0e3a241c52d09060e3e20b838e89071b742e486688903253c2e189a488fb17642f68db1100232744d6447593ae45444cf4473933245444e444718e123d9a04ac4170db6025222bcc750652305a1d4c4170cea1c441bc872081bb0ea406e8026875b191c4aa894102d626aa1c5c51713950d6e263863308d90d0620a802703ba061c11c425ba12a26ba0efc52920ee3a3a0adc5d912e902be83b83ad1655011e02389d5008e3d2422b80af1a2a1b7465e825a815f011c7a485d713961e140238f4908ae11cc0ef815b068209bc1ad84230bae105416d8801107a1c9423882fb059a02bc0e683d91ff63714217838b0cda3e6c06c837905e911ce0238f4908ae11cc0ef415b8682056c23943418dfe0d02239c26f06b6096e2eb89cb04b611163dc87df0f090d6e2e8901f0dbe0e1c36086930d1a271c1bc81bb0cea11dc38c84cb0af60d6c87b426d877e3d3a0efc1df08ae011c7a48fc50bee20343dd8c730dde108c6ff826f082a087416d8525139611c417d82cd04b6056c05781cd085e3f347fd8dc5071619b406c8379088902be4b389a913660efc057425b884626a430a893e83bf115c0238f491f8a17dc402876918e61bbc40085d70ba2105480f83870d820de412d8f4703be05940c081dd08fa15ec33c81a703b624b40ff83c712bd096e13684231bfe1a6423882cd0866339c12d44718d3e2672237cffb0efe3712235c423100233144064469939a16244e1445b92c616244b44457808e26f222ac93f0b16274221ec9430b16275a21dc5a522390ea61d480268873108c30a4437817a486c26e81ba87fb108c1f4c42b206d0f9e840871907ba3ee21f1c65f0e310f861e48a43077e28da1eec6750cee01921a0c6fb0e120d020fcc43303f10f261e383cd18350e3e6c9838f03490ea645b8f70874311dc032438f8d261a340dd435b81d601046fb434186f23e62176c1cd068108d6201887c83bb03641c740b3869635a2023c04700fb0cfc6374047867e011a03acdf9190d011e03a80471e9247f47bd80d9016601ec03e81238b7a318a059cf4900bb14941d08c6900ba292203ec12301660e846a781a7114a03fc21685d9118617b434c8801107a19ec5248bf90dde06a42bd8c3d00fa3afa091c5d9197602ce7a6880100d2318a03ac33f00e9021628c8c8a80eb01d41ad8415046a3d246338c7523fa3dec137817b01b20eac630852903b9)) (q (ReplayFast.packedGroup 6 0xb6203ac14115ba0504645807507e605042ed81e9166a10cc2f08249075e48cc000845f0ae616da22fc5bf0846360c2eb8cb31bf2163463d84ef066a269c22f89d080eb050403a8ae102820fcc2ef81191a1a176c03a8abf078e10cc68881d70b66169c2cb87b90fbe175c6fc857315bd01d61f985df086604646888d0d0bc2176c0a085bf00ea31341e3841d1a16360c6478c2f092e15ca03ac5db0bbe0fcc21981191a22075c68681410bae16cc2b985b700e9177e2ed814115ba2cd40f4c4070b7e176421081eb0bd63d3c0f48f7e8bbb10bc1668417026e0dd40cd45db8282318a2e0c851183d16de401880d0eda1eec6849159078e312a27ccacb18ce2f0c63285d709f116ce1668cf48b4f10142038a9c8b2f358c19b8bb68b27108420282d888eb20047a68475066e2c147f28bb68b23286c49e922113d115de4338067082e3ddc27544ed818e381a0a0c577066e15dc0a0833f09d9163e2028403130915de0a085770afb26f41988b728aef00045e245758bae31ba0a0c1410bc243e41f945738bc2087c29685c90dba16dc3348551203e18e433f86968adf0f1c3a545659776342454c41418aca05044fc456582821594528833d142115960a085650adb287419b8a488acb05042b28801107a19ec37783f3199213922b5c37120aa05c40b380028acb17642de8da50bd91416203846a828314140a0455f867a2bba0a0c1410002156c19c814100022c1a2adc95b066e2582282c14106ee05042ad80010a0a264c19b89c08ab717642de85ed10023d347f2880d0f7620f40a0800107e610b46a7867b034e1bbc2ad855f06620cdc5b9455f978a2ee430a833d06f62d122adc1410002263c19b89bc8a0b14145ef44e5907a3d346a78d39034e334a234c42f20210a968f08df6828311a40a082a5067a473419b8aee832b06540c18113022e009a234c5d90f0a11a4272833d0bb220047a68fe516d5139623485d90abe2002234c5d90f0a0a9421085d902820fcc400880d1e9a1eec2f882410c2a069c07f80e50e060dec225c337067a2d12072c42f043a105416680e51ec50a960a091cd178a07de1998b7283e30a946cb414187e605040f881f709ca200c3b6844b066e29c2225cd091e8a1d340b28da9161107de7ca87ed03ed07c62ec84690f0a10842ec8801100620347a6876d0f763f942f88615034e112c2ad81f108db0cdc54c41f18e0607c488f44698bb21e142ec880110063d343b68fe508d210bc56688030eda2004236874d068a0f5c6668bca8ac70cbc54441f1877a0f5c9288405152d05060a081f109cb12343c241f7a4261e120f8c14103e207dc2498a7d101a1eec401876d080e34247a2843502ca0f1c6d48b1e83ef05041f9813709c907c60a08b28826f0f5c09b414187e617640a0878483d7101c0fb81eb24a21dac0f88c9c828317644008803101a3d343b687bb1fca050421085f10482112c07f8143158105062ec88011e9a3f942de8c3d10061db44008cc915a6050c4288117184e05043b9455f9e9a3f9461e41f79e8a101c0f581f724a1156e21086150aa70cdc54b446d901a1eec401876d10023d342de846d089617c222ac45515a5153e27887d91d011396401876d09c9152e428874d176515264288c1a8a77162c64345158b7a1f7c3d891e88a0b0cc45c544fd88561c6c6c544f99bf21fb48a244ef80022f4a276c001131d139e4ff858d1665139658d8a7d07fe27e213bc6ed033209da26ecac70e9a2efa262c5d9036507a60f4887481eb22dc07a428b8b8e0a2a0f7c41303dd018631d806083d716fc0f544c18baa13021c5c51f1b6d0dde28f838a86d70ddc1b542958b02330a0e0c1c10529124e2108492898700041b941fd8dfa07f2038c4b500e1018e4058062827310bc09c44c18b7617a225fc421113d12f62eb8678826f103c09b44bb8bba1dda259c41f0846108458b44af880a3d3a255c0011319129e2c58ae289431fb46fc4085810a27521f9c3f308b612821f9c51707e5115e1e38456894b318c2898c5a89471d345e244a187e6126e28b8c6288ab1d345e543f388aa0fcc24d449d866e2e7224dc33d16bd12662df85bd15550fce19583f288fb16fc56e444b880e3d140f4925087e7048c1f9430b889a112c1854475948e3f9461d44738ec6003a238c5bd0b76296a14cc2c7053111b63a68851174d11a67668abc88cb1014671445b8656302222bc4071ac511566318bf90b7a0fce8a88c6e8533103410b834305310d364ce869f13a90a0619c8bc4809b0a0402680491bed001e003834d07e510f64b78979130200a62de802887d311dc33a83e888771a7c7be43e98dfe19ba1d2cfc10e920bc217fc10302020bfa1a6c68518510ade02280410aa500e60e9803883eb397c0fa8de505423b420fac2b7210d07ce1a681f503e50e8e2fe8e7687273a4473e8e6d118a386a1bac2211f6d0d360fa8dd685872bf48a88af0854b0bd431d82ee83b70a340ed87f281eb009c0ee80bc81df1a7c59e40af8eda318c610805d9cde2b32023ca4314d6356c4f740298a2e4542000c49b000226f416182cd000203bc20780471e661b7c28f82a50a4a02bc02e89a107b632dc1388e971d1e00a400d8c690a7639f48b1846d0c7240343018f7505ee418407a831884e317840e381f883bf0dd463440af81de1b7c79982c3015e) (ReplayFast.packedGroup 6 0x514055829f0baa161c2f58801101a3d343cf87bb1c060cac0b6895715062acc56382cd086604641e3841d035a0c3c6b1828307bd05b62f588030eda103c203822b02da02fc167841b083a37d424989b718ae0b3408c821f1a9a30540f842cf880e17ac40687bb086a0b0e1e883c716dd0a7e2de80ab15da005c62c8407078e358c68587b50f7232643b687d90fbe3d140b28517053e1e12055c3c9015617542c385eb10061db4161841d0a922b1a161c5eb101a1eec30a8f4f080e2aea055c017015505162de8145068a325c2ea85870bd620044018f4d0eda380c1618445150633a455942c386462a4c2f581d590061db42224193868a10c410f8d69059e103c1688192828b325c57385bd0baa161c2f588030eda214461a40ab986e360c576402d811216f401784ab028a04ac28c837316b20cd437b80ab05862ee401780890956051405582c3067604ac1b98519066a10dc1a28411043a16f45ac86ef09760f5c57784310fee3f240e781d5005a2d0a161c33b0b7a1464095837316b21bdc5b58411043a04ac1b985bd0a3212ec1a285d10ee60f5c36f901f19de0b0c1bf843100c102ae0448145015601a4401876d19b20cd454f40ab81120514095806910061db466c802f06e616f428c8b590dee2b040448145025601a4401876d19b200bc1b985bd0a3212ec2558345086e0cf45378ce9150d00b683580ab06fe476c6aa802d06d5051604484ef05d2051419b85bd0b0e31cc37b8bb889c702ac6ab41398dbe04e480f414589560d1404482e909de138c2de85870bee200c3b68c730dee05145dc874d0ac509ee1fd83f10701051619b83450b7a161c2fb88030eda31cc377814104f6104c36f81e707ae35540b28e6914e22a543fb814512fd13be1748089005e0cdc5ee44e38ba2138636f83d71aad11167a2843d82ca079a174c089005e10f42de82e90b0e31cc37b89b30b7a161c63986f7084637fc34c814104f60cf45ab82cd0bc62bca13dc5bd04f50ba64e991cd0bae11142eb85bd0a2e1e147f9915110021a642708f4d10da138c1748a8089c707a48ac83c7164113865f88457156110f62558089005e138410e8773239a0cf421e42c38b7a0cf428b82c289c316f427085870bee200c3b68801107a0d14207833d22ae1b7c1eb81e71aaa059473485dd150d1386014833d026e2d8a255c089067e12aa152c0bf09c60a92255c089005e12ac27084ef067a25c2277c58709de14ec2028bac8a7716f421185d71e9e0f4419b8b4489df47342778407156d13be2eb85bd0b0e108c7a783d116cd138661984ab8bae111421c4089811231ba09cc97f07ae1a047d68cb08113022409c84978afa2f120c1c7e509c102be4c4874d129d02262de802f02720dcc0a080af137a14640348801107a19540448c3d082a08741eb83450ee633bc13a818308620b440438fc9227201e40e788b712fd060e8a88b0e811300bc09c8373137a01a4400883d0caa30f409c802f06e6161c05789bd00d220143b48183086e2fe46108b73086208741668d690696020c04482cd086203ac0ee80a31aed06868158d7f0341060e2de818306e502be2de802f02720dcc0a08587246217ac4008803107a1db432a8497159a34140b280af187a079e36f81e6892f16f44a78961135a214410f851722a226943b9899688eb1bdc2b844378b7a00f21f9c5251d1d09ee2eb8587073217aa09ccc6f0b7a00bc2eb81390a2e31ac2c385e703b7200441e81da8273175c09c85bd005e0fcc14b849b18d6161c2f38801107a455c5fc8cf3039e09ea1f9c5bd0306145c2eb85bd165a1e148a8880117fa3324170cbc906662dda0c9c3d70dbe09d46aa8087019e44e209ccc6f032604e42c385d50b7a17ac400883d0caa30f42de85d50b0e17ac400883d22ae2fe456681190366050c5e2423d907a455c5564193805e325c09c821f0b7a00bc2eb8ad10a2e06cc2f691511792200c5fe876d0866046467982cd10a20c3c1708c24827316f40178b41032631e42c385eb1002200c59781391e9a1db411e907308aa03fc0a18c42832700bc2de819286f7195456041d3a46e074a0edc6551879074e81591fc832731ac0c1cb29028310b489d4139965e2ffc01b8c7880eb175464b4037885244ea017c14114b200bc00085db00ea050401b81db0326060c2028139067e273a0c1c33f095504e62eb8001030604e20c9c4190ba208742968d150dba36a40d2845f0aa248f434b867f0a9a17840c981d2827304e42c5833f1399076e211841d189904e67a783c7092d00de017800100ea0fcc20c85d1027210bc10e80371ef61cac80482d31b123f3429681a5247a365a017c4ef07e601d401285db028200bc0ed8bd9080a074a0edc3f3028201d42ed84ef005e00942eb81db080a117c5828d1508ea37e45ea41db828201d42ed83f3004a13bc0178193989221ec59a402f804a064c09c802f006a0cdc5ec41958a3617ba01ac5d708be30b41e68035030716ec64340358a763d3a017c4190ba210bc10e852d0dba36a40d281fd0306422c91e8697021e19f40ca8319051a00bc01a8135086d074e0c98b37189a176416c41938846108459b41398e0610bc10e841107ae04e41a286c106f6076c835806503a602ac31f8193004e0dfc169836a89df473403a449793620cd45db445f880a100c5d543af8842))) (q (q (ReplayFast.packedGroup 6 0xa7c2508aad0b7e07a42f985870b1a2ff41018bf48be7104c2e685f7203d128625081e90bd1104601680d10be6104480e85cf1e66407c14f8c0f0b76162c2fbcf3320e6177c1a283d709650a7e14f8b0e8be73d2418d45df8bbe2fa22f2c1b71b6112865878a2517f617942ec84a08bd30cdc54a45e5944a2e5c5fd91451551177e19b8b9481d716ec60740d181d603445fc434f8d7e0d3a075c0eb01a23082233c4671cc1176e40182948b83146c62d44a38b0e16341458c5e83272ed48a28c3e82c72b8c9128bda81d703440c980eb18de058c91885db09463f6c24d85c122ae21143ef85e70bbb160463445db9e6617161908bc48b83058c63540eb8326034463780eb137a16ce2df803c81d72b340c488ed0b4610441ed80eb16ba0fd468d419381a216cc0c98a49005a015c566419381a2064c0168f33063516de1cc888a8b67034452485bf005a31bc215869f22a237fc28d858b0b0e316c634820318d5169e32a8a388b2f48cc63545958b0e160453545638dee127628b8b5881a303441958be6857f2a5c5d891e50b022eba068c32b0ac612742ca859701a22ab425182bf181e30448488801107a0cf45ab865516c9165e0168a288b2b058c017449d86563ccc24e457d8a2e2b722bbc74d144106562c68194830b175453140df8dca14c40c2909281a33d6c8f880df01a603420b1c163031a058c0e38097041915ce2028a9e8ae31bdc27b4275954a195454c4247867a25ba105c40f07b6087c21883451c3e09d4168808681d706248f888ed01d603642d180c3048e3574105456f93ae19544da4563867e0cac4ce451d866e2f7a277c6e51a3d0aee2c6851c84b3171c12c413b8276152409942afa07213ba0dfc1bf1afd0a8e1ec8210813302646e78ecb055e3ac2150c3ef2175026604c82a30576377a04ccefd05423802049c0990126009a2afd16904fe025c10a4163a456268415840d1818616942d18249048e0fd408a82b101a2058a2a6c0052255152e04b8f6c8a930d2c0bf91d289fb13f4420453b8a42252a135c5e104d5143616e87a889f3173427044ef8f7a47ac28644e582e6000a271c16519590426348810889c30d1427044dd8b460932026c4190ba2479c02642bf87aa10c415f425184a248aa267c5a321f112ee1fd82338692365a0c3c1870465124e2498c6c801f1e9c00744b38e3a344a16fc3d905be084a257c30b0a890aa615484e4895733cc2198119037a070c2bb44a39b1a0f6c04e8f5482fb05f40c6802689270cf45c4425584a609543d4427384e6009a23ec941066a287a23ac32b0642285a234c9db07962782232c135046d0e461c88d6887a30efc4f143c98b8a3cc21b5c337067e24c214ec33705270cf450040b3859a10bc059424f899e197c26341ad944a0cfc4994193865a24e2063c193018e03144ee41939256033449841398d3e28a201ac51f133500b60168c8b006a00b40178c891892022e2c385d7084e1bdc0d685950a0100d612785d108320a4c14e8035032604e201ac02d049e0a4c14e82eb006a0cfc4e5403588464734045803485d700b4631429d805a318c14e81e702ca0bac19e8af885d7161c0a083d11be50a760168c2d005a1e1c59a4293849e00bc1b9802d005e47345eb8333170d093e2328587005a093c10f8431053a104c1a2897f07ae064c17584f91f460a4c8908c72853b00b423e836b100620343b687bb079210e4616424f8b0e175c12781e702ca0a742df8a7b159606ac216877b07a30f442bf429d853a05041b58875164d093e12785bf14f62b2c3c38ab4849f0a740a08b27049e2c62232c02d086d0bae6a686eb0d020dfc1758fac88a7147c4b244458b7e050221bc02f191106b632a81ad08e9107e169802687931704565429d95c2050453d40cf89462b32045c297053a0444045828500f60fbc06f8135019e474a0c1c76b0ede060c3d5436b8baa3392161c3370abd0a7e19b8afe839f145c0e781b28093012422941f192aa1d344c841cf8d1246fa0b6c3c903e2358c19a8bbe81130b4c234402d81120cfc01640ab89661852016c0ab005a02242de802f039e05b414f8c970baa161c2f58801100a20347a687690f76380c1b583df0586264c23289b6858710cc2c38119048a092c0d385a311da059416181fe87bf2c342328b2286d737d41c783c706d50e3e5df831d17e50dae2ea85870bd620143b48f4f080a2efc0d68d16853f07c41e485bd192e17542c3838f1e9d07c620284031765073e055802d011200bc0b6829f03e20d1410e842f082241ac2e883d709c5049608c90f9052e33cc2d185ad039e023c09241f182da16f464b85d50b0e17ac4008f4d1c0607c41b58993063a268a1b5c2970ba23dec0698124853f00bc044802d015605b42de8c970baa161c2f58801101a3d343dd8e03053e0b3e4c9832f13010a7e14f82cf05d30464679829d039e3622167c33716190a7e609841f063a18545d941f1961a0c7458b416da39a051619e8980815700b4044802f015604ac1b985190a1e200c3b68cd915cd02ae01680890b7a00bc055814502da2bb45638aa50baa161c1e3841d095d05b6203816d1982200c406876d0f76338c26e416d802e31642b78be4828b00bc044802d01560514552832f152505160168089005e02ac64b85bd0baa161c2f588030eda11142a540ab8b7a) (ReplayFast.packedGroup 6 0x75a054c433002a091204fc01f005a185c0178351064e027c2948fc3014e02a408e847f06e6187c7978f151bfa123c79a40a9805e029c01683730c3e0c94797893d1282112449d409f803e00b430b802f06a20c9c04f811b023a14940c280a921ca097412d891d204233a419c8591018e383c15e8dac84b73e0c91740a986a20c9c04f811d04b6007c1a88327013e149408e802f0dbe02a4917427d9f52427a054d1631f7d027e1a88327086602a413e8d47013d09f6008825b8dbe096a054c01f005a185c0178351064e10cc14d852504fa02a418790ad06b6149401686170992458c78b8a0881530b3416980a9196203dc8b1812d099224bc8568d0084fb1b8c3698f8304fa0c3c85684c684fb0b3416982d504fa03dc1ee812d1e2e24ba14dc01f005a0d441938433043e004429286df01fa347467a812d0ee6075e4978333126107465b48b810116281209ec4331a420912005c119086634440eb81d1001604cc30740a987f60fc405440fd87f60fc46aa40a98c6232a200fc21f06a20c9c00f877309f1011619f8940803f0d44193801f19e643e402b8611004a00542d180fd008a1c4c38b8413203e47bc1c2834702be081c68c8ca11956160c8ec8466808b1b7c80f91ef0705007e1a88327086604f438987170e1a3d9c2e6901f06220914124811d0b5a17840548373003e226487280a71b32011428384b907d2389c15a401f886609242f084a90536007c21f85831d361abc74e43118b9a407c348868b08263d9c1a883270726047418890e5014e35646cc8d6f008a1b04032847707d20ad429e833d137e0cc45e342b59d360ad473043e98672119c2c5897d169e0cd45ba431186a20c9c1c9811d086612a42598f8d003e0c441fd83e9002a3f1c8f7838487d31b041f4806489671dfc293838b087e2df474744a99956149c1c584a91d1e3d74820439386a20c9c219824b0976178400a8d59021e47bc65583850a4e0e2c8ec8fc71d1e01e41c9413d86a20c9c21984130b9a3ccc80f84b30d161a441fd834900ca04f4330865b062104f61a883270dbe10cc2e6901f1e66104c2598691097604741a380a304b60fec345834900ca3ea409e425b9b322faa09ec6df1a3a18d4293838b095204f473a825b137118d62e68cab203d18ce6aa8d2c8c571b7c20984b30e320fec1a486490e0e19ac18c46298cea46d433083188c4b27b453685bf194d188e6fd89e7148a13d452b4621942a195451145a78b4e294230fc5810b0a295230ec10f195508ce13e84b3196208ca30dc0f90b22031c703441f883e33d230cccf90ab10c4e20685bf0451043e856810f0625185e28b851f1279123e15e848f1409185614a85af15c50e061c086ab0d5e3cfa1c0cf430d663d0203fc433043e41ac03f83808c270e2c7474339925e0ce4500410f861e3ddc7ba8665021d184608c8433043e0b34207886d01d23054275460f85a63dc2306c52d1a95182e28f89d48bef17dc4fd4609947233c4528460793ea25ec51c4601865629222ffca83011629d22fdc5d109c117e651d8cf114bd17de51f8cf114d5177e58e808b165d16e6595914514ed16d6016878514b5139651c8337142912be0d38f5288a700b452e43d38b7e16ec53f43c9805a27f2193c06306560c9a1d4c5ed0f0a114a193c24700c50a7e0168a4c848f0c9c5b941d58a362cc20e6d15718dd064628f896680db147c4e8400f880e16fc21085d90f0a145c4008803101a3b547a6876d0f760cf42f8897b079210d402f81b107a602b4065800e80c7018c5f340358a2e00d2031c29f01a201b40e6840f07b61b7c799824700c606442dc85c916da36341a483a9013a081438c81a723da1bbc680903f16c9018e2da8f33093204ac12385d917f2018c0ea85f7095e079c0b28f450ed61db441e880323e61ac42f644af8bb212bc3c28c0b052a3032257c71b080e10842ec82191002200c2358f4d0eda21ac5f78bf10be209047a28f31036213920eac4210bb2086424c8871155e2ac45598aab03aa160429582950e36079c7108f7f18e637fc732880302ca017c0d886f10dea1a6c05887e3095d018e2da8f330932018c55685f70e36101c21085d9043204ac2fc8801100611ac7a6876d10d62fbc2f882410bbe3d122fcc785181117de19e8b64848f2c3c19e8af0839b0a7c40480d1053e091c0e68b128bbf3cc40b98169000507565598cf1154d07365fc81d50bbe2ab40e685f700c71b7c20983db068a3fec3818dc51aaa0dfc03187188bef101c2ec833717362e545d1846b0f09073636f841300621a4434581cc83ab17cc2f481d5066e2e7a0eac421052a07542fb45df866e2e820e6c3db0d8206ec38c80650cbe07342bd81a70be23d343d985df0bd2370c1e28337168517de2c08f7f036e177a21ec0090e31091e906829e80db0a7c1ed80d10636103c000824703221b942dc8d2b068e083c0368f54848f0c6c06885f90bf610f4123833f087b3ccc2f984c3132e2fec5548bf7052a031440088031e9a1db42fb843d044d17ee2618b0f12ba2c545398f330b02101c58888b507f117e618d8387053d17de261897b0002265419f8be8882317647a685fd0be209046f18ca7035e10422f9c5bf0b762aba0e6c3d5039a1c141db866d0af50a7e14f8be6894310348a384ee882300cc001429f94520344208802d1e66)) (q (ReplayFast.packedGroup 6 0x19545c8833b0161031e1ed85e1038e26840fc818d1ace0e0a058c45518cd02be6258ac319b230fa04cc5bb052a14ac2a14055815e26ea00ac09906a20c9c09b809906a20c9c02a82cd1e76064c00a80b1102a11c406385f70b020a544008f4d0c0e055c4bd8a3c818f00bc14f833d141902c601780570162043c08480c7023e06dc28b8db0821f02c402b89f713fe27d42b189f2816300bc5a083c914ba0a7c5208a6d13da14143c2405581320d4419381370326057c30b801506a2026426185d500021b7c0cb881523fa3dec7cc84710bee05940c080bf03ba1a142f685810a56130402a880110063d343ec87e30c0e151431381570212043c4bd8ed509e611340d88861148602c4269830d20fa1bd4378830082af27fc0ab89f2832f185c2ea8057032e17b408480c710023d344bd811e832f27d419f892c832700b40afcf33013104c62ca8396821f17dc72c842d084a290a053c51b0bd9026600a80a7013217ec0178b41005a043c016802f018e04243c28801107a0cdc3108a20821300b401785f908a5026600a8351014e00b4087815f0dbe104c084834507ae32a41a88327002a029c0af802d021e04241a286df08260f5c1bf8d55085e175431d8631203e353469685a906fa0ec41848381013216042da4109805a00bc2fc80c70212047e430800f13c5043e4fa833713e10426084810d866e288a084ccf10279031e3048a4c814f15b42e684e1014e205485b8165018e042408683371771043621085d903520b641e38c77080a0cf42c58b4e821330f42ec8e191e9a200406fcdf918d1031e00a8b29002a0b0a053c5cd09c2029c2ec80c701be07a423684210ae60b6206fc0df18822af42228c4281bf037c5688cf115a5037e70c8f4d1002330463540c7814e173427080c709de059406f81e901fb0cdc54f40df987a38645e280d78ef21db41898acc818f17640638df918d207a456185931541031e40088031e9a1db470c80c7066e1592063c1931579029e2e684e1002a029c06b80c7167633042ff40c79002203441e87bb018d035e2ef8b2c818f0f7c19b8b0b0caa2c02053c015091a17342708015014e031c10181d50bde17b42c685bf14f1031e6fc8b38814f20343dd80a716022c0c22b8a70814f200c3b6833714ee16e42df84a0813300bc5a0802d1002200c3b680991ada297c4f781b31445027e01784530aee27b204cc9f713b21d344f8408d8b7e488c113407985a6044c26d80d70179012e2908fe68083180c3028108803f149c309401586a20c9c00f8041011a00bc00a811910da087c3b982cd018d0056017821f0ee6103c16686e50866026408d811d00f20da417780150d46047a00ad0210332005402582490b5644ba03cc11d023601e4351891c80f3103c1668fef251a01e204cc21f0ee6029a046cf33008101e620782cd0866087c053811b023a242a02bc5bf0b7a27a2020c05706a20c9c020801f02321b942198d4d0b92432c84586971f5618ec2f1819f19623f446a2923c80c33584401405780f20f5c1a88327003e0104098805702321b94219823b043e0bec2098d4d0dce1a2c06f870d0e2e043c25d87fd083e1b64200806100ca3dcc148816500ea33cc1de812b0a6e069c1038cab013e140c27f849f01fa023404c85f5104a1d5c08640fd83a22dfa04fccab029a144427d809e80eb175c03a409f81fa188c0cb858513ce28142df85ed100220f404f8620832f189452640fd81fa17b42f785bf0b0e163456c40fd900620143b6876903f607fc795858709463d1456c407986a20c9c00f804108661b9408c807908263534373823280f3171c231819904ee03f403c85590a5e365a098c60d001501e623181991a3a3522020c01f1a9a0d44193804116aa065c03c908b1f5623240f74079832e07b2020c079005e00b430b8525030a010203cc01f0b92353420986e506a20c9c219821f09c206741b981e101be100416986c703ae1c5c2c387fd01460aac01391ef01e643dc03c8ff5026224ba0ebc6c703ae1c5c35b8e9a83c3104c37385c91a9a10cc1a384bb023a028c0f08463033218620ebc413033a353437284330d8e037c38b8e8f0ffa149c05182ab21ee18720cec5c9043e09aa0afc02d005e0a7c09ec337144102a67d58318808300b430d401f86a20c9c020801f015210cc10f82cd081e305408c886d09d603843b9802f061e199c35082d11972057c15540c788660c3c333821f082610040af824d0d42168c865901e81530d44193804101520464209897f027902a602080a9003e1b7c0178351064e10cc08c810f07ae0b5406382451f3209bc8fe80c10d2e18bc2658316818f0f5c08c8433018e180c7ba819f20c23f44008819d049a3dcc2d191ef203d031e16a8697099e407a054c6df06a20c9c08c843307e20fec6898f991aae18cc26e40a7859a04f204fc5d50bda200441e832f0b4d010600f802d005e0d441938617013e0dcc0208529014e187c0548dfd023a1c5c23f8f811e720b045024041803e00bc04f83d706a20c9c21980c70a4a075c08e90e51b32010412d8f7304fa1c5c176425b8e26027a0ebcd592135031e00f802f013e0d4419384330152047429280c7005e00b430b8525059a0c1c9179163200a0ce2063c27d0e2e1332054c09f07ae007c0178351064e1494054813d005a0b3416980f7025a) (ReplayFast.packedGroup 6 0x3dc42b8c11030e0cac620418780ea0d0c0c38c7917922b4420482172049061e03a8403077e335464b40f78a5a094205dc00d002e049c06880b7017603dc0c385bf1581061e2ea8c53030e311207bc0f70b3216fc1958ad3030613f454d40f78baa0cac07b8bcb1782061e2c2844281ef03dc090c58518b503de163840918de1a7c6cd87268177003400b8bed001a005c05b80bb0b7e17a455440bb801a005c06880b717f202ec0998ba281b71b7404e853b08b214841278691024102ee6fa83bf017616145568de3026602fc1458c06817737d420485d51e9d005e87c8cf300f216ac0e181bd04b10036006831b002e003406d80310866087c8fe92371ef602ec20c80f705a6006420040db801a005c06d831a801b06ec63481bb002e061c0068c6a830f06ec00b8187187a16042dd800d00ea02dc6378655108a1f7c24d85e68377005c19b813503332e741918b4c830f04d4407829708620f642d184ad07de0d2c2324135a1f233cc08c85a30b5a070c0de8135011e061c01340178332005c634833517b5005e0cc801713a1066600b85bb033206ec63785d703ba170c3b688030bda147c4de41dd806230820ddc1990b76005c28e85d70376170c0ba876d194e200c1e58fff0bd906ee01881bb066a2eb20ebc4230e36101c10b88011006203441e876d0f763a2c1159159071a14320cfc031186906665668a9f002e0cbc19a894683072b4c32a8abc829310c40cf4017802e05246348c0f063a2f6a0abd22907ea071c91585bf194e05948fb8189041904ce32a8f4b0469005e0a4803108663cb403f8cf3023221340d381c3037a055c03a8031026630c40cc8c55191a2f8463880170305066610f8c690b7e00c40cc842303ae17b4288814b017e233c10d8de283af2004401883d0eda19547988bbb019a312a0cccbe318ae323c20e8183877e1d2a0abcab915d62b0c5748343198e0f0454841498292055c06885c30eda1ed43b5883d0816060c0cc92290836071c915923301a208d421a838f077a175c3f586ef0af2084c0c4c0970561060e06885c30eda200c14a87b5081616ec03a85eb0b120664172843503060ef41e581c5042602745bf4183846a2fc418e8bbc82af06240a4c15719e606f40e18f2d109a046403f85bb0266060c0a481d10b861db43da823518a105262dd829510061db479b814882af33cc0de81c31e5a213408c807f02ae04ce099814883ab00c455b41d1806230ca0c1c18318de07542cb803103a2318c5e283fd0e3630f414c8bf883ab3cb463541d181a23cb4612418383a200c461081750e3614ac2c085d5042e07546318bc5030646e20eac5e71006318c5e2876d237107462c085d50062319c5e58c2723721db440185170bcd055e5728581050e3e8c2be85e7100220f40ab837b066e2b4a0ddc031135106a61ec8f9b076e0ed4861828f07de348c03286db19b5067e0e28213095a025c1a582b8833317145fc4189959a0cac2f4417d8caa31aa0abc2751545046e28f898e8087010c61f403186a200c419340a58a362b5a018c015101200c2021c42519e206dc72c8c74806300549068030808303b411c402180422002018c0430236010c54f801503120294021803100822f742c08cf11775047e3c28bd680832f8c2c08be4806300540c480a50bb2010c5e2811f02ae2ee42ec85bf0bda144420386c10dbe00541ed804308260bec0c0876b1e8a3cc40b280bf221e0e0c13d83f5033201042e6803102fa365c345915d1ebe06ec1f38506833317640cbc78517a5055e00a83db17c616240ab878517b1047e21080150bb220044018f4d0eda08fc7a281a709c502962ec8043002a047c55085bb149e20047a683db03122a9454c842d0a02353c0d380a4823f176400a85bf0bd620044018f4d0eda0f6c36f8189023e38842f88f4501fe069c0b2910f04f60fd418a830f0cce33ac108411f802a06242df804317962ed400a83db0bb217ac1d1880080870cdc08f80431651063641e867b0e36017c10c8289035e1bcc164810b0eb2135c17c83050b42114413385390c59047e19b811e83130f6c20980af03cd06062df833f084210441298288823f2b3408f8c6882fb1b0436f8413008200c434581bb02bf0f7438c411f823e16242c0801507b617640d98c6b18c6055e36086df08260104018868b00ca06ec21e411f802a0f6c20685bf0bb248942f588030eda40d481180c902ca05a488781e7069217642f588011e9a200c10c82fb023e1c6c216886b0005047e2ec85eb10061db44008f4d0dbe00541ed84130162310c0208031084a25ec3458f7f18f201940dd81a707c615ea08dc043160d000e6a780031149043e17f82ca82130cfc4a640c7836e12fa057c3451a0e02240be407380e634c2054c5d90919022611180888087005402183db19e6070c87c85a3109a10cc91481190dbe407c6ab83fb0c5618a483080a880ff33cc0e181bd109a04642198097083d010e21980150086438c8f881891eb6168c12590471f3d010e00a841300860d140e283d51a0e25fc81682d3051e05f403f4043802a1b7c063804306ee0dcc00a8809015e16041f940af8baa3e8c2f688030eda02bc084404388261b7c0188041002a0f6c21986c7068e12ec08d811d014605f41c18043042904260f889cc815f17547d185ed1002200c41e876d015e)))) (q (q (q (ReplayFast.packedGroup 6 0x4d406485d90b7e17ac401876d006222cc5d38b9706e24154214803324c63dfc083854c819304ac06781350192033463740c98bb216fc2f5843b0191048636e816907b201fc2ab90310a5e02f423083fb07ee0b5c043806507661c6203cc135019e033403c80a7978a17640d98c6280f303345e28079026a033c066805505f6176409580db0dba055409080a682ab171c2df8f510b8205942f687ed0625029e2df85d918f2317c06480a6816316146308cf1187101e609a85bf019e17642f588030eda20047a682fb019a04ac01880790162353c45280c9116615ac5d340c990023d346a788030eda16fc2068313206a03240aa407980aa03340678079026905560aa815682d31b7484940798b7e17642f588030eda200417d812b0062308403c840b06e241540b8816702ae2f2a03cc5bf00f217642f588030eda2004189816500fd055e7a6821900071c6c2168255000501fe41e8f4d0dba36a403f90930a62009c048813b187a05f44bd8c7882770f640e48210826b033456640f9801a2ca2067c00d1652033606683370331033609780550a6e079406780fd0b7e0cdc06684070b7e176401881971002200c4068f4d0eda1eec2f88f451e6249440d3816506b202fc1de82050a4613a409a40cd8bb200c45d585170f0a3b5440088031e9a1db406685f0819f04bc067805501fa0bec03c83370062055c5ef8bad17ba04ec07c846f1771055e2c280db179d03e604e84590a4234dc2638479010103561958b12819f033c02a80d50b7e03f206ac12f0bb217ac401876d08423dfc0d38e210a6e0794018833701f2033428b840301aa3d3c7a28f31077a0d640b280bf040a148c09ace5f21ea053207dc5bf0b7a29ea067c055025e03ec2df8a9f01f616fc06740fb89be14dc07cc5d90bd6200c3b684211efe38840f28337019a035419e8f451e6205c405692790ea2224c00240cd80be00c42a988af1e8a3cc4019815502f202b42394059817e016202ac055026a31a456680311842170c3b5883d039a2fe202ac135001a01540668b2b159e2f1c2628c64819b122c0188acd01f21dc43b687dd100603342ec849b0bd903365818b27019a073a07cc0f901f5015609a805518d1053e7a6883d0293095c6a74055826a122c0a4800d159a16245948c5b0a4217642c0807909be0bec0958031029e21043bc88030bda30844778bc518d610242e1876b0eea31bc4528d4f23e619ec0d386990d3a1a6c35686a90dde15ec691818d08ee30f421783d91f3601546d3806507ba117436d86910c85053e3b68488829304d40ab80310916003459485d90bd6200c3b6814918460dc417d905502ce23d44008f4d02562f1c064814e82af04d42458031001a2ca42ec85eb10061db44008f4d02920bec09585c3174e2344189903502d205cc0a7c003090d052609a8acc8277101c11a81810f65031e1df80c6826b04bc07e8135066e2f6c20385bf0b861dac3b6883d0f6a200c92883cb0bb217b435891f316a504d6018844a819f0cbc067412f801a0b0a07dc5c3174d03e63a6831318ca05d460f40d5884217642018f4f0796033e19b8a84818b02fc1b840b783460884817405587b2368c21781bf004d005e71d83611e7900460678c62801b0034008801706e636a40c7817f04e20c6a01fc14f0bd9004600691e50022005c1bb852501f2175401f80552442381c062833f1785015601f85bf0022005c1bb85250baa0354747812f0bda07144018e410eda159c02a8b5913a900fe0068011002e0ddc2928953016e2b3418d85c901f62b040e2880f0b560f6410982b7007d03ee09981d4816f03e455284ed15c1004600682ad01f602dc2ea8017002204be4d98147177103ee05b8ac10023071400b800d07b2004401f831a81ab175406a80fb0a3e16fc91085ed101a1eec0c340fb81aa16fc2ea80fb0bda182c09989bc81f72004406883d0f76195411a89c081ab16fc018819f084e1bdc27b851f135102de00686dd002e02dc18d40c1a43e08a201fc2ab02fe083a008c0130022063c231812f01aa149c01f8e3c816f00341c4855d00fe02dc06082ab02fe14c484940c1886606f406080a3212616ac12540b7801a01fc05b82ab02fe083205bc00d00fe10cc1c481c3037a030c05182d319e901fe0c784630aad005e02980171772005c19b8c3d00a7213405b4017801a005c09a805300fe03ec07b8bc881f703ec2eb813b077e08d40ab811f8f721f7c08f40fb801a03ec54f407f802e04d402985d702760d0c00684090292085c03f81bb204a03dc5fe41bb804a31aa03fc5bf084e175c1df8157063a378c3a581d7017e30342f6811900fe38520a4c135001a03ec0a480f715a1052609a800d02920c740dd41d1847a1eca0a4c0fb029106ee07d80f7156105260128ae48277034401281d081ef14b412180f6826b04d417d80d10292195442387bb0276061e11a8bc482932f7c09dc321026b014c32a88470f7604ec11a8bf902760d0c32a88430f4221043b686f7084e003400b90f919e6046409a807f0b5a069c0e187f9073a0ef41e0821501aa059416980bd017e2dc454585bd081608b209dc031175a02ee19b8c20816f0f640a4405397be0cdc6374017801a00c400b85c7101e48b414b81c50b5a044409d8549055e009c040809700a5005e006801701a202dc36e80db0176) (ReplayFast.packedGroup 6 0x3d9c04a8c6f024e1c4436780cf0d1e133403285eb08ee02da069c0ad000a014c08985d90b7e31bc06785c10bd9033e4008803107a1db48f9869f00b102b60088d850121025e6788c3a81230014637800500a6044c2df842d025d00160088005059a3cec02984210bb2044c2df8091013a034c1de80970bda145c06a40979002200c7a6876d0be23d140d38208812300140298011059a176408985bf082e148c2748ed50bda03fc40181430eda3cc47a280bf02ca3da4177814d0122025c67a8e2923a10016067805301c2001428880ad013a0044074823b0d2a17347b3850b012a1b3c38884d909b60194266847b02520532056c053019e0384002851100221a547b38f332232120c3c6400589be108408984070bb216fc10b80f91daa17b440088031e9a1db42f88f311e8a02b401992790ea20014435871b0656232a070c0e1022616fc2ec85ed10061db440687bb1b863d1440080f70656018a07bc407042e05d41e583531722045c5b040cf819e014a070c51708b5033e2ec8011082e069434a80cf0f0a035619e8b82819f004420b81a50d2a1b740898801100620347a6876d0f7617c47a28dc3034e05941de8557042208142a5405b813a148422c828b0096142412786d100b5030e0088417034a1b7420382171002200c406876d0f763d1421a816506b20d4c1ae8067058a0b9c6a987a880a7004402984ab1652014c00884ab067a2bea033c4170dba0e942ab405380a62ca406a80538022014c067835101d21a542e68f6705e60254389855e80a700440298351019e019a029c05300cf0354594405380a6019a05bc5dd18d5014e029824717f1014e029809d02260044067840b1bea02dc06185d70656304a05bc113100620343b687bb1e8a10d40b283bd2211019e08982250022019c29184e9016d019e128922b00ce14d40c440b7824e3a5460088570b0a3a3a033c251245248ac2f080f7024a16942d8853507da0fdc08a80b700ce3642061c1130b7e00442f6851102a2054c08880bf01c2030c7b58de2825f126c461869f17f104960e3820c8243145c27b411f8bae16fc6c3411788561c6c17e4113802247340898acc80bf1c6c02f82190ad206c4378879709aa042c3ac8733060a0be43af844f04d20d543eb4113867a2a3a057c3d5015d02662c08098821f00bc14f4107885e481a047c12505d1006e00d808e820b185c53240fd9b4a2992013c421004d015e016805681670884059403b843e00ea07cc2db002103be0f2819281b70d4419340d782c20d3a016c1e50059034e2038e16811f008c04740cf89560342066c49520a903267a68219085a229408787a8818f146490f4079881601e203fc331172101e62dd817500c3176403085ea802301e40088bc480f300440fb406b8a2e153a008c06b025e17643c28011025e0cdc19f80c9132501ae19b807f00220cfc4c64011802204bc2ec833700fe00c48f291fd1ef6059403580bf01a6024406381cb05be084c1de80cd01ae16f4067840324a21ee43ef8078819f00c45d780cf1751035e22f8bd5176e2f645e685bb0b121fba063c01100fe04bc21085d9066e035c06d840301de031c08f823481df004419b8f7b23fa01ac04882df1771036e2de8f7b23fa01ac048822500620afc5d88f7f036e0b7c5d240d780224794018812f0842176419b807f08be2eac5ea8bd70b7616047a783cb169502c62eb80b0819f16f428984490b12033c40185e70b3a166c12f40cf8fb21f8c2cf40cda3fa05ec91b83aa80ff03345e280cf001a0334909801100fe337428f85ed0b7631a203fc8011e9a035c06780cd00fe004400680310a3e036c1b98c6f114a040408181050382200441e867b0dde15ec8f9869b0c9e3d346a788030f36337402682a718d230844778c3d08120d0c0d785fd0de6098c1b183651cbe150429f852709623b0206dc0cf01ae03344008f4d12f631bc4008f4d114a03340068c3d054e041206bc00d019a2ca2067c0cd00fe26f2066c0cd19ba0042066c33f066e01fc006895b132626442dd85d90192046c2f640c988421764018858f100220342358f4d107a1eec4c382411c2649441de83031ada260a058c4231e9d02061f68d5080ff47fc008405581de2c4a013c42d08522ffa008c0b10b7e009c006921300aa126c008405980c6170c5fd4055804e125c06480b10b7e009c02a80ff0062308403f85c1178a31bc452877901ae1db40b28175206a0164634407f8192009c0069213016216fc02a80ff0062056c2f6842d085220044018bff0eda044c08b8487010201fa064c02701f102c65668027866e03f409785d900aa03fc21082411e9a1ecc6e1833f004e00c44c283cb12d9009e07e805501fe04bc01385d9084209047a68801066e065a013c3370332176407f842104821de43b68f4502ca16fc7a687b31b860ef47af8ed502260cdc2df876d1e6202fc7a281650a2200c45d685c317b6171c71e8463004e14c4940403f8a3200fa053c8410ef2200c0a485ea802317b4401876d002101560068055014e484c5668bc5028e26f2053c055067e0cdc4c740798bda144c5e7405580aa033c06680a7026901560668bc500f2033c0668055026a036c20685bf0bb217042f688030eda0c4c1158165017e02c46d48c6a816317642e085ed10020484058407989be01e406780cd0256)) (q (ReplayFast.packedGroup 6 0x11c0a48c6b00961a7c2e08c5b23e616348334149808e06ac731413781f204dc014414388060ee209bc32b026e011a09cc58b087504de634869f0b76162c8a040f98052036c07c813718de042c61a8029003202ac3dc87df192e012c0ca8c808097039c290804a826f00a406d8c6f021630d42ec80ab0f721f7c6fc8c928217001453340f998de30d4002878714cd03c653d8a750a3215c2053c5d9014d00ce2df85bb15d500a60148033065a0cfc58740cb9cde2a0a014c0330052130c2ad4029806638944ae896b112e21143ef829512d200a44b280c9125a161c0c885ee8067036c01980cb01a70cfc5fc40cb865a00ca064cd85002100ce4ce89a90066130c190898e8067275401985d9112e1a7c4228ccf0fbe06ac14a80c920b224fc0088ca513a103262ec8897108a1a7c66781ab10821db438d821922a210ec28885610f321344064801112620c7449c40c98b9a1a5428580bf01e20dc44a9403380660cb406580c9067e2fda064c10d06e601a44008f4d1a9e00d421685bd02b6230c27b864f0dde00b4378856901920cfc06940c98202040c19f80f919e201a44008f4d1a9e069c401876d00c62fa408f80c907b21b740c587190aae1f0415140c9843216f42ec80691002053c38d8e6509a63d346a781b110061f8c03188bd17f60c2c2a2809902ee0d5c1af80c881970cfc5ff4033821a274c01685d9043202bc4d18933109e266c01a871b085a004420b87850b7a056c27b88c31002200c37886f50d363d340a787e31a9e06d40d885691cca1354085875905f20c14343844f00d602fc065803312921514070899e815f0cac4e089bb0052265a044c40f07aa022405783451cb6341c13941358b760a5429585810a8d005e00b8e5e825f3e8400841299e920042092c76d0bb5027600c8c7f08b20cdc04e8bdc80bb0174631411f9552102c7c84117957a39bc61d4093867e0cdc4c8404b8096136c04941158d8608c42784113802227c2088c9e51cde291a086c02f0002004207ec011142e48944f240f7890226fa049cd3708b208bc04983a700f503a690a85c317c5038e3b6837081c3172c6d040d598c2014463a40cf82d605bc567405980b22aa205bc2eb1491027634a91188123001403380d1146a00643088030811f00144f5407381d21a5420b8f6880cf00648ff8351003200142e6806714a227bc04785850b2a01cc52b408f803200142d788030eda170c5358d850219019e00c85cd06a21574002808f0b0a019c7d28a4500e71b740394067826600140338119147a050c14e4067800a019a047c0051492108c201871b000a023c4f582170b7e16bc27a8dff10061f7c34c876d0bc64154162835307d5023e04785af10020e7c514408f8656277a039c28b08b2240c071918f0aa1017e21c8acc80b70f340584053a3fe0062023c0051491009e0028a2880330064002802d14cd0066002802d0032292200dc14f1ada0ef40584019800a00b452c801b000a00540168a3500321764002802f005a100c0138785066e20042358a2119922902013c0050032100c01680fd19e216f42ec85ed1002053c05883bd1ada28f200dc005005a299c00c8027000a00b4069801b0656289a00dc0290b7a001406780190bb200b4095806310be100c28b8785066e056c46184f71002200c40386ab0d361a743578f4d029e17c402f80b08033001401689f9008e014c0028015023243e42d185ad003620646798433043a10648fe808f03a600640394053808e02740484047800a00b44fc800500ae0054016805b008e28c45198517066e284c43686991fe628da023c119000a00b40238a47021e27942ea87850366200450b8143107a169a023c005005e00b4023813d000a011c029802d14b21754002802d0f0a200c3b6874d0525014e016833713b9011e436843302320b3418786670d32087c0028057005e00b420b814300a6093407e8fab0b463fcc0d287210d86011a02dc02d000a016c05b80d3948e00a451240cf805e00b45168029086d02de00280b680b700b402d8a2e816f015c01680fd065628bc09c8ff2816b04cc4f140ad800a27e2048c00501b600bc0168d891ef647f491b91cd017e024405a80ad065628b2056c02d019e049c07e80b7015a1a147cc8711070102d620c843106ea02d47cc87130e120682056c02d016e02b2067ca27148e0c7450d40b7805e00b4220858114560c7450f40ad8a2a211431085a7063a28a2039c07b20d601cc7ba8697034902760028db3012200b40334091805a11d45124067865628a202dc02d06562942029c2cd02860e42002c01101220b3479d806700a6176408985bf000a126c2f688030eda016c0088091044a0274243813707b630f42578db0813b014c2ec81130b7e001424d85ed100220f40088091199230f4154817c80cf001463780530bb2044c2df8005093617b4400883d1e9a0044048842d09ee34e46a78cc90dde1dfc0d38c3d0af605f202dc01100ce0274074805a813b001424d8c6f0022105c0d2809100a6176408985bf0bda200441e8f4d00ce0b34002842d09ee047c6648d4f0dde0fd461e81a71ae205f42bd847706f1019e0088091059a3cec02985d9022616fc00284a50bda200c3b680110122363416685bf00ce059482a8c20812302b4048800500a6044c069809d0a4217642df80110b9a) (ReplayFast.packedGroup 6 0x3418f80ff1a8612fc0d383950509007600b8013079a100c92887b3107a176402087eb0dde335434c80390f721f7c210831f01fe12fc0d383af0f0e00b40068373003a26cc15d86dd1a4e311200ecd4304760e5400e80810509010601c8013002e0f3420185d9097e069c1d78787005a010464b8c530096039c2e7870321121dfc15082368083004c00b83cd080649443dc87df0bb21e1c261860b0bda403c2bf40398026176400b83cd080649443dc87df1bf20ebc6278013005a01040738017079a100c92887b3107a176401c87eb0dde335434c87b90fbe37e40068421063e03fc25f81a70f0e173c75f8c91097a486c3bf85210a0e12d40a54041802e004c1e6840324a217643dc87df1bf21e1c26180928073004c2ec8017079a100c92887b90fbe37e4210831f01fe0ebc3c3800d18ae2e4401c80e506662f8a01cc9d7098601fc5f1401b8f36006a00ec83d1e9a173c4528d4f23e619ec07f81a70d321bbc6a1839500f600e4020401b9a6e0d9c6934017803604ac00b84c30501005e00b8c6f0026360461e4017803604ac00b801d06e61064296801300c700b42e78f56803b005c00d80130b0e00b428f85ef100a1da45b9808302ca07b200bc01b0256004c077802d03ca003400e801706e60136686811d03b2173c38187b7211215e490d853301da37dc3f88ccb0a0e1a4434583a10a4d005e00d80130b0e31bc2eb80df100a1da400b816501062dca00bc013005a161c28f80ef1e9201346fb80631f3213fc00b40638d86031c5e3833116e9007600d8013005a07940958f49001a10bc63780ef043a1064026923723fa36240e98165003a0d2c1ba815d20d6018c1b981fd0e0633ec0d083bb051e02e4844806511ee1dfc25b871304c9018e0318b0306662bd2031c5870bae10b40d581410ef60f3c5a3401b802600b48ff89bc8027006c19f8012806b169c01a8a46805727d46788a388027292400d8013067e00aa021cb271fa600d67c2806880570034008802b1651004e094801b006a004c19d8b46806b006c0918013867e016403e80a70fc61f64678842d0e3608642ea80130a3e41f42f6815b11861bd437888dd1876200408181010d363d340a78d4f036215a43d580590baa004420a80350086062c07086dd034a02fc2ab8685088e01aa01ac30b054a045404c4013801a004403e842d0a3e056c07f82cd085e01642ea85ed100235ec14682190e3613dc7a68d4f0ad21eac26885d101660d0400980f48053319c62185190bc9006e029801a804f0064002858505160cdc50c401b927e004400d83871351006e1a8800d0022105402c85d1012a3d2401389bd0266006c36e818b01c21a8c0d2855701b240ec346836d1eda14c4297806507ba04fc1a0829102763fd44b9401b802200340158967002200347a48fc500b2009c09984030baa0ddc2f68801003626ca013c14513810036014802701a2036c01a84390f6a1db41ff800d03a1016e201805a801b00a401691ff001a130c18d400d805200b48ff80db0052161c006802701a2267428f85ef101a1eec21c8bf8805300340148a2900b3004400284c2806b00345fc4029804e024400681ad004e024406980db006a03240144035801a00d44ce402981a600a402c806281a7003406981291451034e0138091001a0ddc29281271d2a034c1a640db801a304a031c00d004e034460b808d156500d600684990069016600685f30bae147c2f688030eda0cfc02c40358256175c006802701a200d42f688030eda0cfc08f4029801a009c0688091129202344cf400d8052003401380d100c6036c1958acc81b7009c01485d701d600341cc8df9021a04ac01681250b0e036a092c0290b6e03aa086c32b18d103ae0068029004e0344075806322ae211c02fc7bb00bd03e60288ac881d7003401691ff001a00a4215802701a20d3470988470f7610e44de400d801a03ac014832b0b662b32075c32b149200144de40b798ca056456740af838a20ea01ec0050022130c4a7808d137d003600681290c010036006803d065202da01ec029025e0ca47ed803c801b009c057805309860032057c027012202ba006c00d127d02be0578129065624e203bc0770bdd036e1b984190339033619f8ad2818f05bc09a40ad8b76050a02ac01900a902ae6d48a6c811f275c4ab808d824a170a01fc08d003204344f78a5f1286061401f405580aa2702046c5bf0b7a2b8202ac01915a63ecc63385bf018e0dc201bc5d500322b4c63a8fb302ea16040464029865631ba013c02701b62c6c01480370bae009c5948403079a015466a406387fe0e7c3b540298052009c0564037967a009e01b802700c607a45fc406380c600dc5564063805200dc0478027019a018c2ec801901d603e40258bf9080602ac1e687b919aa1f7c0ca8c0081f3018c5fe8403079a215c66a40eb80c61e1c5fc40cd81d610b460785d900c6050c5fc4027806e009c014408f982600de014808f01f2036c09b803703d205246104037806e16fc00280db0032298c8ab8a3522a2146c4208a530eda033201bc5bf006e00143004137800a036c2df8137029204e4618414987fe1dac41e91f4826f455c51a8a610e82170a07cc08f0052001453381e918dd023e09b80f90052023c06d9157156e211c3dd80ab159904de57380f9826e03e4014832b0032))) (q (q (ReplayFast.packedGroup 6 0x100c21c83cd19aa1ecc3dc8699107a1f7c6918e8b0bde1bbc64a80a5151e1ab454f83dd04c23b22029c01314f9005e02d8049006a175c0038013001a005c8948ad10846017200bc013009200d42eb80530072100c00b8ae280a700d4003800500260f4c0298a7680bb004c57480ad15a1016e02480350026185402bc05f10190126003803f800a00ca01ac041081616fc003800d006a0ffc0b5876d00c2200c2f5807522522cf201ac03f000e010401a800d081616fc0028a6d225202844ff403f800e010400c800d00e60014702803794460cdc5284035801a16fc0028037006a0ffc3b688030bd601d489480a8806b00145358a6d00f244a44ff4033802627aa010c0131581007e009803310d1001e003803f0bae00840098049003e16fc2f588011006203441e876d0f760ffc01a922502b2015c07e82351429015e26186551b0a28ea01ac939046a24da00fc03f0042001c0248057006a017402d8373005e1b74693801e80b7360402d405d8026042455e405b8bae004c4f1813301f9015e00990591256016c4a740358986015c6c28013005a02d401a4057802624ac6c2802c8093004c00880590092015c2d78801100620f43b686551b0a0cfc08b405780920164009851f0bde200441e833f03050126008841700b2175c2e4801320b217ac4008803107a1db432a894d135a415421184f518e605941de86ef0dba36140d285550e321a34061852f07b9001e003803f0bae004c02480570b7e17ac401876d07fe017419f80fc80bb16fc2eb85eb10061db482a837107fe1f7c20582170e3624c449c842309ea0d4c16e83ea80af00fc003805d0092004c01c888b101a1eec21c833513b90126003803f0bae00840098d85005a015c03185eb10061db4024833f0221012601681050026015c49c84f518e63fcc19e83bd0dde1a640244063802600b402b805313c90176009905900a6253a003c03f0042001c00680110b7e01642d788030eda41540b28801059a105c21785c91b0a01740ac86dd0e42155c1ec80950d1a1554043852f0e320de40af86610f823f040578d7b03e62be202ec011001a16fc02c85af10061db46c2905502ca20041668417085e172436e81a507b202542ab868d0aaa021c297871906f2057c33087c120ee14a47e080af1af607d44ac4007802200846c28007007e0cfc0098acb00d2200c3b6805c800f004401f80210026003482c894f1b0a108c63983d91bfe1bbc34c8006807f0084020807700f616fc01f806300fa0cd45118485177d01f62df8943090a26da03dc01100b217542d78803101a1db43dd80131b0a015411a8c4d19b226da03bc041004201dc01f806300f60dcc919833f128607a44b5407b8baa38144a19225144500fe00984c31c0a361401f40778042004402c85d5002601b66c2805500970cfc4ea404180262b9a019c3cd07a1008601985d70026008402c84c3009601b4020404b8986016400985bf0bd6200c3b683ff20aa170c1d69225143d0106009848b004200cc2eb85eb0082175c2f588050ed2016400989e5019e020c545404190061db400980f6804300cc01080410096004403b8e05011a11f203bc0130022175c036c0530b76058c82c40538806004c05883cd08d1012e00682cd0d99010601c808d18d100e60098acc8067004c0198053080601b401c805909860f8403b804b0eda1ed411a8041148501de0098ac7083a0a1c7a740398806004c01985d500721074136406d80a6004c019806d09860dcc919807700961db440185eb0bb2389419a8b0c80ef255c19a8aa4806f381401b406d8026023c19f805280c7004c56989c1179615d4912405380a61db4401860b0bdd014e00984868097130c02c801300660ffc0748942806f0234535402180263e8c01085d70bd62004401883d0eda00dc201842318e602c46ff86ef077a0f2c34c804a809b0f2c1de802d002600340038469140e0564497404b809619540098049067e15bc046894c809300b40068007067e24ba003c107051e10bc00881bf082e0b340038fcd06f20bd402482f0806f004c7d180210bae17ac401876d006e012e016801300b2130c04f40378042004c7d185d70bd6200c3b680f7016e0234566402180263e8c016803f00b217542f5880d0f7600dc11a80210073004c563808d18ad0086009802d007e016401b80850a4a0f6402c8f150796004c549808d172100760658b36802f10b400685bb0b1637e40108f4e8027004c016801d1e92005c00980ef0895007600980ef1842005e009802d23fe1064009801d002e14b40314017802e0dcc01c801308721ee43ef850f003a00b46c2811b06663ffa01cc017002600740168d85067e0b3a00ec053002600742eb801708721ee43ef8df9007200040494039802600742eb801708721ee43ef8df906e601b4287401d8072004c00b801d009600340008403005a03bc0f2804d0c1601ac3dc87df00ed01ae671804080970cfc4b54039802e100c00983cd03ca0dcc09885d5007216ec0b78df91e9e200c40283e50f361da41b1820105660cfc4c0404181de05b44db4039867e275a00ec013002e0f3420192510f6600b4006803900820074035804b097a1dfc171406b802e004c20185d9075e1e1c6288013005a00740738017079a100c92887b3107a176402087eb0dde335434c84210072) (ReplayFast.packedGroup 6 0x1e2488003801a001c008801900e6005c00180050015000e00180070012004400b801b00320014009802d13d61b742c680411a4e2b5a00dc00d003201cc00280130b0e160409989e3147e1b740134017801a004400c8073000a002400385d70006004c00b85bf0816006c00e86dd003e36a469381650b82030200fc5bf000a29346208bc90f3a2dda00dc0050b0e024401540118012001c00180110846009401984c3003616fc6c1836a80370044003800900060094201801f0f6620f474586ef0f721f7c2eb801300660dcc01785cd0986006c36e852d1b52349c2a88669009e41442bd819b1fba01c40118527071603cc2f6812d20b100ce012858702660cfc49b402580b20cfc09989b28023002400385d7000600d42df801100661b7401b84c306e6043c69380250b1a2f040a389b8806f161c51c8037127100460018007001200d420585bf0bae00340088059007a172436e8d85008a00ec06b855502ca08a41bb921e808b00fc0ac8097008500fe4d68cf112c100f602c8581002630fc01e8037884e1bdc28f84f6806b004c4a78035002f27942c38016806b004c00880590b02060c56788451b0a1f7c0348aca804f16fc2118d83012201742df84231b06053c01a8026801716fc2118d830539002601b800b0b7e001c2118d83001a002400c8073000a0a7201bc00d00120064039800b0b7e001c2eb8003003a1b740238e0507fe1db440185ed05c2349c2e040358ed6031200ec00503bd002600585bf000e002400e84231b060dac003800b0012007401a85c90b7e108c6c1840b0bae105c6c28095034a04143468ff30bda021c34c880d0f76013443440358b7e108c6c1800306d6130c2c08044803b0024005800d085e001c2eb8003002600cc2e486dd006a00dc1b9810f0e0614b400e8da8806f161c01240358006001c2eb800b001200cc2618d850b0e291c0ac89388067110400080250b1626fc0a38bc6804b24e40a38a168013002c00380030022016420b858507b20094004800300b2160419f89d0804b00441ec80590b0a105c004800d00220f6402c85850b0202cc2df842f0bae004c4df80b718ba17347b3851f0e1217b46d188011006053c3b68b2b20aa07140b281a90422026c06e400b800e000c009800d0016001400c8025005a1b7400b840313d6163421c83cd0f66012401991291a4e29e2019c01300322b64290809c802f005c568402d8026129c01f40258006161c01f400b801a10bc0018013001601641b9802f0b9a1c0c00d852d1b521b7400ecd2720f219a4027908903361dfc86c401b8026129c0194017805e27942c5858d01f22b3a005c0030026161c4f580030b0a1604009801107b22b8c20b80098b921b740d280950d1a021c64a871900120de2003c003001a002c002801900e6001c00d8017004a0ffc2c5858d0eda00743da8235066e2efa012c01b0b7e29445218a6d046a1ed43b690550b8605946d48a6a8037004c5638ad31f6227bc1a18235077e100c2c3858d0f6a2bb400d8ada800f00640068073000e005c085858b0b1a00740f582c32252325a00ecc7518c2014463c4017800a161c01b400b802e0074205800b1c0a0ffc261876d0f6a01ac637400b801601642618a51004a250a005c0030b02002a012c3351445002e2ea8013001600440368013011e0cfc63a401d802603344ab40178006001c00b81e5005a38142c5858d06e648cc00e84e700a22cfa00ec02d03d2035200bc017003a0164536923313fd007600b80030baa16042c28a670006001c2df800d00220f6420b82cd003a071430585ed10061db41b89055017e059410880250b9a361434a8095190a0bdc04d827e804b0f640e285bf20aa05941088371017e003400880b3059a102c4ea83f9191e31f436e809b027e40c405180bc803b004c4b58b3f1b0a0ea43f6801c802f000c2ec800b002201642c0804b002601546c28c748017294419f8942800f004c0038fb113de00b42c3858d15da014456d40078026004402c84170b0216145758adb07b21b740d286930d1a021c64a815e8007000c2df80250bae17ac401876d20aa05942e183ff101a1eec400883d002e001c002800b0caa08d45258da91499002e006801900e600142724003804a000c00b800700b6175c38d80190026003401a85990042109c1a1808b0786010402984330232002c68881a700ae100c21c8cd507361ecc34c82831a761ea202bc48b0a5a118c36e90788083004c572403580b6175c00980570bd50096003800d008216fc01283ff0eda200c2f585d321f202a2012c0070006001400689ff00ce00945364003800e04ac01a805f0bb2086400682fb0b7e102c03085eb02e2059c40088030006038a02fc007002e00d401f803908721ecc0098f4d1c322b0201ac017000e176400280410b7e102c03c80610bd605940b58801148629ac7a6897b0155005e00682fb000e04ac01a85d7002e085c2df840b0bd62004401876d06e241540b8816700060ffc00c8073000a003402f8067225204f4526405f93ea017619b811280073d34001405b800a004c00689d900ce00944f640498dba20f474586ef192a003400c85d719aa1a64691842300e610bc18f84bf01fe069c13c8ebf051e019437386910dc20fbc38b8ccc802f005c02480070032003403980350bae004c36e82790072)) (q (ReplayFast.packedGroup 4 0x540028001041601640099059129a3ccc37b849d12a1002600480390b7e001c0018031002a000410580590baa147c0ed85ec801300e42df8007000600c400a80050002082c02c89ad1e66109c37b81211375001e637833f0006005463780050289000600380030062000479980110b7e002c19f8003002a0014008800b001201644af856312c9002e0048003002a0164002804312c1000600180311e6600240088007000216fc001801500b210b40538cf1042e1c6c00280ef06a2101c19f886b001e26c2000c003002a016400485bf014e1db42168cf1006200340028011000200fc61d8d050a3e0f6c0b288c302b6443c10a869901fe0d1c0dc806f03c6005a003c0090006005402c800500620034009800b14ee25140038f33084603ec078400b801a004c0018031002a002402c8cf1001600140088108802f000c10780148023000c00a8031000e0032005c0071579002600180311e6600242df8003002a01642ea800500162cdc4b58b2f06de0ea2005c0090b7e000c00a8059000a00c40068007001600a44e0400b8006005402c800501de0d4419f885d001e273a004c003002a01642ea8031002600345418007158e25ec7a688011e661e14570400781660222001c00d000e00640398009000602ea004c0031759001e00380031351) (ReplayFast.packedGroup 2 0x2498009067e002400585bf000e108c0018015000a016400086550dee211c27b87bb22b20f147ff40018006005401880050002082c4d9400b8012001c001801500b2002c0068655108a1f7c034833b000600c40098f33151900360018031002a000410580208017002400380030062))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29916 : (runProg 6 (evenMask 217) (s29916,get4 s29916 0) p29916).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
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
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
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
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6637 := (m.poolC false [43, 54] [12] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  intro h16 h24 h39 h56 h80 h84 h103 h108 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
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
  have good : Claims4 f s29916 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3758,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z591 u16 16),(R Z4937 u84 84),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5543 u39 39) u103 103),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u49 Z2505 49),Z6871,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z141,(R Z4192 u84 84),Z141,Z141⟩,⟨Z934,Z5067,Z934,Z934⟩,⟨(R Z1814 u103 103),(R (R (R Z5767 u39 39) u103 103) u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2714 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z302,Z4568,Z302,Z302⟩,⟨(R u24 Z1155 24),Z5210,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1967,(R Z6206 u108 108),Z1967,Z1967⟩,⟨(R u124 Z3034 124),Z7628,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z491,(R (R Z4798 u84 84) u127 127),Z491,Z491⟩,⟨Z1356,(R (R Z5381 u84 84) u127 127),Z1356,Z1356⟩,⟨Z2243,Z6558,Z2243,Z2243⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4960,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1556 29),(R (R (R Z5600 u39 39) u96 96) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2526 49),Z7101,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z189,(R Z4280 u84 84),Z189,Z189⟩,⟨Z992,Z5095,Z992,Z992⟩,⟨Z1831,Z5966,Z1831,Z1831⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z7477 u16 16) u80 80),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4655 u112 112),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5252,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2069,(R (R Z6298 u16 16) u80 80),Z2069,Z2069⟩,⟨(R u126 (R Z3209 u125 125) 126),(R Z7715 u108 108),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨Z509,Z4820,Z509,Z509⟩,⟨Z1394,Z5425,Z1394,Z1394⟩,⟨(R u45 Z2312 45),Z6658,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z748 u16 16),Z4996,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5657 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2558 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z255,Z4382,Z255,Z255⟩,⟨(R u24 Z1008 24),(R (R Z5130 u39 39) u103 103),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1860,(R (R Z6042 u16 16) u80 80),Z1860,Z1860⟩,⟨(R Z2942 u125 125),(R Z7524 u108 108),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z380,Z4744,Z380,Z380⟩,⟨Z1254,(R Z5302 u127 127),Z1254,Z1254⟩,⟨Z2156,(R (R Z6343 u16 16) u80 80),Z2156,Z2156⟩,⟨Z3337,(R Z7819 u108 108),Z3337,Z3337⟩⟩,⟨⟨Z542,(R (R Z4858 u96 96) u127 127),Z542,Z542⟩,⟨Z1415,(R Z5454 u96 96),Z1415,Z1415⟩,⟨(R u45 Z2334 45),(R (R Z6784 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4073,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z894,(R (R Z5029 u39 39) u103 103),Z894,Z894⟩,⟨Z1755,(R (R Z5716 u96 96) u127 127),Z1755,Z1755⟩,⟨(R u113 Z2605 113),(R (R (R Z7404 u16 16) u80 80) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z285,(R (R Z4483 u39 39) u103 103),Z285,Z285⟩,⟨(R u24 Z1108 24),(R Z5164 u127 127),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1925,Z6118,Z1925,Z1925⟩,⟨(R u124 Z2986 124),(R Z7590 u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4773 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1327,(R Z5333 u84 84),Z1327,Z1327⟩,⟨Z2193,Z6426,Z2193,Z2193⟩,Z3413⟩,⟨⟨Z562,Z4908,Z562,Z562⟩,⟨(R u29 Z1471 29),Z5488,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2421 109),Z6816,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3762,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z605,(R (R (R Z4944 u39 39) u84 84) u103 103),Z605,Z605⟩,⟨(R u29 Z1505 29),(R (R Z5551 u39 39) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2509 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z164,(R (R Z4223 u39 39) u103 103),Z164,Z164⟩,⟨Z959,(R Z5076 u84 84),Z959,Z959⟩,⟨Z1819,(R (R Z5790 u39 39) u103 103),Z1819,Z1819⟩,⟨(R u56 Z2750 56),(R (R (R Z7454 u16 16) u80 80) u108 108),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z321,Z4595,Z321,Z321⟩,⟨Z1187,Z5215,Z1187,Z1187⟩,⟨Z1973,Z6238,Z1973,Z1973⟩,⟨(R u128 (R u124 Z3079 124) 128),Z7697,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨Z497,(R Z4802 u96 96),Z497,Z497⟩,⟨Z1360,(R (R (R (R Z5392 u39 39) u84 84) u103 103) u112 112),Z1360,Z1360⟩,⟨Z2253,Z6578,Z2253,Z2253⟩,Z3495⟩⟩,⟨⟨⟨Z35,Z3847,Z35,Z35⟩,⟨(R Z694 u16 16),(R (R Z4971 u39 39) u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1567 29),Z5608,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2531 49),(R (R Z7199 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z193 u84 84),(R Z4292 u84 84),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u24 Z996 24),(R Z5104 u96 96),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1835,Z5986,Z1835,Z1835⟩,⟨(R u56 Z2843 56),Z7490,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4707 u112 112) u127 127),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u24 Z1209 24),(R (R (R Z5260 u39 39) u96 96) u103 103),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z6311 u16 16) u80 80),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3317,Z7730,Z3317,Z3317⟩⟩,⟨⟨Z518,(R (R Z4830 u39 39) u103 103),Z518,Z518⟩,⟨Z1401,Z5433,Z1401,Z1401⟩,⟨(R u109 Z2317 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3983,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z773 u80 80),(R (R (R Z5004 u39 39) u96 96) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1723,(R (R Z5672 u39 39) u103 103),Z1723,Z1723⟩,⟨(R u49 Z2577 49),(R Z7325 u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z264,(R (R Z4392 u39 39) u103 103),Z264,Z264⟩,⟨(R u29 Z1050 29),(R Z5138 u96 96),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1867,Z6062,Z1867,Z1867⟩,⟨(R Z2970 u60 60),(R Z7546 u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4754,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1287 93),(R Z5317 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2170,Z6366,Z2170,Z2170⟩,Z3353⟩,⟨⟨Z546,(R Z4867 u127 127),Z546,Z546⟩,⟨Z1421,(R Z5458 u96 96),Z1421,Z1421⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6793,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4096,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z903,Z5036,Z903,Z903⟩,⟨Z1761,(R (R (R Z5725 u39 39) u96 96) u103 103),Z1761,Z1761⟩,⟨(R u113 Z2615 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z289,(R Z4495 u112 112),Z289,Z289⟩,⟨Z1131,Z5172,Z1131,Z1131⟩,⟨Z1940,Z6138,Z1940,Z1940⟩,⟨(R u126 Z2990 126),Z7600,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z466,Z4777,Z466,Z466⟩,⟨Z1335,(R Z5353 u84 84),Z1335,Z1335⟩,⟨Z2205,Z6494,Z2205,Z2205⟩,Z3434⟩,⟨⟨Z568,Z4912,Z568,Z568⟩,⟨(R u29 Z1476 29),(R Z5521 u96 96),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2457 u16 16),Z6833,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3767,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z615 u108 108),(R (R Z4951 u84 84) u127 127),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1532 93),(R (R Z5560 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2514 113),Z6989,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z172,(R Z4252 u127 127),Z172,Z172⟩,⟨Z981,(R Z5081 u84 84),Z981,Z981⟩,⟨Z1823,(R (R Z5817 u39 39) u103 103),Z1823,Z1823⟩,⟨(R u126 Z2777 126),(R (R Z7462 u16 16) u80 80),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z328,(R (R Z4624 u39 39) u103 103),Z328,Z328⟩,⟨(R Z1196 u88 88),Z5226,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2030,Z6258,Z2030,Z2030⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7702,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z501,Z4806,Z501,Z501⟩,⟨Z1368,(R (R Z5402 u84 84) u127 127),Z1368,Z1368⟩,⟨(R Z2267 u60 60),(R Z6602 u108 108),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3856,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z718 u80 80),(R Z4980 u96 96),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1591 93),(R (R Z5625 u39 39) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2550 113),(R Z7220 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4320,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 Z1000 24),Z5109,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1845,(R Z6002 u108 108),Z1845,Z1845⟩,⟨(R u56 (R u24 Z2850 24) 56),Z7498,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z357,Z4736,Z357,Z357⟩,⟨(R u24 Z1213 24),(R (R Z5269 u39 39) u103 103),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u109 Z2116 109),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3321,(R Z7748 u108 108),Z3321,Z3321⟩⟩,⟨⟨Z525,Z4840,Z525,Z525⟩,⟨Z1407,Z5437,Z1407,Z1407⟩,⟨(R u109 Z2322 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3994,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5011 u96 96) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1732,(R (R Z5681 u39 39) u103 103),Z1732,Z1732⟩,⟨(R u49 Z2587 49),(R Z7346 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z270,(R Z4425 u96 96),Z270,Z270⟩,⟨(R u93 Z1077 93),(R Z5142 u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1871,Z6078,Z1871,Z1871⟩,⟨(R u124 Z2975 124),Z7580,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4759,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1307,(R Z5321 u84 84),Z1307,Z1307⟩,⟨(R Z2183 u108 108),Z6390,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3372⟩,⟨⟨Z551,(R (R Z4876 u39 39) u103 103),Z551,Z551⟩,⟨Z1430,Z5467,Z1430,Z1430⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6807,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4133,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z908,Z5058,Z908,Z908⟩,⟨(R Z1787 u39 39),(R Z5732 u96 96),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2628,(R (R Z7421 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z293,(R (R (R Z4523 u39 39) u96 96) u103 103),Z293,Z293⟩,⟨(R Z1143 u88 88),(R Z5194 u84 84),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1947,Z6162,Z1947,Z1947⟩,⟨Z3011,(R Z7605 u108 108),Z3011,Z3011⟩⟩,⟨⟨Z476,(R Z4786 u84 84),Z476,Z476⟩,⟨Z1347,(R (R Z5364 u84 84) u96 96),Z1347,Z1347⟩,⟨Z2212,Z6510,Z2212,Z2212⟩,Z3455⟩,⟨⟨Z575,Z4922,Z575,Z575⟩,⟨(R u93 Z1486 93),Z5526,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6837,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3783,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4956,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5576 u127 127),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u113 Z2521 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z180,(R Z4258 u84 84),Z180,Z180⟩,⟨(R Z986 u84 84),Z5090,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1827,(R Z5842 u127 127),Z1827,Z1827⟩,⟨Z2787,(R (R Z7466 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z334,(R (R (R Z4632 u39 39) u103 103) u112 112),Z334,Z334⟩,⟨Z1200,Z5238,Z1200,Z1200⟩,⟨Z2045,Z6278,Z2045,Z2045⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7709,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z505,Z4816,Z505,Z505⟩,⟨Z1380,Z5421,Z1380,Z1380⟩,⟨(R u45 Z2301 45),(R Z6630 u108 108),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z722,(R Z4991 u96 96),Z722,Z722⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5653 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2554 113),Z7246,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4348,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1004,Z5120,Z1004,Z1004⟩,⟨Z1851,Z6022,Z1851,Z1851⟩,⟨(R u49 Z2895 49),(R Z7515 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4740 u96 96),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u56 (R u24 Z1217 24) 56),(R (R Z5285 u39 39) u103 103),(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z2139,(R (R Z6334 u16 16) u80 80),Z2139,Z2139⟩,⟨Z3326,(R Z7797 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z536,(R Z4849 u96 96),Z536,Z536⟩,⟨Z1411,(R (R Z5446 u39 39) u103 103),Z1411,Z1411⟩,⟨Z2329,Z6751,Z2329,Z2329⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4024,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5021 u39 39) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1749,(R Z5697 u127 127),Z1749,Z1749⟩,⟨(R u49 Z2591 49),(R (R Z7400 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z281,Z4448,Z281,Z281⟩,⟨Z1091,Z5151,Z1091,Z1091⟩,⟨(R u109 Z1905 109),Z6102,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2982,Z7584,Z2982,Z2982⟩⟩,⟨⟨(R u65 Z434 65),(R Z4768 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1321,(R (R Z5329 u84 84) u96 96),Z1321,Z1321⟩,⟨Z2187,Z6410,Z2187,Z2187⟩,Z3384⟩,⟨⟨Z557,Z4904,Z557,Z557⟩,⟨(R u124 Z1449 124),(R Z5480 u127 127),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2386 45),Z6812,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4160 u39 39) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z930 u84 84),Z5063,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1800,(R (R Z5742 u96 96) u127 127),Z1800,Z1800⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z7442 u16 16) u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z297,Z4556,Z297,Z297⟩,⟨(R Z1147 u88 88),(R Z5199 u84 84),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1961,Z6182,Z1961,Z1961⟩,⟨(R Z3023 u60 60),(R Z7615 u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z483,(R Z4790 u84 84),Z483,Z483⟩,⟨Z1352,(R Z5373 u84 84),Z1352,Z1352⟩,⟨(R Z2238 u108 108),(R Z6541 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3462⟩,⟨⟨Z585,(R (R Z4929 u39 39) u103 103),Z585,Z585⟩,⟨(R u93 Z1491 93),(R (R (R Z5534 u39 39) u96 96) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2496 49),Z6848,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z593,(R (R Z4941 u84 84) u96 96),Z593,Z593⟩,⟨(R u29 Z1501 29),Z5544,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2506 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z158,Z4203,Z158,Z158⟩,⟨Z936,(R Z5072 u127 127),Z936,Z936⟩,⟨Z1815,Z5768,Z1815,Z1815⟩,⟨(R Z2731 u125 125),(R (R Z7450 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z305,(R (R Z4590 u39 39) u103 103),Z305,Z305⟩,⟨(R u24 Z1158 24),(R Z5211 u96 96),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1969,Z6210,Z1969,Z1969⟩,⟨(R u124 Z3035 124),Z7630,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z492,Z4799,Z492,Z492⟩,⟨Z1357,(R (R (R Z5382 u39 39) u84 84) u103 103),Z1357,Z1357⟩,⟨Z2246,Z6562,Z2246,Z2246⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4965 u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1557 29),(R Z5601 u96 96),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2528 49),Z7125,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z190 u84 84),(R (R (R Z4282 u39 39) u84 84) u103 103),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z993,Z5096,Z993,Z993⟩,⟨Z1832,(R (R Z5970 u16 16) u80 80),Z1832,Z1832⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7481 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4671 u127 127),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u24 Z1206 24),(R Z5257 u127 127),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R Z6306 u16 16) u80 80),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨(R Z3234 u64 64),(R Z7716 u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z510,(R Z4825 u127 127),Z510,Z510⟩,⟨Z1395,(R Z5430 u127 127),Z1395,Z1395⟩,⟨(R u109 Z2313 109),Z6666,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z768,(R Z5001 u127 127),Z768,Z768⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5662 u96 96) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2574,(R (R (R Z7300 u16 16) u80 80) u108 108),Z2574,Z2574⟩⟩,⟨⟨Z261,Z4383,Z261,Z261⟩,⟨Z1009,Z5131,Z1009,Z1009⟩,⟨Z1863,Z6046,Z1863,Z1863⟩,⟨Z2946,Z7525,Z2946,Z2946⟩⟩,⟨⟨Z383,(R Z4750 u127 127),Z383,Z383⟩,⟨(R u29 Z1255 29),(R Z5313 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2157,Z6350,Z2157,Z2157⟩,⟨Z3339,(R Z7823 u108 108),Z3339,Z3339⟩⟩,⟨⟨Z543,Z4859,Z543,Z543⟩,⟨Z1416,(R Z5455 u96 96),Z1416,Z1416⟩,⟨(R u45 Z2336 45),(R (R Z6785 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4087,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z900,(R (R Z5030 u39 39) u103 103),Z900,Z900⟩,⟨Z1756,(R (R (R Z5717 u39 39) u96 96) u103 103),Z1756,Z1756⟩,⟨(R u113 Z2612 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z286,(R (R Z4484 u39 39) u103 103),Z286,Z286⟩,⟨(R u24 Z1111 24),(R (R Z5165 u39 39) u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1931,Z6126,Z1931,Z1931⟩,⟨(R u124 Z2987 124),Z7593,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z455,Z4774,Z455,Z455⟩,⟨Z1328,(R Z5334 u84 84),Z1328,Z1328⟩,⟨Z2197,Z6434,Z2197,Z2197⟩,Z3417⟩,⟨⟨Z564,Z4909,Z564,Z564⟩,⟨(R u29 Z1472 29),(R Z5493 u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R (R Z2433 u103 103) u112 112) u127 127),Z6829,(R (R (R Z2433 u103 103) u112 112) u127 127),(R (R (R Z2433 u103 103) u112 112) u127 127)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3763,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z612 u80 80),(R Z4945 u84 84),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1506 29),Z5552,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2511 113),Z6962,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z165,(R (R Z4224 u39 39) u103 103),Z165,Z165⟩,⟨Z960,(R (R Z5077 u84 84) u96 96),Z960,Z960⟩,⟨Z1820,(R (R (R Z5795 u39 39) u103 103) u127 127),Z1820,Z1820⟩,⟨(R u126 Z2768 126),(R (R Z7455 u16 16) u80 80),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R Z323 u39 39),Z4596,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1192,Z5216,Z1192,Z1192⟩,⟨Z1974,Z6242,Z1974,Z1974⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z7698 u108 108),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z498,Z4803,Z498,Z498⟩,⟨Z1362,(R (R (R (R Z5396 u39 39) u84 84) u103 103) u127 127),Z1362,Z1362⟩,⟨Z2255,Z6586,Z2255,Z2255⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3848,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z695 u16 16),Z4972,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1568 29),Z5611,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2532 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z194,(R (R Z4312 u84 84) u127 127),Z194,Z194⟩,⟨Z997,Z5106,Z997,Z997⟩,⟨Z1836,Z5990,Z1836,Z1836⟩,⟨(R u56 (R u24 Z2844 24) 56),Z7492,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z353,Z4733,Z353,Z353⟩,⟨(R u56 (R u24 Z1210 24) 56),(R Z5261 u96 96),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u45 Z2084 45),(R (R Z6314 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3318,(R Z7734 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z519,Z4831,Z519,Z519⟩,⟨Z1403,Z5434,Z1403,Z1403⟩,⟨(R u109 Z2318 109),Z6718,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3986 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z774 u80 80),(R Z5005 u96 96),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1729,Z5673,Z1729,Z1729⟩,⟨(R u49 Z2578 49),Z7328,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z265,(R Z4417 u127 127),Z265,Z265⟩,⟨Z1065,(R Z5139 u96 96),Z1065,Z1065⟩,⟨(R Z1868 u108 108),Z6066,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2971 u62 62),Z7554,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R Z401 u80 80),Z4755,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1292 93),(R Z5318 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2171,(R Z6374 u108 108),Z2171,Z2171⟩,Z3355⟩,⟨⟨Z547,(R (R Z4868 u39 39) u103 103),Z547,Z547⟩,⟨Z1424,(R (R Z5463 u96 96) u127 127),Z1424,Z1424⟩,⟨(R u109 Z2362 109),Z6795,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4100,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z904,(R Z5041 u127 127),Z904,Z904⟩,⟨Z1762,(R (R (R Z5726 u39 39) u96 96) u103 103),Z1762,Z1762⟩,⟨(R u113 Z2616 113),(R (R Z7414 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z290,(R Z4512 u127 127),Z290,Z290⟩,⟨Z1139,(R Z5177 u127 127),Z1139,Z1139⟩,⟨Z1943,(R Z6142 u108 108),Z1943,Z1943⟩,⟨(R u126 Z2991 126),Z7601,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z471,(R Z4783 u127 127),Z471,Z471⟩,⟨Z1341,(R (R (R Z5355 u39 39) u84 84) u103 103),Z1341,Z1341⟩,⟨Z2209,Z6498,Z2209,Z2209⟩,Z3451⟩,⟨⟨Z569,(R (R Z4913 u39 39) u103 103),Z569,Z569⟩,⟨(R u29 Z1483 29),Z5522,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6834,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3773,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z616 u80 80) u108 108),Z4953,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R (R Z5565 u39 39) u103 103) u127 127),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u113 Z2515 113),(R Z6994 u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z174,(R Z4253 u84 84),Z174,Z174⟩,⟨(R Z983 u84 84),(R (R Z5087 u84 84) u127 127),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1824,(R (R (R Z5822 u39 39) u103 103) u127 127),Z1824,Z1824⟩,⟨(R u126 Z2778 126),(R (R Z7463 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z329,(R (R Z4627 u39 39) u103 103),Z329,Z329⟩,⟨(R Z1197 u88 88),(R (R Z5227 u39 39) u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2041,Z6262,Z2041,Z2041⟩,⟨(R u128 (R u124 Z3091 124) 128),Z7703,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z502,(R Z4812 u127 127),Z502,Z502⟩,⟨Z1369,(R (R Z5403 u84 84) u112 112),Z1369,Z1369⟩,⟨(R u45 Z2297 45),Z6606,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3857,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z719 u80 80),Z4982,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1593 93),(R (R Z5626 u39 39) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2551 113),Z7225,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4325 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1001 24),(R Z5114 u127 127),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1847,Z6006,Z1847,Z1847⟩,⟨(R u56 (R u24 Z2853 24) 56),Z7499,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R u24 Z359 24),Z4737,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R Z5276 u127 127),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u109 Z2121 109),(R (R (R Z6323 u16 16) u80 80) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3323,(R Z7749 u108 108),Z3323,Z3323⟩⟩,⟨⟨Z529,(R (R Z4841 u39 39) u103 103),Z529,Z529⟩,⟨Z1408,(R Z5442 u127 127),Z1408,Z1408⟩,⟨(R u109 Z2324 109),Z6735,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3614⟩⟩,⟨⟨⟨Z87,Z3996,Z87,Z87⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5013 u39 39) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1734,(R (R (R Z5686 u39 39) u103 103) u127 127),Z1734,Z1734⟩,⟨(R u49 Z2588 49),Z7349,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z275,Z4435,Z275,Z275⟩,⟨(R u93 Z1082 93),(R (R Z5147 u96 96) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z1879 45),Z6086,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u124 Z2976 124),(R Z7581 u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z4760 u39 39) u103 103),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1310,(R (R Z5326 u84 84) u127 127),Z1310,Z1310⟩,⟨(R Z2184 u108 108),Z6391,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3373⟩,⟨⟨Z554,(R (R Z4877 u39 39) u103 103),Z554,Z554⟩,⟨(R Z1437 u60 60),(R (R Z5473 u39 39) u103 103),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2382,Z6808,Z2382,Z2382⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4134,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z926,Z5059,Z926,Z926⟩,⟨(R Z1788 u39 39),(R (R Z5733 u96 96) u112 112),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2652 u60 60),(R (R Z7435 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z294,(R (R (R Z4524 u39 39) u96 96) u103 103),Z294,Z294⟩,⟨(R Z1144 u88 88),(R Z5196 u84 84),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1948,Z6170,Z1948,Z1948⟩,⟨Z3012,Z7610,Z3012,Z3012⟩⟩,⟨⟨Z477,(R Z4787 u84 84),Z477,Z477⟩,⟨Z1348,(R (R (R (R Z5365 u39 39) u84 84) u96 96) u103 103),Z1348,Z1348⟩,⟨Z2235,Z6518,Z2235,Z2235⟩,Z3456⟩,⟨⟨Z579,Z4925,Z579,Z579⟩,⟨(R u93 Z1487 93),(R Z5531 u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2490 49),Z6839,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3793,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4957,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1553,(R Z5597 u127 127),Z1553,Z1553⟩,⟨(R u49 Z2523 49),(R (R Z7074 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z182,(R Z4265 u84 84),Z182,Z182⟩,⟨Z988,(R Z5091 u96 96),Z988,Z988⟩,⟨Z1828,Z5954,Z1828,Z1828⟩,⟨(R u56 Z2789 56),(R (R (R Z7468 u16 16) u80 80) u108 108),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z340,(R (R (R Z4647 u39 39) u103 103) u127 127),Z340,Z340⟩,⟨(R u24 Z1202 24),(R (R Z5239 u39 39) u103 103),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u56 Z2047 56),Z6282,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7710,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z506,Z4817,Z506,Z506⟩,⟨Z1381,Z5422,Z1381,Z1381⟩,⟨(R u45 Z2302 45),(R Z6637 u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z724,Z4993,Z724,Z724⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5654 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2555 113),(R Z7265 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4376,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1005,(R Z5126 u127 127),Z1005,Z1005⟩,⟨Z1854,Z6030,Z1854,Z1854⟩,⟨(R u113 Z2921 113),Z7519,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z366,Z4741,Z366,Z366⟩,⟨(R u24 Z1218 24),(R (R Z5286 u39 39) u103 103),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2150,(R (R Z6338 u16 16) u80 80),Z2150,Z2150⟩,⟨Z3327,(R Z7798 u108 108),Z3327,Z3327⟩⟩,⟨⟨Z538,(R Z4850 u96 96),Z538,Z538⟩,⟨Z1412,Z5447,Z1412,Z1412⟩,⟨(R u45 Z2330 45),Z6753,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4028,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5022,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1750,(R (R (R Z5709 u39 39) u96 96) u103 103),Z1750,Z1750⟩,⟨(R u113 Z2602 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z282,(R Z4468 u127 127),Z282,Z282⟩,⟨Z1095,(R Z5156 u127 127),Z1095,Z1095⟩,⟨(R u109 Z1906 109),Z6106,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u126 (R u124 Z2983 124) 126),Z7585,(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨(R u65 Z440 65),Z4769,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1322,(R Z5330 u84 84),Z1322,Z1322⟩,⟨(R Z2188 u108 108),Z6414,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3385⟩,⟨⟨Z558,(R Z4905 u84 84),Z558,Z558⟩,⟨(R u124 Z1455 124),(R (R Z5481 u39 39) u103 103),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2394 45),Z6813,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4164,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z931 u84 84),Z5064,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1801,(R (R Z5753 u39 39) u103 103),Z1801,Z1801⟩,⟨Z2681,(R (R Z7444 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z298,(R (R Z4560 u39 39) u103 103),Z298,Z298⟩,⟨Z1148,(R (R (R Z5200 u39 39) u84 84) u103 103),Z1148,Z1148⟩,⟨Z1962,Z6194,Z1962,Z1962⟩,⟨(R u124 Z3028 124),(R Z7616 u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z486,(R (R (R Z4791 u39 39) u84 84) u103 103),Z486,Z486⟩,⟨Z1353,(R (R (R Z5374 u39 39) u84 84) u103 103),Z1353,Z1353⟩,⟨(R Z2239 u108 108),(R Z6542 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3463⟩,⟨⟨(R Z586 u16 16),Z4930,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1493 93),(R Z5535 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2497 49),(R Z6849 u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3760,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z594,(R Z4942 u84 84),Z594,Z594⟩,⟨(R u29 Z1502 29),Z5545,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2507 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z162,Z4215,Z162,Z162⟩,⟨Z941,(R Z5073 u84 84),Z941,Z941⟩,⟨(R Z1817 u103 103),(R Z5773 u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2734,(R (R Z7451 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z308,(R (R Z4591 u39 39) u103 103),Z308,Z308⟩,⟨Z1167,Z5213,Z1167,Z1167⟩,⟨Z1971,Z6218,Z1971,Z1971⟩,⟨Z3045,Z7688,Z3045,Z3045⟩⟩,⟨⟨Z495,Z4800,Z495,Z495⟩,⟨Z1358,(R Z5383 u84 84),Z1358,Z1358⟩,⟨Z2247,Z6570,Z2247,Z2247⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3842,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z671,(R Z4968 u96 96),Z671,Z671⟩,⟨(R u29 Z1565 29),(R Z5602 u96 96),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2529 49),(R Z7145 u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z191 u84 84),(R (R (R Z4284 u39 39) u84 84) u103 103),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u24 Z994 24),(R Z5101 u127 127),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1833,Z5974,Z1833,Z1833⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z7484 u16 16) u80 80),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4672 u127 127),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u24 Z1207 24),(R Z5258 u96 96),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R Z6309 u16 16) u80 80),(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨(R Z3235 u64 64),Z7727,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z511,(R Z4827 u96 96),Z511,Z511⟩,⟨Z1396,Z5431,Z1396,Z1396⟩,⟨(R u109 Z2314 109),Z6690,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z771 u80 80),(R Z5002 u96 96),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5664 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2575,(R (R Z7305 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z262,Z4386,Z262,Z262⟩,⟨Z1042,Z5132,Z1042,Z1042⟩,⟨(R Z1865 u108 108),Z6050,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2968 u60 60) u62 62),(R Z7532 u108 108),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z386,Z4751,Z386,Z386⟩,⟨(R u93 Z1281 93),(R Z5314 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2158,Z6358,Z2158,Z2158⟩,Z3351⟩,⟨⟨Z544,(R (R Z4860 u39 39) u103 103),Z544,Z544⟩,⟨Z1418,(R (R (R Z5456 u39 39) u96 96) u103 103),Z1418,Z1418⟩,⟨(R u45 Z2338 45),(R (R Z6787 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4091 u39 39) u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z901,(R (R (R Z5031 u39 39) u103 103) u112 112),Z901,Z901⟩,⟨Z1759,(R Z5718 u96 96),Z1759,Z1759⟩,⟨(R u113 Z2613 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z287,Z4487,Z287,Z287⟩,⟨Z1114,(R (R Z5166 u39 39) u103 103),Z1114,Z1114⟩,⟨Z1936,Z6130,Z1936,Z1936⟩,⟨(R u124 Z2988 124),Z7597,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z459,Z4775,Z459,Z459⟩,⟨Z1329,(R (R Z5339 u84 84) u127 127),Z1329,Z1329⟩,⟨Z2198,Z6438,Z2198,Z2198⟩,Z3422⟩,⟨⟨Z565,(R Z4910 u96 96),Z565,Z565⟩,⟨(R u29 Z1473 29),(R Z5498 u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2446,Z6831,Z2446,Z2446⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3764,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z613 u80 80) u108 108),(R Z4946 u84 84),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1508 29),Z5553,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2512 113),Z6983,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z166,Z4227,Z166,Z166⟩,⟨Z979,(R Z5079 u84 84),Z979,Z979⟩,⟨Z1821,Z5796,Z1821,Z1821⟩,⟨(R u126 Z2769 126),(R (R Z7459 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R Z324 u39 39),(R Z4603 u112 112),(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1193,(R Z5221 u127 127),Z1193,Z1193⟩,⟨Z1975,Z6250,Z1975,Z1975⟩,⟨(R u128 (R u124 Z3085 124) 128),Z7700,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨Z499,Z4804,Z499,Z499⟩,⟨Z1364,(R Z5397 u84 84),Z1364,Z1364⟩,⟨Z2260,Z6590,Z2260,Z2260⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z696,Z4973,Z696,Z696⟩,⟨(R u29 Z1569 29),(R (R Z5617 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2548,Z7202,Z2548,Z2548⟩⟩,⟨⟨(R u1 Z195 1),Z4314,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z998,(R (R Z5107 u39 39) u103 103),Z998,Z998⟩,⟨Z1837,Z5994,Z1837,Z1837⟩,⟨(R u56 Z2846 56),(R Z7494 u108 108),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z354,Z4734,Z354,Z354⟩,⟨(R u56 (R u24 Z1211 24) 56),(R Z5262 u96 96),(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R u109 Z2110 109),(R (R Z6318 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3319,Z7735,Z3319,Z3319⟩⟩,⟨⟨Z522,(R Z4838 u96 96),Z522,Z522⟩,⟨Z1404,(R (R Z5435 u39 39) u103 103),Z1404,Z1404⟩,⟨(R u109 Z2319 109),Z6723,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3988 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z776,(R Z5006 u96 96),Z776,Z776⟩,⟨Z1730,(R Z5679 u127 127),Z1730,Z1730⟩,⟨(R u49 Z2579 49),Z7330,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z267,Z4423,Z267,Z267⟩,⟨(R u93 Z1070 93),(R (R (R Z5140 u39 39) u96 96) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1869 u108 108),Z6070,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2972 u60 60) u62 62),Z7578,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨(R Z402 u88 88),Z4756,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u93 Z1293 93),(R (R (R Z5319 u39 39) u84 84) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2180,Z6378,Z2180,Z2180⟩,Z3357⟩,⟨⟨Z548,Z4869,Z548,Z548⟩,⟨Z1425,Z5464,Z1425,Z1425⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z6799 u108 108),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4120 u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z906,(R Z5046 u127 127),Z906,Z906⟩,⟨Z1763,(R (R (R (R Z5727 u39 39) u96 96) u103 103) u112 112),Z1763,Z1763⟩,⟨(R u113 Z2617 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z291,(R Z4520 u96 96),Z291,Z291⟩,⟨Z1140,(R Z5182 u127 127),Z1140,Z1140⟩,⟨Z1945,Z6146,Z1945,Z1945⟩,⟨Z2992,Z7602,Z2992,Z2992⟩⟩,⟨⟨Z472,(R Z4784 u84 84),Z472,Z472⟩,⟨Z1343,(R Z5357 u84 84),Z1343,Z1343⟩,⟨Z2210,Z6502,Z2210,Z2210⟩,Z3452⟩,⟨⟨Z573,Z4915,Z573,Z573⟩,⟨(R u93 Z1484 93),(R (R Z5524 u39 39) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6835,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3774,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z617 u80 80) u108 108),Z4954,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1534 93),Z5566,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2516 113),(R Z7009 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z176,(R Z4254 u84 84),Z176,Z176⟩,⟨(R Z984 u84 84),Z5088,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1825,(R (R (R Z5823 u39 39) u103 103) u112 112),Z1825,Z1825⟩,⟨(R u126 Z2780 126),(R (R Z7464 u16 16) u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z331,(R (R Z4628 u39 39) u103 103),Z331,Z331⟩,⟨(R Z1198 u88 88),Z5228,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u56 Z2042 56),(R Z6266 u108 108),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 Z3093 124),(R Z7705 u108 108),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z503,Z4814,Z503,Z503⟩,⟨Z1370,Z5419,Z1370,Z1370⟩,⟨(R u45 Z2298 45),Z6614,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z720 u80 80),(R (R Z4983 u39 39) u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z5631 u39 39) u103 103) u127 127),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2552 113),Z7238,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4340 u39 39) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1002 24),Z5118,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1848,Z6014,Z1848,Z1848⟩,⟨(R u56 (R u24 Z2856 24) 56),Z7512,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z360,Z4738,Z360,Z360⟩,⟨(R u24 Z1215 24),(R (R Z5277 u39 39) u103 103),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u109 Z2122 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3324,(R Z7769 u108 108),Z3324,Z3324⟩⟩,⟨⟨Z530,Z4842,Z530,Z530⟩,⟨Z1409,(R Z5443 u96 96),Z1409,Z1409⟩,⟨(R u109 Z2326 109),(R Z6741 u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3615⟩⟩,⟨⟨⟨Z88,(R (R Z4019 u39 39) u103 103),Z88,Z88⟩,⟨(R u49 (R u1 Z850 1) 49),Z5014,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1735,Z5687,Z1735,Z1735⟩,⟨(R u49 Z2589 49),Z7351,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z276,(R (R Z4439 u39 39) u103 103),Z276,Z276⟩,⟨(R u93 Z1083 93),Z5148,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z1880 45),Z6090,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u126 Z2978 126),Z7582,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u1 Z408 1),Z4761,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1311,(R Z5327 u84 84),Z1311,Z1311⟩,⟨(R Z2185 u108 108),Z6394,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3375⟩,⟨⟨Z555,(R (R (R Z4882 u39 39) u103 103) u127 127),Z555,Z555⟩,⟨Z1442,Z5474,Z1442,Z1442⟩,⟨(R u45 Z2383 45),Z6810,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4156,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z927,Z5061,Z927,Z927⟩,⟨Z1789,(R (R Z5737 u96 96) u127 127),Z1789,Z1789⟩,⟨(R u124 Z2662 124),(R (R Z7436 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z295,(R Z4525 u96 96),Z295,Z295⟩,⟨(R Z1145 u88 88),(R (R Z5197 u84 84) u96 96),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1950,(R (R Z6174 u16 16) u80 80),Z1950,Z1950⟩,⟨Z3016,(R Z7613 u108 108),Z3016,Z3016⟩⟩,⟨⟨Z478,(R (R Z4788 u84 84) u96 96),Z478,Z478⟩,⟨Z1349,(R (R Z5366 u84 84) u96 96),Z1349,Z1349⟩,⟨(R Z2236 u108 108),Z6534,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3458⟩,⟨⟨Z580,(R Z4926 u96 96),Z580,Z580⟩,⟨(R u93 Z1489 93),(R Z5532 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2492 49),(R Z6841 u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4958 u39 39) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1554 29),(R Z5598 u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2524 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z185,(R Z4274 u84 84),Z185,Z185⟩,⟨(R u24 Z990 24),Z5093,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1829,Z5958,Z1829,Z1829⟩,⟨(R u56 Z2792 56),(R (R (R Z7470 u16 16) u80 80) u108 108),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z343,(R (R (R Z4648 u39 39) u103 103) u127 127),Z343,Z343⟩,⟨(R u24 Z1203 24),(R Z5247 u96 96),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2048,Z6286,Z2048,Z2048⟩,⟨(R u128 (R u126 Z3195 126) 128),(R Z7713 u108 108),(R u128 (R u126 Z3195 126) 128),(R u128 (R u126 Z3195 126) 128)⟩⟩,⟨⟨Z507,(R (R Z4818 u39 39) u103 103),Z507,Z507⟩,⟨Z1383,(R (R Z5423 u39 39) u103 103),Z1383,Z1383⟩,⟨(R u45 Z2303 45),(R Z6638 u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z746 u16 16),(R (R Z4994 u39 39) u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5655 u39 39) u96 96) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2556 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z244,(R Z4377 u96 96),Z244,Z244⟩,⟨(R u24 Z1006 24),(R Z5127 u96 96),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1856,Z6034,Z1856,Z1856⟩,⟨(R u113 Z2928 113),Z7520,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u24 Z369 24),Z4742,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u56 (R u24 Z1219 24) 56),(R (R (R Z5291 u39 39) u103 103) u127 127),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2151,(R (R Z6341 u16 16) u80 80),Z2151,Z2151⟩,⟨Z3328,(R Z7800 u108 108),Z3328,Z3328⟩⟩,⟨⟨Z539,(R (R (R Z4851 u39 39) u96 96) u103 103),Z539,Z539⟩,⟨Z1413,Z5448,Z1413,Z1413⟩,⟨(R u45 Z2331 45),(R (R Z6779 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4045 u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5023,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1751,(R Z5710 u96 96),Z1751,Z1751⟩,⟨(R u113 Z2603 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z283,(R Z4469 u96 96),Z283,Z283⟩,⟨(R u24 Z1098 24),(R (R Z5157 u39 39) u103 103),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u109 Z1917 109),(R (R Z6110 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u126 (R u124 Z2984 124) 126),Z7586,(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨(R u65 Z441 65),Z4770,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1323,(R Z5331 u84 84),Z1323,Z1323⟩,⟨Z2189,Z6418,Z2189,Z2189⟩,Z3388⟩,⟨⟨Z559,Z4906,Z559,Z559⟩,⟨(R (R Z1460 u84 84) u96 96),(R (R Z5482 u39 39) u103 103),(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,⟨(R u45 Z2395 45),Z6814,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4168,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z932 u84 84),(R (R Z5065 u39 39) u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1811,(R Z5760 u127 127),Z1811,Z1811⟩,⟨(R u113 Z2708 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z299,Z4564,Z299,Z299⟩,⟨(R u24 Z1152 24),(R (R Z5207 u84 84) u127 127),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1963,Z6198,Z1963,Z1963⟩,⟨(R u124 Z3029 124),Z7620,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z488,(R Z4792 u84 84),Z488,Z488⟩,⟨Z1354,(R Z5375 u84 84),Z1354,Z1354⟩,⟨(R Z2240 u108 108),Z6546,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3465⟩,⟨⟨(R Z587 u16 16),Z4931,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1494 93),(R Z5536 u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2498 49),(R Z6856 u108 108),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3761,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z599,(R Z4943 u84 84),Z599,Z599⟩,⟨(R u29 Z1503 29),(R Z5550 u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2508 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z163,Z4219,Z163,Z163⟩,⟨Z957,(R Z5074 u84 84),Z957,Z957⟩,⟨Z1818,(R (R Z5789 u39 39) u103 103),Z1818,Z1818⟩,⟨(R u56 Z2746 56),(R (R Z7453 u16 16) u80 80),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z314,(R (R Z4592 u39 39) u103 103),Z314,Z314⟩,⟨Z1186,(R (R Z5214 u39 39) u103 103),Z1186,Z1186⟩,⟨Z1972,(R (R Z6234 u16 16) u80 80),Z1972,Z1972⟩,⟨(R Z3051 u127 127),(R Z7690 u108 108),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z496,Z4801,Z496,Z496⟩,⟨Z1359,(R Z5384 u84 84),Z1359,Z1359⟩,⟨Z2249,(R Z6574 u108 108),Z2249,Z2249⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3843,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z693 u16 16),Z4970,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1566 29),(R (R Z5607 u96 96) u127 127),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2530 49),(R (R Z7192 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4288 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u24 Z995 24),Z5103,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1834,Z5978,Z1834,Z1834⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R Z7486 u16 16) u80 80),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4692 u127 127),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u56 (R u24 Z1208 24) 56),(R Z5259 u96 96),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R Z6310 u16 16) u80 80),(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨Z3237,Z7728,Z3237,Z3237⟩⟩,⟨⟨Z512,Z4829,Z512,Z512⟩,⟨Z1400,(R Z5432 u96 96),Z1400,Z1400⟩,⟨(R u109 Z2315 109),Z6694,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z772 u80 80),(R Z5003 u96 96),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1712,Z5666,Z1712,Z1712⟩,⟨(R u49 Z2576 49),Z7324,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z263,(R (R Z4390 u39 39) u103 103),Z263,Z263⟩,⟨(R u29 Z1044 29),(R Z5137 u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1866 u108 108),Z6058,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2969 u60 60) u62 62),Z7533,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨Z392,(R Z4752 u84 84),Z392,Z392⟩,⟨(R u93 Z1286 93),(R (R Z5316 u84 84) u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2159,Z6362,Z2159,Z2159⟩,Z3352⟩,⟨⟨Z545,Z4861,Z545,Z545⟩,⟨Z1419,(R Z5457 u96 96),Z1419,Z1419⟩,⟨(R u109 Z2360 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4092 u39 39) u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z902,(R (R (R Z5035 u39 39) u103 103) u127 127),Z902,Z902⟩,⟨Z1760,(R (R Z5724 u96 96) u127 127),Z1760,Z1760⟩,⟨(R u113 Z2614 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z288,Z4488,Z288,Z288⟩,⟨Z1128,(R (R (R Z5171 u39 39) u103 103) u127 127),Z1128,Z1128⟩,⟨Z1937,Z6134,Z1937,Z1937⟩,⟨(R u126 Z2989 126),(R Z7598 u108 108),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z465,(R (R Z4776 u39 39) u103 103),Z465,Z465⟩,⟨Z1330,(R (R (R Z5344 u39 39) u84 84) u103 103),Z1330,Z1330⟩,⟨Z2199,Z6442,Z2199,Z2199⟩,Z3430⟩,⟨⟨Z567,Z4911,Z567,Z567⟩,⟨(R u29 Z1475 29),(R (R Z5513 u39 39) u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2456 u64 64),(R Z6832 u108 108),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3765,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z614 u80 80) u108 108),(R (R Z4947 u84 84) u112 112),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1531 93),(R (R Z5559 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2513 113),Z6984,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z167,(R Z4235 u112 112),Z167,Z167⟩,⟨Z980,(R (R (R Z5080 u39 39) u84 84) u103 103),Z980,Z980⟩,⟨Z1822,(R Z5801 u127 127),Z1822,Z1822⟩,⟨Z2770,(R (R (R Z7461 u16 16) u80 80) u108 108),Z2770,Z2770⟩⟩,⟨⟨(R Z325 u39 39),(R (R Z4623 u39 39) u103 103),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R Z1195 u88 88),(R Z5224 u96 96),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1976,Z6254,Z1976,Z1976⟩,⟨(R u124 Z3087 124),Z7701,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z500,(R (R Z4805 u39 39) u103 103),Z500,Z500⟩,⟨Z1365,(R (R Z5398 u84 84) u112 112),Z1365,Z1365⟩,⟨(R Z2266 u60 60),Z6594,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3855,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z714,(R Z4978 u127 127),Z714,Z714⟩,⟨(R u93 Z1590 93),(R Z5624 u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2549 113),Z7216,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4317,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z999,Z5108,Z999,Z999⟩,⟨Z1838,Z5998,Z1838,Z1838⟩,⟨(R u56 (R u24 Z2847 24) 56),Z7497,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4735 u84 84),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1212 24),(R (R Z5267 u96 96) u127 127),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u109 Z2115 109),(R (R (R Z6321 u16 16) u80 80) u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3320,(R Z7741 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z524,Z4839,Z524,Z524⟩,⟨Z1406,Z5436,Z1406,Z1406⟩,⟨(R u109 Z2321 109),Z6729,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3993,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5007 u96 96) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1731,(R (R Z5680 u39 39) u103 103),Z1731,Z1731⟩,⟨(R u49 Z2586 49),Z7345,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z269,Z4424,Z269,Z269⟩,⟨(R u93 Z1076 93),(R Z5141 u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1870 u108 108),(R Z6074 u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u126 (R u124 Z2973 124) 126),Z7579,(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4757 u96 96),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1304,(R Z5320 u84 84),Z1304,Z1304⟩,⟨Z2182,Z6386,Z2182,Z2182⟩,Z3359⟩,⟨⟨Z550,(R Z4875 u127 127),Z550,Z550⟩,⟨Z1427,(R (R Z5465 u39 39) u103 103),Z1427,Z1427⟩,⟨(R u109 Z2364 109),Z6803,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4126 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z907,(R Z5057 u84 84),Z907,Z907⟩,⟨Z1765,(R (R (R (R Z5731 u39 39) u96 96) u103 103) u127 127),Z1765,Z1765⟩,⟨Z2626,(R (R Z7417 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z292,(R (R (R Z4521 u39 39) u96 96) u103 103),Z292,Z292⟩,⟨(R Z1142 u88 88),(R Z5193 u84 84),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1946,Z6154,Z1946,Z1946⟩,⟨Z2999,Z7603,Z2999,Z2999⟩⟩,⟨⟨Z475,(R Z4785 u84 84),Z475,Z475⟩,⟨Z1344,(R (R Z5362 u84 84) u127 127),Z1344,Z1344⟩,⟨Z2211,(R Z6506 u108 108),Z2211,Z2211⟩,Z3454⟩,⟨⟨Z574,(R Z4920 u127 127),Z574,Z574⟩,⟨(R u93 Z1485 93),Z5525,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6836,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3780,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4955 u96 96),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5571 u127 127),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u113 Z2517 113),(R Z7017 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z178,(R Z4256 u84 84),Z178,Z178⟩,⟨(R Z985 u84 84),Z5089,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1826,(R (R (R Z5827 u39 39) u103 103) u127 127),Z1826,Z1826⟩,⟨(R Z2783 u120 120),(R (R Z7465 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z332,(R (R (R Z4631 u39 39) u103 103) u112 112),Z332,Z332⟩,⟨(R Z1199 u88 88),(R Z5234 u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u56 Z2044 56),Z6270,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7706,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨Z504,(R Z4815 u96 96),Z504,Z504⟩,⟨Z1376,(R Z5420 u96 96),Z1376,Z1376⟩,⟨(R u45 Z2299 45),Z6618,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z721 u80 80),(R Z4990 u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5642 u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2553 113),(R Z7241 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4344,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1003,(R (R Z5119 u39 39) u103 103),Z1003,Z1003⟩,⟨Z1850,Z6018,Z1850,Z1850⟩,⟨(R u56 (R u24 Z2859 24) 56),Z7513,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R u24 Z363 24),Z4739,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R Z5284 u127 127),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2136,(R (R Z6330 u16 16) u80 80),Z2136,Z2136⟩,⟨Z3325,(R Z7776 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z531,(R Z4848 u127 127),Z531,Z531⟩,⟨Z1410,Z5445,Z1410,Z1410⟩,⟨(R (R u109 Z2328 109) u125 125),Z6742,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4020 u39 39) u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5020 u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1736,(R Z5692 u127 127),Z1736,Z1736⟩,⟨(R u49 Z2590 49),(R (R Z7398 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z277,Z4444,Z277,Z277⟩,⟨(R u93 Z1088 93),(R (R Z5149 u39 39) u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1894 u39 39),Z6094,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u126 Z2979 126),Z7583,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z429,(R Z4767 u127 127),Z429,Z429⟩,⟨Z1317,(R Z5328 u84 84),Z1317,Z1317⟩,⟨(R Z2186 u108 108),Z6406,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3382⟩,⟨⟨Z556,(R Z4888 u127 127),Z556,Z556⟩,⟨(R u124 Z1443 124),Z5475,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2385 45),(R Z6811 u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4159 u39 39) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z929,(R Z5062 u96 96),Z929,Z929⟩,⟨Z1799,(R (R Z5738 u96 96) u112 112),Z1799,Z1799⟩,⟨(R u124 Z2668 124),(R (R (R Z7437 u16 16) u80 80) u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z296,Z4553,Z296,Z296⟩,⟨Z1146,(R Z5198 u84 84),Z1146,Z1146⟩,⟨Z1956,Z6178,Z1956,Z1956⟩,⟨Z3018,(R Z7614 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z479,(R Z4789 u84 84),Z479,Z479⟩,⟨Z1350,(R (R Z5367 u84 84) u96 96),Z1350,Z1350⟩,⟨(R Z2237 u108 108),Z6538,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3460⟩,⟨⟨Z581,Z4928,Z581,Z581⟩,⟨(R u93 Z1490 93),(R Z5533 u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2494 49),Z6842,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3799,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4959,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1555 29),(R Z5599 u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2525 49),Z7082,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4278 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z991,(R (R Z5094 u39 39) u103 103),Z991,Z991⟩,⟨Z1830,Z5962,Z1830,Z1830⟩,⟨(R u56 Z2796 56),(R (R (R Z7472 u16 16) u80 80) u108 108),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z347,Z4652,Z347,Z347⟩,⟨(R u24 Z1204 24),Z5251,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u56 Z2050 56),(R (R Z6294 u16 16) u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u128 (R u126 Z3198 126) 128),(R Z7714 u108 108),(R u128 (R u126 Z3198 126) 128),(R u128 (R u126 Z3198 126) 128)⟩⟩,⟨⟨Z508,Z4819,Z508,Z508⟩,⟨Z1388,Z5424,Z1388,Z1388⟩,⟨(R u45 Z2306 45),(R Z6642 u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z747 u16 16),Z4995,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5656 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2557 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z247,Z4381,Z247,Z247⟩,⟨(R u24 Z1007 24),Z5129,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1857,Z6038,Z1857,Z1857⟩,⟨(R u113 Z2939 113),Z7522,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4743 u39 39) u103 103),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u56 (R u24 Z1221 24) 56),(R Z5297 u127 127),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z2152,(R (R Z6342 u16 16) u80 80),Z2152,Z2152⟩,⟨Z3333,(R Z7818 u108 108),Z3333,Z3333⟩⟩,⟨⟨Z541,(R Z4852 u96 96),Z541,Z541⟩,⟨Z1414,(R Z5453 u127 127),Z1414,Z1414⟩,⟨(R u45 Z2333 45),(R (R Z6780 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4065,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z883,(R Z5028 u127 127),Z883,Z883⟩,⟨Z1753,(R Z5711 u96 96),Z1753,Z1753⟩,⟨(R u113 Z2604 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z284,Z4479,Z284,Z284⟩,⟨(R u24 Z1107 24),Z5158,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1924,Z6114,Z1924,Z1924⟩,⟨(R u126 (R u124 Z2985 124) 126),Z7588,(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4772,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1326,(R (R (R Z5332 u39 39) u84 84) u103 103),Z1326,Z1326⟩,⟨Z2191,(R Z6422 u108 108),Z2191,Z2191⟩,Z3408⟩,⟨⟨Z560,Z4907,Z560,Z560⟩,⟨(R u29 Z1469 29),(R (R (R Z5487 u39 39) u103 103) u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2398 45),Z6815,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3677⟩⟩,⟨⟨⟨Z139,(R Z4188 u127 127),Z139,Z139⟩,⟨(R Z933 u84 84),Z5066,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1813 u103 103),(R (R Z5762 u39 39) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2713 113),(R (R (R Z7446 u16 16) u80 80) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z300,Z4567,Z300,Z300⟩,⟨(R u24 Z1154 24),Z5208,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1966,Z6202,Z1966,Z1966⟩,⟨(R u124 Z3033 124),Z7627,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z489,(R Z4793 u84 84),Z489,Z489⟩,⟨Z1355,(R Z5376 u84 84),Z1355,Z1355⟩,⟨Z2241,Z6554,Z2241,Z2241⟩,Z3467⟩,⟨⟨(R Z588 u16 16),(R Z4936 u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1496 93),(R (R Z5541 u96 96) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2502 49),(R Z6863 u108 108),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29916 ok29916)
