import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s35345 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195253) (lf 138004682817646) (lf 57349)) (node (lf 130303739076749) (lf 139651063988320) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 7527082324569524437036) (lf 1728595) (lf 1728595)) (node (lf 62129856716849) (lf 1144026463994495052) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1122437) (lf 116553870237726) (lf 1044943974328762376) (lf 1122437)) (node (lf 9002857885867424759972) (lf 4832362524) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777879) (lf 819750793988456494) (lf 1777879) (lf 1777879)) (node (lf 9372058511608756486326) (lf 828747552714588168) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 30238650327059) (lf 95668450951214) (lf 7969930278730879074340) (lf 30238650327059)) (node (lf 9224227824150015983770) (lf 1080962874132037662) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876131) (lf 98961281581108) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 882790749048438804) (lf 3211529) (lf 3211529))) (node (node (lf 6641602578041397330052) (lf 138546787147840) (lf 8707836088069808390212) (lf 6641602578041397330052)) (node (lf 57730333745221) (lf 95668786692142) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449976939) (lf 9372026953419035902006) (lf 7449976939) (lf 7449976939)) (node (lf 3309881) (lf 101165472088112) (lf 3309881) (lf 3309881)))) (node (node (node (lf 872488965) (lf 3359103) (lf 1044953871208480856) (lf 872488965)) (node (lf 61026049777679) (lf 138546786844700) (lf 61026049777679) (lf 61026049777679)) (node (lf 51132995510293) (lf 963864884029161516) (lf 51132995510293) (lf 51132995510293)) (node (lf 132506990739664) (lf 116554675683406) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 11610988677) (lf 107214464679988) (lf 972886380559138828) (lf 11610988677)) (node (lf 93696104730989123407855638) (lf 1135019264605519900) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1826971) (lf 1080959575597252654) (lf 1826971) (lf 1826971)) (node (lf 134155989614776) (lf 1130537656016338952) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 12416376969) (lf 1144009971319988270) (lf 8707836071577133973542) (lf 12416376969)) (node (lf 1564735) (lf 138546787123230) (lf 1564735) (lf 1564735)) (node (lf 7852630117) (lf 1144013269854961716) (lf 7852630117) (lf 7852630117)) (node (lf 3391773) (lf 882790749182656534) (lf 3391773) (lf 3391773))) (node (node (lf 100617059360903) (lf 139646433034307) (lf 9003074076237361938520) (lf 100617059360903)) (node (lf 59928820162629) (lf 1144014372185554998) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639757) (lf 1144026463994478656) (lf 139104127639757) (lf 139104127639757)) (node (lf 3457353) (lf 138004547862576) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221601413) (lf 107214597963804) (lf 1099008061853302892) (lf 13221601413)) (node (lf 1369129474381430828) (lf 94564442800156) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 9003002017000365523092) (lf 9371864818334892130348) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662549) (lf 9298122900026426048596) (lf 16443662549) (lf 16443662549))) (node (node (lf 95667109314694) (lf 138549740724348) (lf 738672805482364950) (lf 95667109314694)) (node (lf 171527639580724) (lf 138546787385372) (lf 171527639580724) (lf 171527639580724)) (node (lf 6241755165) (lf 963865983540903982) (lf 6241755165) (lf 6241755165)) (node (lf 2089087) (lf 1044920335097200652) (lf 2089087) (lf 2089087))) (node (node (lf 1269907) (lf 1135014320561684532) (lf 134153707094064) (lf 1269907)) (node (lf 4362543153) (lf 131948912164894) (lf 4362543153) (lf 4362543153)) (node (lf 1892455) (lf 100060793143350) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 90170355744804) (lf 3326245) (lf 3326245))) (node (node (lf 828755251310133384) (lf 6443089987) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 130306155323533) (lf 112161461108812) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298240007368015970476) (lf 131948912312384) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3408215) (lf 1130531062167699512) (lf 3408215) (lf 3408215)))) (node (node (node (lf 10134610055) (lf 138546787147804) (lf 8707610875103090622472) (lf 10134610055)) (node (lf 31339638579237) (lf 918833285130780700) (lf 31339638579237) (lf 31339638579237)) (node (lf 122609976533143) (lf 1080958476085887020) (lf 122609976533143) (lf 122609976533143)) (node (lf 69826975031351) (lf 1144052852273938528) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12013723795) (lf 107213927071788) (lf 9003074039953478221846) (lf 12013723795)) (node (lf 94905178124558540946620442) (lf 94564442800158) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 17114587351) (lf 9298239972726016966702) (lf 17114587351) (lf 17114587351)) (node (lf 8389402689) (lf 108862054187022) (lf 8389402689) (lf 8389402689))) (node (node (lf 1351843) (lf 1144021519950659638) (lf 1062958376059502648) (lf 1351843)) (node (lf 125908377247941) (lf 94569274802220) (lf 125908377247941) (lf 125908377247941)) (node (lf 15503777959) (lf 954863182198456374) (lf 15503777959) (lf 15503777959)) (node (lf 3178801) (lf 1130511269750145062) (lf 3178801) (lf 3178801))) (node (node (lf 59926672416811) (lf 1144030866671910996) (lf 59926672416811) (lf 59926672416811)) (node (lf 12322920488879339945998) (lf 139649252048992) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 140203907735727) (lf 116554675683400) (lf 140203907735727) (lf 140203907735727)) (node (lf 3539297) (lf 1071964473856475204) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1106053) (lf 3277175) (lf 138005219688566) (lf 1106053)) (node (lf 1062952877763674252) (lf 1144046259834699888) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16309199059) (lf 8855247897879028072492) (lf 16309199059) (lf 16309199059)) (node (lf 62129722499121) (lf 9298113888429124780108) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1006739467) (lf 131954482479134) (lf 1107994369112064008) (lf 1006739467)) (node (lf 9002857885867424645268) (lf 117653516058652) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1007709) (lf 7822239238048180518958) (lf 1007709) (lf 1007709)) (node (lf 16577798361) (lf 138001997955080) (lf 16577798361) (lf 16577798361))) (node (node (lf 12282159251) (lf 918829986596020270) (lf 9002947946860493013028) (lf 12282159251)) (node (lf 4362575901) (lf 954863182198259742) (lf 4362575901) (lf 4362575901)) (node (lf 1892515) (lf 918833285265195060) (lf 1892515) (lf 1892515)) (node (lf 3326217) (lf 972862741596012564) (lf 3326217) (lf 3326217))) (node (node (lf 8412526040113556504708) (lf 112163272884296) (lf 972891882009591888) (lf 8412526040113556504708)) (node (lf 48933703852041) (lf 98967321313332) (lf 48933703852041) (lf 48933703852041)) (node (lf 9224444023324234301610) (lf 116553870278720) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506491) (lf 138001863180336) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409392645) (lf 3473791) (lf 1071975468972752984) (lf 1409392645)) (node (lf 91277957943849737030778894) (lf 11274879004) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102762974726248130400632852) (lf 1144008871808335916) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662515) (lf 117654187327566) (lf 16443662515) (lf 16443662515))) (node (node (lf 918828891447050372) (lf 11274879011) (lf 108861181001742) (lf 918828891447050372)) (node (lf 101717107859607) (lf 131948912164892) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056395) (lf 954858784151896110) (lf 2056395) (lf 2056395)) (node (lf 2089211) (lf 698139315498287116) (lf 2089211) (lf 2089211))) (node (node (lf 1515669) (lf 107214463828020) (lf 882806686598234160) (lf 1515669)) (node (lf 8523358271) (lf 6443040798) (lf 8523358271) (lf 8523358271)) (node (lf 7852564517) (lf 963869282746941492) (lf 7852564517) (lf 7852564517)) (node (lf 3522845) (lf 936833944711200790) (lf 3522845) (lf 3522845))) (node (node (lf 8486285992611741450374) (lf 954875284275494988) (lf 9076870070726705397868) (lf 8486285992611741450374)) (node (lf 100344827939109294114947140) (lf 116559507521600) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057823949) (lf 131948912164928) (lf 132507057823949) (lf 132507057823949)) (node (lf 3359055) (lf 135250333057072) (lf 3359055) (lf 3359055)))) (node (node (node (lf 7231862348606289805445) (lf 13086818332) (lf 1108015258960576620) (lf 7231862348606289805445)) (node (lf 1466419) (lf 819750793317302300) (lf 1466419) (lf 1466419)) (node (lf 65426781003799) (lf 1080958476085739564) (lf 65426781003799) (lf 65426781003799)) (node (lf 16980549861) (lf 1144030862041153620) (lf 16980549861) (lf 16980549861))) (node (node (lf 1171593) (lf 783720896249823267) (lf 1062931982679670806) (lf 1171593)) (node (lf 12416639157) (lf 1144052852273938460) (lf 12416639157) (lf 12416639157)) (node (lf 16980353229) (lf 7896161322331974303790) (lf 16980353229) (lf 16980353229)) (node (lf 1148555360443678910) (lf 1098963530625744908) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10478164998020038606860) (lf 100060054945846) (lf 1071986461069115440) (lf 10478164998020038606860)) (node (lf 680003) (lf 1135023662652096542) (lf 680003) (lf 680003)) (node (lf 7986864231) (lf 1080963973643763766) (lf 7986864231) (lf 7986864231)) (node (lf 3260711) (lf 936838892849070116) (lf 3260711) (lf 3260711))) (node (node (lf 1044936279962452104) (lf 138546787237955) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8117504253868195217548) (lf 131952670539854) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826572574799) (lf 1144046255204073536) (lf 69826572574799) (lf 69826572574799)) (node (lf 3277145) (lf 108864805044251) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13355901063) (lf 139651063988252) (lf 972852292208689160) (lf 13355901063)) (node (lf 64325255864357) (lf 98962489376796) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798002144061571222) (lf 9372026947921477763116) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880247) (lf 129752774959212) (lf 16577880247) (lf 16577880247))) (node (node (lf 46731190509587) (lf 94564442988588) (lf 882795691481890852) (lf 46731190509587)) (node (lf 1548443) (lf 95661806960670) (lf 1548443) (lf 1548443)) (node (lf 843877) (lf 819754094670823476) (lf 843877) (lf 843877)) (node (lf 3162371) (lf 972862741193359374) (lf 3162371) (lf 3162371))) (node (node (lf 1351717) (lf 112163272884288) (lf 9002983986652628320312) (lf 1351717)) (node (lf 1026932878448541828) (lf 94569275064364) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13282160193960349040712) (lf 1135007169977630774) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3375413) (lf 1130517866820010022) (lf 3375413) (lf 3375413))) (node (node (lf 59926672416805) (lf 1080981571400237142) (lf 59926672416805) (lf 59926672416805)) (node (lf 62127843434573) (lf 6641611587432091074604) (lf 62127843434573) (lf 62127843434573)) (node (lf 1080995317913796782) (lf 1135024762163740744) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3211625) (lf 1107993270875504708) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1044949473161969744) (lf 1597573)) (node (lf 26941189349391) (lf 95660598870044) (lf 26941189349391) (lf 26941189349391)) (node (lf 16309182611) (lf 819749695416352812) (lf 16309182611) (lf 16309182611)) (node (lf 132507192107241) (lf 9298122895628379537484) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 24740957888523) (lf 139646432993310) (lf 8707836055084459556872) (lf 24740957888523)) (node (lf 34638441930775) (lf 139646432968732) (lf 34638441930775) (lf 34638441930775)) (node (lf 1827037) (lf 9297978763947629002798) (lf 1827037) (lf 1827037)) (node (lf 16443580601) (lf 1130522262853320712) (lf 16443580601) (lf 16443580601))) (node (node (lf 14429905047) (lf 107214061436974) (lf 9076861023945032040484) (lf 14429905047)) (node (lf 8389107765) (lf 1135007169977434142) (lf 8389107765) (lf 8389107765)) (node (lf 1990851) (lf 8855355988668131672116) (lf 1990851) (lf 1990851)) (node (lf 3162383) (lf 1071941933398343700) (lf 3162383) (lf 3162383))) (node (node (lf 10847144907794593103878) (lf 116561319460936) (lf 1062968272603676760) (lf 10847144907794593103878)) (node (lf 5302231115) (lf 98967321575476) (lf 5302231115) (lf 5302231115)) (node (lf 62129722466349) (lf 138546787188800) (lf 62129722466349) (lf 62129722466349)) (node (lf 3408193) (lf 114359611818032) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630683653) (lf 3211649) (lf 1130533264412213352) (lf 4630683653)) (node (lf 1071952929991475342) (lf 139649252048924) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134704738771141) (lf 94564443029548) (lf 134704738771141) (lf 134704738771141)) (node (lf 2007157) (lf 131948912312398) (lf 2007157) (lf 2007157))) (node (node (lf 43433863536651) (lf 13087604814) (lf 9076861011850404134926) (lf 43433863536651)) (node (lf 7010591510958326464662) (lf 1080980466318344220) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321749) (lf 1144009971320029230) (lf 6510321749) (lf 6510321749)) (node (lf 8389566573) (lf 85221546786828) (lf 8389566573) (lf 8389566573))) (node (node (lf 1515657) (lf 954862082686738484) (lf 936856480001851440) (lf 1515657)) (node (lf 4228243487) (lf 112155421147166) (lf 4228243487) (lf 4228243487)) (node (lf 15638241477) (lf 1080962874132398132) (lf 15638241477) (lf 15638241477)) (node (lf 3473695) (lf 1130531059885998102) (lf 3473695) (lf 3473695))) (node (node (lf 92919941079177) (lf 112163273048140) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344827939107644646129676) (lf 138549740404800) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057627309) (lf 116554675683392) (lf 132507057627309) (lf 132507057627309)) (node (lf 3244369) (lf 108864000450616) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2617319431) (lf 13086867484) (lf 1130538762373087342) (lf 2617319431)) (node (lf 12282405043) (lf 95662746484764) (lf 12282405043) (lf 12282405043)) (node (lf 12618104422856248672278) (lf 954857685445673004) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443547829) (lf 1080981565830070358) (lf 16443547829) (lf 16443547829))) (node (node (lf 14026907785) (lf 810742495423397932) (lf 8707691947592964833302) (lf 14026907785)) (node (lf 12416622761) (lf 11275075614) (lf 12416622761) (lf 12416622761)) (node (lf 8523620447) (lf 9371900848231422787630) (lf 8523620447) (lf 8523620447)) (node (lf 8523849841) (lf 1130485979371716622) (lf 8523849841) (lf 8523849841))) (node (node (lf 10551960982613777399830) (lf 954863182198366262) (lf 7674728341350577111096) (lf 10551960982613777399830)) (node (lf 1728707) (lf 1144031961552699422) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 100060793208886) (lf 16577798375) (lf 16577798375)) (node (lf 3391789) (lf 1062939682415673380) (lf 3391789) (lf 3391789))) (node (node (lf 11745468587) (lf 963886881576763476) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898083468) (lf 1080980470076670036) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 61029808201775) (lf 112156629106760) (lf 61029808201775) (lf 61029808201775)) (node (lf 3473755) (lf 936856485035114564) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1188989884648439812) (lf 95662008287262) (lf 9002839845076273135624) (lf 1188989884648439812)) (node (lf 93091568025198314593337380) (lf 918834384642424860) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1777753) (lf 7527082325669036064814) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 698139315229851656) (lf 16577781975) (lf 16577781975))) (node (node (lf 12147925139) (lf 1144008871808360492) (lf 7674674287159932289060) (lf 12147925139)) (node (lf 1564827) (lf 1080959575597105182) (lf 1564827) (lf 1564827)) (node (lf 876647) (lf 98961281515572) (lf 876647) (lf 876647)) (node (lf 3293443) (lf 1062934733740933134) (lf 3293443) (lf 3293443))) (node (node (lf 99517413531813) (lf 116561319460928) (lf 972886384317235268) (lf 99517413531813)) (node (lf 126458200121538) (lf 810743601713020974) (lf 126458200121538) (lf 126458200121538)) (node (lf 16175145191) (lf 963870382258569270) (lf 16175145191) (lf 16175145191)) (node (lf 3506485) (lf 1130531060959739942) (lf 3506485) (lf 3506485))) (node (node (lf 90671650296583557193433100) (lf 1144031966183538774) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 53331750395977) (lf 7527055302971760164908) (lf 53331750395977) (lf 53331750395977)) (node (lf 1974385) (lf 139646433230920) (lf 1974385) (lf 1974385)) (node (lf 3342697) (lf 118760544624728) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1597579) (lf 3441021) (lf 1130534362313244752) (lf 1597579)) (node (lf 61026184060943) (lf 116553869934620) (lf 61026184060943) (lf 61026184060943)) (node (lf 46734814781461) (lf 94562832351276) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507124990184) (lf 1144026463994642508) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 9887652997285959254020) (lf 107213927809068) (lf 7674584201973245181964) (lf 9887652997285959254020)) (node (lf 65424633258007) (lf 112155421147164) (lf 65424633258007) (lf 65424633258007)) (node (lf 1810587) (lf 95662746632238) (lf 1810587) (lf 1810587)) (node (lf 135256306679992) (lf 1130533257969762312) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 14563860629) (lf 1080971124630487086) (lf 8707745999584586399782) (lf 14563860629)) (node (lf 12685058221) (lf 116553870213150) (lf 12685058221) (lf 12685058221)) (node (lf 7315726437) (lf 963869282075787316) (lf 7315726437) (lf 7315726437)) (node (lf 3162391) (lf 1130494776001740822) (lf 3162391) (lf 3162391))) (node (node (lf 96218610196615) (lf 13087014984) (lf 1099008064738984044) (lf 96218610196615)) (node (lf 1053954476615417994) (lf 954863187835650102) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 110016824881924623227781164) (lf 963882476215304256) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3178821) (lf 138003205521456) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074084997) (lf 13087604764) (lf 1130537662458789992) (lf 11074084997)) (node (lf 35737416622125) (lf 918828887084204060) (lf 35737416622125) (lf 35737416622125)) (node (lf 9003002018649834406084) (lf 918828887218683948) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13724936101522781667380) (lf 1144046255204073550) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 9961448981879698046982) (lf 11275075651) (lf 891820488291549204) (lf 9961448981879698046982)) (node (lf 9076653869361651826838) (lf 1080981565829988380) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820749) (lf 8855355985369596788782) (lf 6241820749) (lf 6241820749)) (node (lf 1139548161054703804) (lf 108862054170636) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 972878684649324680) (lf 107214464090164) (lf 114362497499184) (lf 972878684649324680)) (node (lf 17114325175) (lf 1080976068271767582) (lf 17114325175) (lf 17114325175)) (node (lf 15906676901) (lf 9372026952319524274228) (lf 15906676901) (lf 15906676901)) (node (lf 3195173) (lf 1130534358420930582) (lf 3195173) (lf 3195173))) (node (node (lf 128104447402121) (lf 1144026468625399884) (lf 128104447402121) (lf 128104447402121)) (node (lf 112713566560397) (lf 11275075656) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127393965) (lf 117654187327552) (lf 139104127393965) (lf 139104127393965)) (node (lf 3424597) (lf 972878684984377400) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9597689991) (lf 6442999836) (lf 7674584199774221926408) (lf 9597689991)) (node (lf 16308953267) (lf 1080959575597105180) (lf 16308953267) (lf 16308953267)) (node (lf 119311441649815) (lf 963864884700430380) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664330421) (lf 9372026971011221946454) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1204243) (lf 107213927022636) (lf 972886381230227478) (lf 1204243)) (node (lf 499755) (lf 94562295316510) (lf 499755) (lf 499755)) (node (lf 6376054815) (lf 9371909855430677545006) (lf 6376054815) (lf 6376054815)) (node (lf 8523751489) (lf 85221681004558) (lf 8523751489) (lf 8523751489))) (node (node (lf 303139) (lf 1080963973643788342) (lf 9002893914660080746552) (lf 303139)) (node (lf 97926090784102505085681668) (lf 1135039055815114782) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911047) (lf 918834384776822838) (lf 16040911047) (lf 16040911047)) (node (lf 3408175) (lf 137999849750566) (lf 3408175) (lf 3408175))) (node (node (lf 15772016811) (lf 1080980471888609364) (lf 15772016811) (lf 15772016811)) (node (lf 12322920488879407095882) (lf 1135024765116842070) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 140203907735787) (lf 6443089992) (lf 140203907735787) (lf 140203907735787)) (node (lf 3375457) (lf 1044942876092203076) (lf 3375457) (lf 3375457)))) (node (node (node (lf 145140366778372) (lf 13086752798) (lf 8560172030501967134728) (lf 145140366778372)) (node (lf 101716973625493) (lf 100062001020956) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287332425) (lf 810743596881182766) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310421687) (lf 747682759421771784) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 14295408773) (lf 95668450885678) (lf 8781532974780047196196) (lf 14295408773)) (node (lf 2056371) (lf 918833285130780702) (lf 2056371) (lf 2056371)) (node (lf 106994141370981130044981282) (lf 1080962874132135988) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3482023) (lf 1107970730014720014) (lf 3482023) (lf 3482023))) (node (node (lf 125906229469349) (lf 6442999872) (lf 7969930296323065118788) (lf 125906229469349)) (node (lf 1035945575395639430) (lf 918829992770109486) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789388457) (lf 1080963973644025910) (lf 132506789388457) (lf 132506789388457)) (node (lf 3424567) (lf 1130534359494672422) (lf 3424567) (lf 3424567))) (node (node (lf 90673421238057828838834188) (lf 138546787385379) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12396716465226540220488) (lf 8855220876281263800364) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 7584211049) (lf 963882476215320652) (lf 7584211049) (lf 7584211049)) (node (lf 3162479) (lf 138004280164456) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 155653) (lf 3277173) (lf 134153707413620) (lf 155653)) (node (lf 846771849111306380) (lf 1135039055815114819) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5839167571) (lf 7822230229749414133804) (lf 5839167571) (lf 5839167571)) (node (lf 62129722695729) (lf 7896161338824648720460) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11342520453) (lf 6442999838) (lf 1062958372838277128) (lf 11342520453)) (node (lf 9002857885867424759956) (lf 112155286831132) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777877) (lf 819750794525327406) (lf 1777877) (lf 1777877)) (node (lf 16577896681) (lf 882790748243132424) (lf 16577896681) (lf 16577896681))) (node (node (lf 47832447049751) (lf 95662344003630) (lf 8560226089090658467876) (lf 47832447049751)) (node (lf 1548349) (lf 1135006070465789982) (lf 1548349) (lf 1548349)) (node (lf 1925351) (lf 98962489540660) (lf 1925351) (lf 1925351)) (node (lf 3227913) (lf 108862054236180) (lf 3227913) (lf 3227913))) (node (node (lf 8412526040113757855906) (lf 138551552344128) (lf 9003074065242245660740) (lf 8412526040113757855906)) (node (lf 48933166948361) (lf 1080959579355742254) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040960235) (lf 9372080996614564446262) (lf 16040960235) (lf 16040960235)) (node (lf 3359035) (lf 101163324604464) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409359877) (lf 3383707) (lf 1130531064315183192) (lf 1409359877)) (node (lf 91276186993368266130636814) (lf 139646432690204) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 64327135043605) (lf 94564442964012) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913395) (lf 1080980466318344270) (lf 7986913395) (lf 7986913395))) (node (node (lf 13758472325) (lf 100066833752118) (lf 9076861010750892507148) (lf 13758472325)) (node (lf 93696104703966975552176150) (lf 1144026463994478620) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728715) (lf 1135002771931004974) (lf 1728715) (lf 1728715)) (node (lf 1024123) (lf 1107970729612066824) (lf 1024123) (lf 1024123))) (node (node (lf 14563860617) (lf 819754092724666420) (lf 8781623047872106397734) (lf 14563860617)) (node (lf 4362592311) (lf 139646432968734) (lf 4362592311) (lf 4362592311)) (node (lf 7315693637) (lf 954862083492184116) (lf 7315693637) (lf 7315693637)) (node (lf 3440925) (lf 1130511268676403222) (lf 3440925) (lf 3440925))) (node (node (lf 127005875364007) (lf 139651063988296) (lf 9076861052532334362712) (lf 127005875364007)) (node (lf 44535388872717) (lf 11274879040) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639725) (lf 116553870327872) (lf 139104127639725) (lf 139104127639725)) (node (lf 3375437) (lf 130852286480432) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11074183301) (lf 4496818204) (lf 1130537662727225452) (lf 11074183301)) (node (lf 1369155862660497452) (lf 1080958476085461020) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 9003002018649834291348) (lf 954857684640317484) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443662517) (lf 9371909876321398472788) (lf 16443662517) (lf 16443662517))) (node (node (lf 9597722761) (lf 138551552704636) (lf 7674584207470803320854) (lf 9597722761)) (node (lf 171528109367350) (lf 139646433230876) (lf 171528109367350) (lf 171528109367350)) (node (lf 8389369885) (lf 95663954706478) (lf 8389369885) (lf 8389369885)) (node (lf 8523800687) (lf 1130531059214909452) (lf 8523800687) (lf 8523800687))) (node (node (lf 1269899) (lf 1144013269854871604) (lf 1071971067906097200) (lf 1269899)) (node (lf 11806208975238779568176) (lf 138546787237918) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7449944167) (lf 954863182198341686) (lf 7449944167) (lf 7449944167)) (node (lf 3162407) (lf 882795697320525860) (lf 3162407) (lf 3162407))) (node (node (lf 1044936279962468516) (lf 13087014990) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 130306960629957) (lf 1080976072030158924) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298226494919463764140) (lf 138546787385408) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3424599) (lf 1062950677531951160) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11208351879) (lf 138551552344092) (lf 828737101985349640) (lf 11208351879)) (node (lf 31339638579221) (lf 98961281417244) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116066455) (lf 1135001672419639340) (lf 135804116066455) (lf 135804116066455)) (node (lf 13798700558169410289718) (lf 9372081028500401651824) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 7748434236364146507923) (lf 954857684640227372) (lf 9076861016248450646038) (lf 7748434236364146507923)) (node (lf 1564861) (lf 1080958476085461022) (lf 1564861) (lf 1564861)) (node (lf 17047478486) (lf 9372026949020989390894) (lf 17047478486) (lf 17047478486)) (node (lf 7584096321) (lf 138001998004238) (lf 7584096321) (lf 7584096321))) (node (node (lf 1368227) (lf 4832387136) (lf 1098987173078532152) (lf 1368227)) (node (lf 117111747289221) (lf 94569274867756) (lf 117111747289221) (lf 117111747289221)) (node (lf 1908841) (lf 963870381587415094) (lf 1908841) (lf 1908841)) (node (lf 3211569) (lf 108862792491046) (lf 3211569) (lf 3211569))) (node (node (lf 24741897609229) (lf 117654187327555) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 1135039058768003184) (lf 1712209) (lf 1712209)) (node (lf 140203773485231) (lf 1135023662652096584) (lf 140203773485231) (lf 140203773485231)) (node (lf 3309923) (lf 1130534361507938372) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1138821) (lf 3342711) (lf 972891879123910736) (lf 1138821)) (node (lf 1062952877763625100) (lf 1144052852273938499) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14295916691) (lf 9297969755648862617644) (lf 14295916691) (lf 14295916691)) (node (lf 7584161841) (lf 9371900864724097204300) (lf 7584161841) (lf 7584161841))) (node (node (lf 9597722763) (lf 138546786885662) (lf 7969930263337716285448) (lf 9597722763)) (node (lf 1499191) (lf 6442975260) (lf 1499191) (lf 1499191)) (node (lf 680011) (lf 7896026214343152943150) (lf 680011) (lf 680011)) (node (lf 16577798329) (lf 936833943771676680) (lf 16577798329) (lf 16577798329))) (node (node (lf 14429642899) (lf 918841538044854318) (lf 9076734923155465437220) (lf 14429642899)) (node (lf 8389140541) (lf 963870381587218462) (lf 8389140541) (lf 8389140541)) (node (lf 1990891) (lf 7822338320538517733428) (lf 1990891) (lf 1990891)) (node (lf 3195149) (lf 1044920335634071572) (lf 3195149) (lf 3195149))) (node (node (lf 1368103) (lf 5235081283) (lf 1044949476047650896) (lf 1368103)) (node (lf 57729796874249) (lf 98967321378868) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941613) (lf 117653516124224) (lf 1941613) (lf 1941613)) (node (lf 3522875) (lf 13288824880) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483134469) (lf 3506559) (lf 1130534362850115672) (lf 2483134469)) (node (lf 131403384938639) (lf 112161460944924) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726246480931749908) (lf 918828887084433452) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577880275) (lf 1080981565829988430) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171471) (lf 11275624520) (lf 972855590743572494) (lf 1171471)) (node (lf 135802102669479) (lf 138546787237916) (lf 135802102669479) (lf 135802102669479)) (node (lf 1663131) (lf 95663954657326) (lf 1663131) (lf 1663131)) (node (lf 2056435) (lf 698140415009931276) (lf 2056435) (lf 2056435))) (node (node (lf 1777813) (lf 107214463893556) (lf 108863999639600) (lf 1777813)) (node (lf 4228309039) (lf 131948912115742) (lf 4228309039) (lf 4228309039)) (node (lf 6778560549) (lf 8855401024664405458996) (lf 6778560549) (lf 6778560549)) (node (lf 3359007) (lf 1130517865746268182) (lf 3359007) (lf 3359007))) (node (node (lf 8486322021408760414342) (lf 963882483530252364) (lf 9076897092324469669996) (lf 8486322021408760414342)) (node (lf 100344237589254090412032012) (lf 117659019165760) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057823917) (lf 138546787237952) (lf 132507057823917) (lf 132507057823917)) (node (lf 3408207) (lf 138005219033136) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1105927) (lf 112155286855708) (lf 1130538762238869612) (lf 1105927)) (node (lf 3691421747) (lf 95661806960668) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856315822162) (lf 1135001672419491884) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 16980549845) (lf 9298239993616737894484) (lf 16980549845) (lf 16980549845))) (node (node (lf 14026924169) (lf 783720904101576748) (lf 1098960780235505686) (lf 14026924169)) (node (lf 12416639145) (lf 95668786282526) (lf 12416639145) (lf 12416639145)) (node (lf 1826911) (lf 954858784957300782) (lf 1826911) (lf 1826911)) (node (lf 1148555360443547838) (lf 1107970729880502284) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 85837127663780156267462668) (lf 107214598045750) (lf 1099008059235991600) (lf 85837127663780156267462668)) (node (lf 1614019) (lf 117654187327518) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 1135007169977516086) (lf 7449927719) (lf 7449927719)) (node (lf 3309863) (lf 1130517866685792292) (lf 3309863) (lf 3309863))) (node (node (lf 1400875) (lf 138551552344142) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 138549740404814) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856700463) (lf 1144052852273938496) (lf 62129856700463) (lf 62129856700463)) (node (lf 3359067) (lf 108864805756996) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13356032135) (lf 11275624478) (lf 891813890416377864) (lf 13356032135)) (node (lf 64325255864341) (lf 1080962874132037660) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076770979996205891734) (lf 9372080991117006307372) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783975) (lf 698134917183275016) (lf 17114783975) (lf 17114783975))) (node (node (lf 29139004465157) (lf 107213927219244) (lf 108862657396772) (lf 29139004465157)) (node (lf 2056381) (lf 954858784151683102) (lf 2056381) (lf 2056381)) (node (lf 876645) (lf 8855256909476329340980) (lf 876645) (lf 876645)) (node (lf 3195139) (lf 1130522263255973902) (lf 3195139) (lf 3195139))) (node (node (lf 10773132750418740527108) (lf 5235040320) (lf 8781713129760258621496) (lf 10773132750418740527108)) (node (lf 1026937276495052932) (lf 1080958479844114476) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1621353597059760200) (lf 954863183003811894) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3391797) (lf 972868789379727398) (lf 3391797) (lf 3391797))) (node (node (lf 33538393350157) (lf 1135024762163740739) (lf 33538393350157) (lf 33538393350157)) (node (lf 53331750412361) (lf 6715398563727063498796) (lf 53331750412361) (lf 53331750412361)) (node (lf 1144046262788374702) (lf 1144031961552699464) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3228009) (lf 1130538759554515012) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1335431) (lf 3375485) (lf 1130531063778312272) (lf 1335431)) (node (lf 61026184060971) (lf 98959536406556) (lf 61026184060971) (lf 61026184060971)) (node (lf 1744981) (lf 7822239236948668891180) (lf 1744981) (lf 1744981)) (node (lf 132507192107217) (lf 9371909871923351961676) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 42333143932939) (lf 139651063988254) (lf 9003074032256896827400) (lf 42333143932939)) (node (lf 31339772698647) (lf 6443040796) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810643) (lf 9371765740242601426990) (lf 1810643) (lf 1810643)) (node (lf 16443449529) (lf 1044920334828765192) (lf 16443449529) (lf 16443449529))) (node (node (lf 963870385950048390) (lf 1080959575597105187) (lf 972868784883105830) (lf 963870385950048390)) (node (lf 4094009373) (lf 4832362526) (lf 4094009373) (lf 4094009373)) (node (lf 1990819) (lf 9298077846437966217268) (lf 1990819) (lf 1990819)) (node (lf 3244303) (lf 1098963531162615828) (lf 3244303) (lf 3244303))) (node (node (lf 10847144912192639614982) (lf 117653516124227) (lf 1071975471858434136) (lf 10847144912192639614982)) (node (lf 15772262603) (lf 1080962877890625588) (lf 15772262603) (lf 15772262603)) (node (lf 68726792233005) (lf 139646433034304) (lf 68726792233005) (lf 68726792233005)) (node (lf 3506497) (lf 114357464334384) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630814725) (lf 11275624515) (lf 1071984265065775208) (lf 4630814725)) (node (lf 1071961176664260750) (lf 783720896249823260) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311307415701) (lf 1080958476085690412) (lf 119311307415701) (lf 119311307415701)) (node (lf 68727329415221) (lf 138546787385422) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 25840603750407) (lf 116561320149076) (lf 7674584206371291693076) (lf 25840603750407)) (node (lf 9076653869361651925158) (lf 1135023662652096540) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321741) (lf 7822338317239982850094) (lf 6510321741) (lf 6510321741)) (node (lf 114852565098911132447113276) (lf 828747552983023628) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1777801) (lf 963869282075697204) (lf 972885277557686320) (lf 1777801)) (node (lf 8523341871) (lf 954875276826345502) (lf 8523341871) (lf 8523341871)) (node (lf 15638241445) (lf 1135006070466150452) (lf 15638241445) (lf 15638241445)) (node (lf 3490079) (lf 1062934734277804054) (lf 3490079) (lf 3490079))) (node (node (lf 128104447402149) (lf 1080976068271767619) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344827939109294114897932) (lf 139649252048960) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127590605) (lf 1080980466318344256) (lf 139104127590605) (lf 139104127590605)) (node (lf 3342675) (lf 138001998348344) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1543626759) (lf 116561319460892) (lf 891795198718427144) (lf 1543626759)) (node (lf 12148170899) (lf 954858784151683100) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748167) (lf 8855392013067104190508) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443416757) (lf 1135024762163822678) (lf 16443416757) (lf 16443416757))) (node (node (lf 1712269) (lf 94562496806956) (lf 891820488425766934) (lf 1712269)) (node (lf 12416622761) (lf 138549740404766) (lf 12416622761) (lf 12416622761)) (node (lf 6510338079) (lf 963865984212058158) (lf 6510338079) (lf 6510338079)) (node (lf 8523849825) (lf 738675560569667598) (lf 8523849825) (lf 8523849825))) (node (node (lf 10551960982613777399822) (lf 954870335600754742) (lf 7969876246530466807864) (lf 10551960982613777399822)) (node (lf 1613893) (lf 131948912312350) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 100062001168438) (lf 15638257863) (lf 15638257863)) (node (lf 3457325) (lf 1071946881670430756) (lf 3457325) (lf 3457325))) (node (node (lf 11611234443) (lf 116554675683395) (lf 11611234443) (lf 11611234443)) (node (lf 61028331806795) (lf 1144030864859971668) (lf 61028331806795) (lf 61028331806795)) (node (lf 69826438094895) (lf 1080976068271767624) (lf 69826438094895) (lf 69826438094895)) (node (lf 3490139) (lf 1130517868833275972) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1188989884648439812) (lf 98960543219742) (lf 891820487486242824) (lf 1188989884648439812)) (node (lf 93091568025198314593337364) (lf 100060793061404) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287348821) (lf 810743595673223214) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781943) (lf 698140414741495816) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295408787) (lf 810743594935025710) (lf 891820489365291044) (lf 14295408787)) (node (lf 2056383) (lf 1135002771930857502) (lf 2056383) (lf 2056383)) (node (lf 843843) (lf 954862082686713908) (lf 843843) (lf 843843)) (node (lf 3326211) (lf 1071941932995690510) (lf 3326211) (lf 3326211))) (node (node (lf 95119098552453) (lf 117653516083264) (lf 1044943978355294276) (lf 95119098552453)) (node (lf 117661100425350) (lf 819750800967778350) (lf 117661100425350) (lf 117661100425350)) (node (lf 132506789404841) (lf 8855401025763917086774) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522869) (lf 1062940781927301158) (lf 3522869) (lf 3522869))) (node (node (lf 90673421238059478307651620) (lf 131952334995552) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62127843418185) (lf 7822203208151649861676) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946281) (lf 1135039055815114824) (lf 62129856946281) (lf 62129856946281)) (node (lf 3195245) (lf 118760544362584) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1597587) (lf 3473789) (lf 1130537660848177232) (lf 1597587)) (node (lf 25841409253391) (lf 117653515780124) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327403610181) (lf 918828887084367916) (lf 64327403610181) (lf 64327403610181)) (node (lf 1085498367919587536) (lf 9298239989218691383372) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 9887797121270128132100) (lf 95668787241006) (lf 882782497342357516) (lf 9887797121270128132100)) (node (lf 65424633159703) (lf 954875276826345500) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827027) (lf 954858784151830574) (lf 1827027) (lf 1827027)) (node (lf 135256306548920) (lf 1071941932593037320) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 1237129) (lf 1135002771931029550) (lf 8781532975879558823974) (lf 1237129)) (node (lf 16980091061) (lf 117653516058654) (lf 16980091061) (lf 16980091061)) (node (lf 7852597349) (lf 98962489589812) (lf 7852597349) (lf 7852597349)) (node (lf 3277079) (lf 85222217875478) (lf 3277079) (lf 3277079))) (node (node (lf 127005338443943) (lf 131954482479176) (lf 1108015263993741420) (lf 127005338443943)) (node (lf 1679437) (lf 100066833203254) (lf 1679437) (lf 1679437)) (node (lf 139104396091627) (lf 112156629106752) (lf 139104396091627) (lf 139104396091627)) (node (lf 3195205) (lf 127553751547952) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221568645) (lf 94562496643100) (lf 1130538761970434152) (lf 13221568645)) (node (lf 62125695688749) (lf 94563234840604) (lf 62125695688749) (lf 62125695688749)) (node (lf 8117540287063797563540) (lf 7822338316140471222316) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13724904574675183108148) (lf 1144052852273938510) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 9961593105863866925062) (lf 13087604832) (lf 7969876226739257507860) (lf 9961593105863866925062)) (node (lf 9076653868811560468630) (lf 1135024762163740700) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369941) (lf 9298077843139431333934) (lf 8389369941) (lf 8389369941)) (node (lf 1139548161054572732) (lf 936833944040112140) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1269787) (lf 1080962874132160564) (lf 118760544075824) (lf 1269787)) (node (lf 17114325167) (lf 1135019264605519902) (lf 17114325167) (lf 17114325167)) (node (lf 16443547845) (lf 9372080995515052818484) (lf 16443547845) (lf 16443547845)) (node (lf 3227941) (lf 1107970730551590934) (lf 3227941) (lf 3227941))) (node (node (lf 101716168319113) (lf 116553870327875) (lf 101716168319113) (lf 101716168319113)) (node (lf 121510062301381) (lf 131952670539848) (lf 121510062301381) (lf 121510062301381)) (node (lf 9298240007368016167116) (lf 1080981565829988416) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3490133) (lf 972878682836893752) (lf 3490133) (lf 3490133)))) (node (node (node (lf 10134560903) (lf 13087014940) (lf 8707601867903835865096) (lf 10134560903)) (node (lf 16308920467) (lf 1135002771930857500) (lf 16308920467) (lf 16308920467)) (node (lf 135804116164807) (lf 8855401020266358947884) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298262528114529304756) (lf 9372081014206750490710) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1543675923) (lf 918828892922937388) (lf 1062958373777801238) (lf 1543675923)) (node (lf 516147) (lf 918828887084204062) (lf 516147) (lf 516147)) (node (lf 8523604047) (lf 1080959575597514798) (lf 8523604047) (lf 8523604047)) (node (lf 8523620417) (lf 137998239137806) (lf 8523620417) (lf 8523620417))) (node (node (lf 319523) (lf 1080971125167358006) (lf 936857586492899384) (lf 319523)) (node (lf 97926681079912863791333380) (lf 1144046255204073502) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 7822338321638029361206) (lf 16040911015) (lf 16040911015)) (node (lf 3457327) (lf 828753601303609382) (lf 3457327) (lf 3457327))) (node (node (lf 1417261) (lf 1135023662652096579) (lf 1417261) (lf 1417261)) (node (lf 12322848423588720623630) (lf 1144031964371599446) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 132507192090799) (lf 131948912164936) (lf 132507192090799) (lf 132507192090799)) (node (lf 3408225) (lf 1130531062973005892) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1122439) (lf 4832387102) (lf 8707745983091911983112) (lf 1122439)) (node (lf 134702591025317) (lf 1080963973643681820) (lf 134702591025317) (lf 134702591025317)) (node (lf 1549287205854937160) (lf 8855247898978539700270) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 140204310323415) (lf 1130494775062216712) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14295670933) (lf 95662008434734) (lf 936857585150722084) (lf 14295670933)) (node (lf 1400987) (lf 954862082686615582) (lf 1400987) (lf 1400987)) (node (lf 1892581) (lf 1135006070465888308) (lf 1892581) (lf 1892581)) (node (lf 3514795) (lf 738675560972320788) (lf 3514795) (lf 3514795))) (node (node (lf 125905424130181) (lf 13087014976) (lf 8560226106682844512324) (lf 125905424130181)) (node (lf 48933703852101) (lf 95668786544686) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241449) (lf 1135007169977778230) (lf 15638241449) (lf 15638241449)) (node (lf 3178809) (lf 1130537658029604902) (lf 3178809) (lf 3178809))) (node (node (lf 90673421238059478307602444) (lf 138546787385411) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12396716473473078755400) (lf 9297942734051098345516) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856913489) (lf 112156629123148) (lf 62129856913489) (lf 62129856913489)) (node (lf 3285391) (lf 129755660902508) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 90119) (lf 3162487) (lf 138005085470836) (lf 90119)) (node (lf 1062952877763674276) (lf 1135039060579942512) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 102158438002440724053245970) (lf 7896017206044386557996) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7584194641) (lf 954875277631717452) (lf 7584194641) (lf 7584194641))) (node (node (lf 11342520453) (lf 13087014942) (lf 1071965572093034504) (lf 11342520453)) (node (lf 9002839869819446395028) (lf 5235015708) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 761939) (lf 7527091332868290822190) (lf 761939) (lf 761939)) (node (lf 16577896665) (lf 1130511267736879112) (lf 16577896665) (lf 16577896665))) (node (node (lf 10256632915856606773254) (lf 107214061240366) (lf 8707800041680603316260) (lf 10256632915856606773254)) (node (lf 4362575925) (lf 100059853537310) (lf 4362575925) (lf 4362575925)) (node (lf 1990887) (lf 1135006070465953844) (lf 1990887) (lf 1990887)) (node (lf 3260681) (lf 138001998053396) (lf 3260681) (lf 3260681))) (node (node (lf 8412490009117514285188) (lf 139646432993344) (lf 9076861041537218084932) (lf 8412490009117514285188)) (node (lf 57729259970569) (lf 1135002774884286510) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726059) (lf 112155286896704) (lf 15906726059) (lf 15906726059)) (node (lf 3391803) (lf 138001057775664) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483101701) (lf 3408255) (lf 1062968269717995608) (lf 2483101701)) (node (lf 91277957943850287122169894) (lf 95668786282524) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 102762974726248130400632900) (lf 1080958476085624876) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852679251) (lf 1135023662652096590) (lf 7852679251) (lf 7852679251))) (node (node (lf 13758734477) (lf 11275624512) (lf 7674584203072756809742) (lf 13758734477)) (node (lf 93696104730989123407757334) (lf 117653516173340) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056403) (lf 1144009971319963694) (lf 2056403) (lf 2056403)) (node (lf 1040507) (lf 1130538755527983112) (lf 1040507) (lf 1040507))) (node (node (lf 14564139159) (lf 878301994975412276) (lf 9003074048749571244070) (lf 14564139159)) (node (lf 4362592303) (lf 112155286896670) (lf 4362592303) (lf 4362592303)) (node (lf 7315693605) (lf 8855392017465150701620) (lf 7315693605) (lf 7315693605)) (node (lf 3473693) (lf 108862054252566) (lf 3473693) (lf 3473693))) (node (node (lf 6715398561535624495238) (lf 112163272900684) (lf 9003083083436616695896) (lf 6715398561535624495238)) (node (lf 59928820162573) (lf 112161460944960) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307900154029) (lf 117653516173376) (lf 130307900154029) (lf 130307900154029)) (node (lf 3391821) (lf 138004682096688) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221666949) (lf 13086752796) (lf 1108015258624950299) (lf 13221666949)) (node (lf 11216124835161333678124) (lf 1135001672419213340) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1761367) (lf 963864884029276204) (lf 1761367) (lf 1761367)) (node (lf 139104664576213) (lf 1080980466318442580) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1171597) (lf 139649252352126) (lf 8707601875600417259542) (lf 1171597)) (node (lf 171528109367348) (lf 1135039055815114780) (lf 171528109367348) (lf 171528109367348)) (node (lf 14832804045) (lf 1080959575597367342) (lf 14832804045) (lf 14832804045)) (node (lf 115457101795695841518534718) (lf 1062934733606715404) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10478020865789331144716) (lf 1144021519816441908) (lf 1071975465952673840) (lf 10478020865789331144716)) (node (lf 565315) (lf 116554675683358) (lf 565315) (lf 565315)) (node (lf 7986815079) (lf 963870381587300406) (lf 7986815079) (lf 7986815079)) (node (lf 3211559) (lf 108862658273316) (lf 3211559) (lf 3211559))) (node (node (lf 1044928033423917192) (lf 131948912164931) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130305886822541) (lf 1144026466813460556) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007367613317292) (lf 139646433230912) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3473751) (lf 1130534360702631992) (lf 3473751) (lf 3473751)))) (node (node (node (lf 13355835527) (lf 139646432731164) (lf 882780298319101960) (lf 13355835527)) (node (lf 64324987412517) (lf 954862082686615580) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798002144061571270) (lf 1144008871808598060) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783987) (lf 107762542403652) (lf 17114783987) (lf 17114783987))) (node (node (lf 1220629) (lf 954870334929666092) (lf 7674593222366639472676) (lf 1220629)) (node (lf 1548467) (lf 1135001672419213342) (lf 1548467) (lf 1548467)) (node (lf 6510288977) (lf 9372080992216517935150) (lf 6510288977) (lf 6510288977)) (node (lf 1729451534465237056) (lf 936833944174329870) (lf 1729451534465237056) (lf 1729451534465237056))) (node (node (lf 1400995) (lf 13086818368) (lf 8707836081472738623544) (lf 1400995)) (node (lf 1026937276964839618) (lf 918828893258481708) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 13282160193960349040712) (lf 100062001217590) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3244337) (lf 138001998200870) (lf 3244337) (lf 3244337))) (node (node (lf 59926403964965) (lf 117660831187030) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535523156041) (lf 1144046258022760560) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203773452463) (lf 1144030862041055304) (lf 140203773452463) (lf 140203773452463)) (node (lf 3342691) (lf 1098986071620747332) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 972891876976427088) (lf 1204357)) (node (lf 1433647) (lf 1144052856904466556) (lf 1433647) (lf 1433647)) (node (lf 16309215443) (lf 9371756731943835041836) (lf 16309215443) (lf 16309215443)) (node (lf 62129454063665) (lf 963882476886474828) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7453250302387237781643) (lf 138546787147806) (lf 8560226073697495678984) (lf 7453250302387237781643)) (node (lf 31339772796967) (lf 131948912050204) (lf 31339772796967) (lf 31339772796967)) (node (lf 1007699) (lf 819750796135940142) (lf 1007699) (lf 1007699)) (node (lf 16577667257) (lf 1130517864806744072) (lf 16577667257) (lf 16577667257))) (node (node (lf 12282159239) (lf 954858784151855150) (lf 8707836070477622345764) (lf 12282159239)) (node (lf 4094074925) (lf 100062001020958) (lf 4094074925) (lf 4094074925)) (node (lf 1925315) (lf 7896125296833490157620) (lf 1925315) (lf 1925315)) (node (lf 3244301) (lf 1130531059751780372) (lf 3244301) (lf 3244301))) (node (node (lf 10846928735012479320070) (lf 13086867528) (lf 1098992671576195152) (lf 10846928735012479320070)) (node (lf 57730333745161) (lf 954862088324022324) (lf 57730333745161) (lf 57730333745161)) (node (lf 68727060930637) (lf 6443040832) (lf 68727060930637) (lf 68727060930637)) (node (lf 3350935) (lf 13288562736) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3539327) (lf 1130538760896692312) (lf 4630618117)) (node (lf 855780147877691534) (lf 11275075612) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 117112149942421) (lf 94563235069996) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880243) (lf 1135024762163740750) (lf 16577880243) (lf 16577880243))) (node (node (lf 25840603750411) (lf 11274879043) (lf 972886380693356558) (lf 25840603750411)) (node (lf 135801968418967) (lf 139646433083420) (lf 135801968418967) (lf 135801968418967)) (node (lf 9224371956932425629850) (lf 1080959575597318190) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2056427) (lf 738675560435449868) (lf 2056427) (lf 2056427))) (node (node (lf 14563844233) (lf 918833285130903604) (lf 972878680487821360) (lf 14563844233)) (node (lf 4228309023) (lf 138546787188766) (lf 4228309023) (lf 4228309023)) (node (lf 15906709733) (lf 9298122882434240004148) (lf 15906709733) (lf 15906709733)) (node (lf 3408159) (lf 972862741730230294) (lf 3408159) (lf 3408159))) (node (node (lf 8486322024707295297670) (lf 112161125564492) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344827885064449117683724) (lf 11275075648) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104396091597) (lf 139646433083456) (lf 139104396091597) (lf 139104396091597)) (node (lf 3457359) (lf 882806692436803640) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1006706695) (lf 112163272884252) (lf 1130537662861443182) (lf 1006706695)) (node (lf 3691405331) (lf 95662343831580) (lf 3691405331) (lf 3691405331)) (node (lf 12617996333166656897046) (lf 1144008871808450604) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 16980549813) (lf 9372026969911710318676) (lf 16980549813) (lf 16980549813))) (node (node (lf 1712271) (lf 783720897659125804) (lf 7231952421693516349462) (lf 1712271)) (node (lf 12416639145) (lf 11274813470) (lf 12416639145) (lf 12416639145)) (node (lf 6510338135) (lf 8855392014166615818286) (lf 6510338135) (lf 6510338135)) (node (lf 1148555359906676926) (lf 698139315632504846) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10551816850382935736334) (lf 100066497462326) (lf 1108015258624950320) (lf 10551816850382935736334)) (node (lf 1630403) (lf 1080981565829988382) (lf 1630403) (lf 1630403)) (node (lf 7986798631) (lf 1144014369366474806) (lf 7986798631) (lf 7986798631)) (node (lf 3326247) (lf 972867689868099620) (lf 3326247) (lf 3326247))) (node (node (lf 3154485291) (lf 139651063988302) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132620) (lf 139649252048974) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826438324303) (lf 112155421147208) (lf 69826438324303) (lf 69826438324303)) (node (lf 3391835) (lf 108864805494852) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122313) (lf 94568939094046) (lf 8707691939896383438856) (lf 1122313)) (node (lf 64324987297813) (lf 1144013269854748700) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061472918) (lf 6715425586424339398702) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783959) (lf 698136016694919176) (lf 17114783959) (lf 17114783959))) (node (node (lf 46732801187861) (lf 1080958476085649452) (lf 936838887815643172) (lf 46732801187861)) (node (lf 1564851) (lf 963865983540641822) (lf 1564851) (lf 1564851)) (node (lf 942181) (lf 98960878862388) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 1044920335231418382) (lf 3219847) (lf 3219847))) (node (node (lf 10773348923200854310916) (lf 13086867520) (lf 9076861034940148318264) (lf 10773348923200854310916)) (node (lf 8412670172895966150788) (lf 1135001675372658732) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1621357445551800392) (lf 8855392018564662329398) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3424565) (lf 1130522264866586662) (lf 3424565) (lf 3424565))) (node (node (lf 59926672416781) (lf 1135024766928781398) (lf 59926672416781) (lf 59926672416781)) (node (lf 62127843434569) (lf 783720897457799212) (lf 62127843434569) (lf 62127843434569)) (node (lf 1144046262788341934) (lf 131948912312392) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3260777) (lf 114362498113616) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 1597575) (lf 3391869) (lf 1062963871671484496) (lf 1597575)) (node (lf 26941189316623) (lf 100059182252060) (lf 26941189316623) (lf 26941189316623)) (node (lf 48933972369477) (lf 819749696624312364) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507192074449) (lf 1080976068271931468) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 42334217674757) (lf 94569275613228) (lf 9076861008551869251592) (lf 42334217674757)) (node (lf 65424767508519) (lf 138546787188764) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810635) (lf 95662343979054) (lf 1810635) (lf 1810635)) (node (lf 15638143161) (lf 1130531058946473992) (lf 15638143161) (lf 15638143161))) (node (node (lf 1237141) (lf 1080959579020197934) (lf 1062940778772693030) (lf 1237141)) (node (lf 8389107757) (lf 112155286831134) (lf 8389107757) (lf 8389107757)) (node (lf 8929278100447367282850) (lf 9371864822732938641460) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195157) (lf 738675561106538518) (lf 3195157) (lf 3195157))) (node (node (lf 88859811120685952352403462) (lf 117660831105096) (lf 1062977068696698984) (lf 88859811120685952352403462)) (node (lf 13758980235) (lf 1144013272673927220) (lf 13758980235) (lf 13758980235)) (node (lf 110016824881924623630630956) (lf 112155421147200) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3522881) (lf 138002668585008) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9463472261) (lf 4496539676) (lf 1130534363923857512) (lf 9463472261)) (node (lf 1071961176664227982) (lf 94562295316508) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510330671253) (lf 1135001672419442732) (lf 121510330671253) (lf 121510330671253)) (node (lf 64329148440629) (lf 139646433230926) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 43432789794823) (lf 117660831776854) (lf 891813891221684244) (lf 43432789794823)) (node (lf 9076653869361651925142) (lf 1144030862041055260) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389402717) (lf 7896125293534955274286) (lf 8389402717) (lf 8389402717)) (node (lf 139104664527069) (lf 882790748511567884) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1777849) (lf 963877534721294388) (lf 1071964470836232240) (lf 1777849)) (node (lf 8523341855) (lf 963882476215304222) (lf 8523341855) (lf 8523341855)) (node (lf 16443613413) (lf 1144013269855109172) (lf 16443613413) (lf 16443613413)) (node (lf 3522847) (lf 1130533258909286422) (lf 3522847) (lf 3522847))) (node (node (lf 101716168335497) (lf 1080976073842098252) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912724082885) (lf 112161460944968) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127590573) (lf 1135023662652096576) (lf 139104127590573) (lf 139104127590573)) (node (lf 3375445) (lf 936849887965347896) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2617368583) (lf 117653516083228) (lf 8707538817509052563464) (lf 2617368583)) (node (lf 16308936883) (lf 963865983540641820) (lf 16308936883) (lf 16308936883)) (node (lf 122610110881991) (lf 9298113870836938735660) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104664461525) (lf 1144031961552781398) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1712265) (lf 107213926957100) (lf 8707745990788493377558) (lf 1712265)) (node (lf 1515701) (lf 783720896249823262) (lf 1515701) (lf 1515701)) (node (lf 6376054863) (lf 8855401021365870575662) (lf 6376054863) (lf 6376054863)) (node (lf 8523849793) (lf 747682759824424974) (lf 8523849793) (lf 8523849793))) (node (node (lf 86441664369572064459407374) (lf 100062001127478) (lf 8707746009480191049784) (lf 86441664369572064459407374)) (node (lf 46734412161093) (lf 138546787385374) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257831) (lf 1135007169977581622) (lf 15638257831) (lf 15638257831)) (node (lf 3506477) (lf 1107975678689460260) (lf 3506477) (lf 3506477))) (node (node (lf 15772000427) (lf 116561319559252) (lf 15772000427) (lf 15772000427)) (node (lf 61029271347279) (lf 117659019247702) (lf 61029271347279) (lf 61029271347279)) (node (lf 110621361578709332567834670) (lf 1135019264605519944) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3539291) (lf 972885282054144068) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1188989884648439812) (lf 100060054863902) (lf 7674728314962298044424) (lf 1188989884648439812)) (node (lf 93091568025196665124454420) (lf 954863182198259740) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106603593) (lf 7822230230848925761582) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577650871) (lf 1130485978969063432) (lf 16577650871) (lf 16577650871))) (node (node (lf 117110136283283) (lf 878301994572759086) (lf 7674728330355460833316) (lf 117110136283283)) (node (lf 1466539) (lf 1144009971319816222) (lf 1466539) (lf 1466539)) (node (lf 876611) (lf 963869282075672628) (lf 876611) (lf 876611)) (node (lf 3350935) (lf 1130534357884059662) (lf 3350935) (lf 3350935))) (node (node (lf 125905692598437) (lf 117660831105088) (lf 1062958376864809028) (lf 125905692598437)) (node (lf 126457193447558) (lf 95668786429998) (lf 126457193447558) (lf 126457193447558)) (node (lf 15638257833) (lf 9298122883533751631926) (lf 15638257833) (lf 15638257833)) (node (lf 3359031) (lf 1130533259983028262) (lf 3359031) (lf 3359031))) (node (node (lf 90673421184014633310388236) (lf 131948912312387) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 62128917192781) (lf 7895990184446622285868) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211053) (lf 1144046255204073544) (lf 7584211053) (lf 7584211053)) (node (lf 3244397) (lf 138003206422616) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 1107999867945271376) (lf 7158066364012550996100)) (node (lf 61026049810447) (lf 6442696732) (lf 61026049810447) (lf 61026049810447)) (node (lf 48933972254741) (lf 94563235004460) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507124990160) (lf 9372026965513663807564) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 11610988683) (lf 107214062026798) (lf 891820487754678284) (lf 11610988683)) (node (lf 93694038668630720082395158) (lf 112156629106716) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827019) (lf 963865983540789294) (lf 1827019) (lf 1827019)) (node (lf 1108019664322756792) (lf 1130534357481406472) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1515671) (lf 1135014320159031342) (lf 972886382303969318) (lf 1515671)) (node (lf 16980091053) (lf 6442975262) (lf 16980091053) (lf 16980091053)) (node (lf 7047258181) (lf 1080962874132250676) (lf 7047258181) (lf 7047258181)) (node (lf 3326231) (lf 137998776008726) (lf 3326231) (lf 3326231))) (node (node (lf 100616656707719) (lf 138546787188803) (lf 8560262142076933308496) (lf 100616656707719)) (node (lf 44535388921925) (lf 1080963977402253366) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057873101) (lf 1080976068271767616) (lf 132507057873101) (lf 132507057873101)) (node (lf 3293509) (lf 138004279394352) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10000375941) (lf 95662008287260) (lf 1071986464089030764) (lf 10000375941)) (node (lf 62126769446959) (lf 954857684640038940) (lf 62126769446959) (lf 62126769446959)) (node (lf 9003002018649834406036) (lf 918828888426643500) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13724936101521842143284) (lf 963886874932985940) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 11745222795) (lf 131952670957680) (lf 8707836061681529323540) (lf 11745222795)) (node (lf 1515577) (lf 1144031961552699420) (lf 1515577) (lf 1515577)) (node (lf 6241820701) (lf 9371864819434403758126) (lf 6241820701) (lf 6241820701)) (node (lf 1139548160517701820) (lf 1130517865075179532) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 237595) (lf 1080971125033140276) (lf 127556637229104) (lf 237595)) (node (lf 139650796011694) (lf 117653516173342) (lf 139650796011694) (lf 139650796011694)) (node (lf 16443547813) (lf 100060390490166) (lf 16443547813) (lf 16443547813)) (node (lf 3260709) (lf 1130538756467507222) (lf 3260709) (lf 3260709))) (node (node (lf 128105521160357) (lf 116561319460942) (lf 128105521160357) (lf 128105521160357)) (node (lf 130306155323589) (lf 138549740404808) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298240007368016167084) (lf 1135024762163740736) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3539285) (lf 1130522266074546232) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11208302727) (lf 131948912074780) (lf 8781388844198808289288) (lf 11208302727)) (node (lf 8929043885775664726162) (lf 1144009971319816220) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 118211661586583) (lf 9298122878036193493036) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 1135039055815114848) (lf 2023543) (lf 2023543))) (node (node (lf 5570224147) (lf 918841537910636588) (lf 8707836062781040951318) (lf 5570224147)) (node (lf 1007679) (lf 954857684640038942) (lf 1007679) (lf 1007679)) (node (lf 6375989279) (lf 1135002771931267118) (lf 6375989279) (lf 6375989279)) (node (lf 8389533793) (lf 882790748645785614) (lf 8389533793) (lf 8389533793))) (node (node (lf 352291) (lf 1135007169977540662) (lf 972886383511928888) (lf 352291)) (node (lf 97926681115941660810297348) (lf 1144052852273938462) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781959) (lf 918834385984782390) (lf 16577781959) (lf 16577781959)) (node (lf 3506479) (lf 1130504672680280102) (lf 3506479) (lf 3506479))) (node (node (lf 26941055131685) (lf 1135023667417153620) (lf 26941055131685) (lf 26941055131685)) (node (lf 100949364644900102929465358) (lf 131952670539872) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203907735783) (lf 138546787237960) (lf 140203907735783) (lf 140203907735783)) (node (lf 3473761) (lf 1062957274601717828) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11342520455) (lf 112163272884254) (lf 936857583271673864) (lf 11342520455)) (node (lf 134702322458773) (lf 1135007169977434140) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564384981) (lf 9297969756748374245422) (lf 14564384981) (lf 14564384981)) (node (lf 140204310323383) (lf 85221278351368) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 954862087049461892) (lf 107214061174830) (lf 972886382169751588) (lf 954862087049461892)) (node (lf 2056363) (lf 963869282075574302) (lf 2056363) (lf 2056363)) (node (lf 1925349) (lf 1144013269854847028) (lf 1925349) (lf 1925349)) (node (lf 3547567) (lf 747682760227078164) (lf 3547567) (lf 3547567))) (node (node (lf 99517413499013) (lf 131948912074816) (lf 8781587035567761784900) (lf 99517413499013)) (node (lf 57729796874309) (lf 954858789789138990) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175145129) (lf 1144014369366736950) (lf 16175145129) (lf 16175145129)) (node (lf 3211577) (lf 1107976778201088038) (lf 3211577) (lf 3211577))) (node (node (lf 130303739125925) (lf 138551552344160) (lf 130303739125925) (lf 130303739125925)) (node (lf 16174948557) (lf 9371729710346070769708) (lf 16174948557) (lf 16174948557)) (node (lf 62129856913457) (lf 1080976068271784012) (lf 62129856913457) (lf 62129856913457)) (node (lf 3482023) (lf 138004548599916) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 135253219041398) (lf 77978150488493595035746308)) (node (lf 1062944631225090188) (lf 1144046255204073539) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430150867) (lf 810742497369554988) (lf 14430150867) (lf 14430150867)) (node (lf 7584194609) (lf 8855392030659290234956) (lf 7584194609) (lf 7584194609))) (node (node (lf 1384585) (lf 131948912074782) (lf 1098987169857306632) (lf 1384585)) (node (lf 9002857884217955877012) (lf 116553870213148) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 761931) (lf 819750794927980590) (lf 761931) (lf 761931)) (node (lf 16577896633) (lf 108862054137864) (lf 16577896633) (lf 16577896633))) (node (node (lf 10256777044238822162438) (lf 918829986595848227) (lf 8781587017975575740452) (lf 10256777044238822162438)) (node (lf 4362575917) (lf 918834384642424862) (lf 4362575917) (lf 4362575917)) (node (lf 1892547) (lf 1144013269854912564) (lf 1892547) (lf 1892547)) (node (lf 3293449) (lf 1130517865612050452) (lf 3293449) (lf 3293449))) (node (node (lf 8412526037914533249156) (lf 139651063988288) (lf 9003083072441500418116) (lf 8412526037914533249156)) (node (lf 57730333810761) (lf 1144009974139043886) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040943819) (lf 5235081280) (lf 16040943819) (lf 16040943819)) (node (lf 3473723) (lf 107762541953072) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630585349) (lf 3441023) (lf 1130533263338471512) (lf 4630585349)) (node (lf 91277957943850287122169870) (lf 11274813468) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102762089264516544363790356) (lf 1135001672419377196) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577896691) (lf 1144030862041055310) (lf 16577896691) (lf 16577896691))) (node (node (lf 112711552835717) (lf 13087604800) (lf 7969741115451901263886) (lf 112711552835717)) (node (lf 93696104730988573316399126) (lf 6443089948) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1728667) (lf 95662746697774) (lf 1728667) (lf 1728667)) (node (lf 2072827) (lf 698136016963354636) (lf 2072827) (lf 2072827))) (node (node (lf 1220745) (lf 98960543318068) (lf 9076861025044543668262) (lf 1220745)) (node (lf 4362592287) (lf 5235081246) (lf 4362592287) (lf 4362592287)) (node (lf 7852564549) (lf 9371900851529957670964) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 138001998069782) (lf 3490077) (lf 3490077))) (node (node (lf 8486322024707362447522) (lf 954875276826345539) (lf 9076861061328427384936) (lf 8486322024707362447522)) (node (lf 59928551661581) (lf 11274928192) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091621) (lf 6443089984) (lf 139104396091621) (lf 139104396091621)) (node (lf 3457357) (lf 134150821412912) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221798021) (lf 4832387100) (lf 1108015261108060268) (lf 13221798021)) (node (lf 1369155863667154990) (lf 810743593928343580) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 65426915254295) (lf 94564443078700) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664576181) (lf 1135023662652194900) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14026924173) (lf 139651064332414) (lf 891803995751104534) (lf 14026924173)) (node (lf 12416639157) (lf 1144046255204073500) (lf 12416639157) (lf 12416639157)) (node (lf 16980353237) (lf 1135002771931119662) (lf 16980353237) (lf 16980353237)) (node (lf 1148555360443678942) (lf 1071941932861472780) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10478164998020038606868) (lf 100059853537315) (lf 1062977062656868400) (lf 10478164998020038606868)) (node (lf 614467) (lf 1080980466318344222) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 100062001102902) (lf 7047274535) (lf 7047274535)) (node (lf 3227943) (lf 138001998184484) (lf 3227943) (lf 3227943))) (node (node (lf 1044936279962468488) (lf 131954482479182) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8707854109071898132676) (lf 11275075662) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 1135039055815114816) (lf 1957999) (lf 1957999)) (node (lf 3539287) (lf 1130538758749208632) (lf 3539287) (lf 3539287)))) (node (node (node (lf 11208417415) (lf 139646432993308) (lf 108860778348552) (lf 11208417415)) (node (lf 31339638464533) (lf 963869282075574300) (lf 31339638464533) (lf 31339638464533)) (node (lf 8191327264458147414166) (lf 9298239971626505338924) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880279) (lf 127553751703656) (lf 16577880279) (lf 16577880279))) (node (node (lf 29139004465171) (lf 963877534184423468) (lf 8707610890496253411364) (lf 29139004465171)) (node (lf 1548459) (lf 810743593928343582) (lf 1548459) (lf 1548459)) (node (lf 12986944728738600517712) (lf 819754093462863924) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1729450434148171840) (lf 1130517865209397262) (lf 1729450434148171840) (lf 1729450434148171840))) (node (node (lf 1466531) (lf 112155286855744) (lf 8781623057767711047736) (lf 1466531)) (node (lf 954875284410613892) (lf 954857690277511212) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1621357445551800420) (lf 1080963973643878454) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3309873) (lf 936839992360697894) (lf 3309873) (lf 3309873))) (node (node (lf 26941055082509) (lf 1080981565829988419) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412365) (lf 1144052855092527228) (lf 53331750412365) (lf 53331750412365)) (node (lf 1144046262788374758) (lf 117654187327560) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3178857) (lf 1130537660042870852) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1130522267685158992) (lf 1335429)) (node (lf 26941189349415) (lf 94560953024540) (lf 26941189349415) (lf 26941189349415)) (node (lf 14430134419) (lf 819749694476828716) (lf 14430134419) (lf 14430134419)) (node (lf 7583965233) (lf 8855401037858544992332) (lf 7583965233) (lf 7583965233))) (node (node (lf 1155085) (lf 138551552344094) (lf 8560262102494514708488) (lf 1155085)) (node (lf 31339772796951) (lf 138546787123228) (lf 31339772796951) (lf 31339772796951)) (node (lf 104576584825608356753915930) (lf 8855256906177794457646) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16443580633) (lf 972862740790706184) (lf 16443580633) (lf 16443580633))) (node (node (lf 14429642887) (lf 95663954616366) (lf 8781623046772594769956) (lf 14429642887)) (node (lf 4094074909) (lf 1080963973643681822) (lf 4094074909) (lf 4094074909)) (node (lf 1925283) (lf 918833286473154612) (lf 1925283) (lf 1925283)) (node (lf 3293453) (lf 1062934734143586324) (lf 3293453) (lf 3293453))) (node (node (lf 10847144912193109418018) (lf 116553870278723) (lf 1044953874094162008) (lf 10847144912193109418018)) (node (lf 12101460473106039078920) (lf 963869287578779700) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 68727060930605) (lf 131948912115776) (lf 68727060930605) (lf 68727060930605)) (node (lf 3375425) (lf 16845946928) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483200005) (lf 3178881) (lf 1062977065811017832) (lf 2483200005)) (node (lf 1071961176664260774) (lf 131952670539804) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510599237829) (lf 954857684640268332) (lf 121510599237829) (lf 121510599237829)) (node (lf 9224480056519836713138) (lf 1144031961552699470) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 43432789794827) (lf 11275624526) (lf 8781623034677966864398) (lf 43432789794827)) (node (lf 135801968320663) (lf 116554675683356) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810525) (lf 1135002771931070510) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 747682759690207244) (lf 2072701) (lf 2072701))) (node (node (lf 14564139157) (lf 98961281540148) (lf 108864805044272) (lf 14564139157)) (node (lf 8523341879) (lf 139646433034270) (lf 8523341879) (lf 8523341879)) (node (lf 16443580645) (lf 9371909858729212428340) (lf 16443580645) (lf 16443580645)) (node (lf 3440927) (lf 1044920335768289302) (lf 3440927) (lf 3440927))) (node (node (lf 101716168335525) (lf 112156629106755) (lf 101716168335525) (lf 101716168335525)) (node (lf 100344827939109294114947084) (lf 131952670539840) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091565) (lf 963886874261880896) (lf 139104396091565) (lf 139104396091565)) (node (lf 3539279) (lf 1130511270958104632) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1543577607) (lf 5235040284) (lf 1108016360619688046) (lf 1543577607)) (node (lf 7717969971) (lf 918829986595848220) (lf 7717969971) (lf 7717969971)) (node (lf 103367511432038939215151126) (lf 7896161321232462676012) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443547861) (lf 9372081013107238862932) (lf 16443547861) (lf 16443547861))) (node (node (lf 1155209) (lf 878297596391964716) (lf 891813891355901974) (lf 1155209)) (node (lf 1515703) (lf 11274879006) (lf 1515703) (lf 1515703)) (node (lf 6510338127) (lf 9298113871936450363438) (lf 6510338127) (lf 6510338127)) (node (lf 9408965512754617893054) (lf 698140415144149006) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10551960965571011592206) (lf 107214598160438) (lf 891820490707468344) (lf 10551960965571011592206)) (node (lf 1663171) (lf 1135024762163740702) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 918834384642572342) (lf 16040927463) (lf 16040927463)) (node (lf 3375405) (lf 1044925283906158628) (lf 3375405) (lf 3375405))) (node (node (lf 7181033515) (lf 963886874261880899) (lf 7181033515) (lf 7181033515)) (node (lf 8707854107422429315212) (lf 116559507619924) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 61030076637231) (lf 954875276826345544) (lf 61030076637231) (lf 61030076637231)) (node (lf 3440987) (lf 138001998446660) (lf 3440987) (lf 3440987)))) (node (node (node (lf 145136138895364) (lf 107213926793246) (lf 8781478916191355863048) (lf 145136138895364)) (node (lf 93089501971846011145191444) (lf 100059853537308) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076798001593970114710) (lf 810743594733699118) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783927) (lf 1130481580922486792) (lf 17114783927) (lf 17114783927))) (node (node (lf 10182981059645083369476) (lf 1080971124496269356) (lf 1062939679261065252) (lf 10182981059645083369476)) (node (lf 1564843) (lf 95663954444318) (lf 1564843) (lf 1564843)) (node (lf 827427) (lf 918833285130879028) (lf 827427) (lf 827427)) (node (lf 3260675) (lf 1130531059349127182) (lf 3260675) (lf 3260675))) (node (node (lf 10773348927598900822020) (lf 116553870237760) (lf 936857587298205764) (lf 10773348927598900822020)) (node (lf 127008023044231) (lf 1144008874627416108) (lf 127008023044231) (lf 127008023044231)) (node (lf 1621357445551784008) (lf 9298113876334496874550) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3473717) (lf 1044926383417786406) (lf 3473717) (lf 3473717))) (node (node (lf 59926403915789) (lf 1144031961552699459) (lf 59926403915789) (lf 59926403915789)) (node (lf 62128917192783) (lf 783720897994670124) (lf 62128917192783) (lf 62128917192783)) (node (lf 1144045712696983726) (lf 138546787385416) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3309929) (lf 138002669551696) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1204363) (lf 3416479) (lf 1071971070926241872) (lf 1204363)) (node (lf 61026184060967) (lf 4295213084) (lf 61026184060967) (lf 61026184060967)) (node (lf 48933972369429) (lf 8855256905078282829868) (lf 48933972369429) (lf 48933972369429)) (node (lf 132507057856721) (lf 1135019264605683788) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 42334217805837) (lf 94569274826796) (lf 9003083039456151584776) (lf 42334217805837)) (node (lf 65424767508503) (lf 139646433034268) (lf 65424767508503) (lf 65424767508503)) (node (lf 2056413) (lf 918829986595995694) (lf 2056413) (lf 2056413)) (node (lf 135256306680024) (lf 1062934733338279944) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 10134659209) (lf 1080959575597277230) (lf 1071947978161651750) (lf 10134659209)) (node (lf 8389107741) (lf 5235015710) (lf 8389107741) (lf 8389107741)) (node (lf 1876069) (lf 954862082686828596) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 747682760361295894) (lf 3277077) (lf 3277077))) (node (node (lf 100617059377319) (lf 6443040803) (lf 1071984267951456360) (lf 100617059377319)) (node (lf 15772246155) (lf 100066832941110) (lf 15772246155) (lf 15772246155)) (node (lf 110016382146554406048989228) (lf 954875276826345536) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3547567) (lf 118757658394672) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 11275624476) (lf 1099005862830047336) (lf 10000343173)) (node (lf 8781505959233624260750) (lf 94562832187420) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704470204565) (lf 1144008871808401452) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329169461) (lf 1135039055815114830) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 43433863667727) (lf 11275624544) (lf 8560117993903508357140) (lf 43433863667727)) (node (lf 9076626847213796245654) (lf 117654187327516) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321693) (lf 918829987938271278) (lf 6510321693) (lf 6510321693)) (node (lf 1139548161054703836) (lf 1130511268005314572) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14564139145) (lf 98962489499700) (lf 1098986069003108400) (lf 14564139145)) (node (lf 12819292335) (lf 112156629106718) (lf 12819292335) (lf 12819292335)) (node (lf 15906676933) (lf 9298239976024551850036) (lf 15906676933) (lf 15906676933)) (node (lf 3178789) (lf 1071941933532561430) (lf 3178789) (lf 3178789))) (node (node (lf 128105521160359) (lf 1144026463994478659) (lf 128105521160359) (lf 128105521160359)) (node (lf 130305886871749) (lf 11274928200) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307497500845) (lf 1144030862041055296) (lf 130307497500845) (lf 130307497500845)) (node (lf 3391829) (lf 1130517868027969592) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2617434119) (lf 117660831105052) (lf 891802895299936264) (lf 2617434119)) (node (lf 12282388627) (lf 95663954444316) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415303) (lf 9371900847131911159852) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664461493) (lf 9298239994716249522262) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 114358739894408) (lf 94568939323436) (lf 936857584211197974) (lf 114358739894408)) (node (lf 1515689) (lf 810742494416699422) (lf 1515689) (lf 1515689)) (node (lf 8523604055) (lf 9298122879135705120814) (lf 8523604055) (lf 8523604055)) (node (lf 8523751521) (lf 1130494775464869902) (lf 8523751521) (lf 8523751521))) (node (node (lf 1335331) (lf 107214598307894) (lf 8781532985775163473976) (lf 1335331)) (node (lf 42336097181701) (lf 139646433230878) (lf 42336097181701) (lf 42336097181701)) (node (lf 16577847527) (lf 1144014369366540342) (lf 16577847527) (lf 16577847527)) (node (lf 3359023) (lf 91269867372582) (lf 3359023) (lf 3359023))) (node (node (lf 11745452171) (lf 1080980466318344259) (lf 11745452171) (lf 11745452171)) (node (lf 61028331806735) (lf 1080981569588297814) (lf 61028331806735) (lf 61028331806735)) (node (lf 110620845065368920025317422) (lf 1144026463994478664) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3318163) (lf 1130522266879852612) (lf 3318163) (lf 3318163)))) (node (node (node (lf 145140366778374) (lf 4496818206) (lf 7969876220142187741192) (lf 145140366778374)) (node (lf 134702322573477) (lf 963870381587218460) (lf 134702322573477) (lf 134702322573477)) (node (lf 53332287348809) (lf 7896017207143898185774) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310421719) (lf 738675560167014408) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12147925125) (lf 95661806960675) (lf 8707745998485074772004) (lf 12147925125)) (node (lf 1466523) (lf 98960341893150) (lf 1466523) (lf 1466523)) (node (lf 942115) (lf 98962489475124) (lf 942115) (lf 942115)) (node (lf 3449251) (lf 1098963530759962638) (lf 3449251) (lf 3449251))) (node (node (lf 99517145063557) (lf 6442975267) (lf 1098987173883838532) (lf 99517145063557)) (node (lf 1035945575395639430) (lf 95668786495534) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175145189) (lf 9371909859828724056118) (lf 16175145189) (lf 16175145189)) (node (lf 3408183) (lf 1071947981182058534) (lf 3408183) (lf 3408183))) (node (node (lf 90673421238059478307651596) (lf 131954482479200) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62128917192777) (lf 783720899605282860) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946225) (lf 1144052852273938504) (lf 62129856946225) (lf 62129856946225)) (node (lf 3309933) (lf 127556637646952) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1089541) (lf 3539325) (lf 1130538760359821392) (lf 1089541)) (node (lf 34637770711055) (lf 131948911771676) (lf 34637770711055) (lf 34637770711055)) (node (lf 64327403610133) (lf 954857684640202796) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507124957392) (lf 9372081008709192351820) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 13758472331) (lf 98967322124340) (lf 7969876222341210996748) (lf 13758472331)) (node (lf 93696104730989123407855654) (lf 1080976068271767580) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056415) (lf 95663954591790) (lf 2056415) (lf 2056415)) (node (lf 135255501242552) (lf 1098963530357309448) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 1777815) (lf 1144009971319816227) (lf 1062958374851543078) (lf 1777815)) (node (lf 138551150149804) (lf 131948912050206) (lf 138551150149804) (lf 138551150149804)) (node (lf 7047258149) (lf 1135006070466002996) (lf 7047258149) (lf 7047258149)) (node (lf 3375389) (lf 1130504671606538262) (lf 3375389) (lf 3375389))) (node (node (lf 127005875314855) (lf 138551552344136) (lf 9076861048134287851600) (lf 127005875314855)) (node (lf 59928551710733) (lf 1135007172930797622) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057873069) (lf 1135019264605519936) (lf 132507057873069) (lf 132507057873069)) (node (lf 3342661) (lf 129752774836272) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074117765) (lf 100060054863900) (lf 1130534364192292972) (lf 11074117765)) (node (lf 62126769446957) (lf 963864884028997660) (lf 62126769446957) (lf 62126769446957)) (node (lf 9002984002601856041108) (lf 9298077842039919706156) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16980549875) (lf 8855401042256591503444) (lf 16980549875) (lf 16980549875))) (node (node (lf 11745222791) (lf 131952670539843) (lf 9076861015148939018260) (lf 11745222791)) (node (lf 35737953558581) (lf 131948912312348) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369933) (lf 954858784151945262) (lf 8389369933) (lf 8389369933)) (node (lf 9335178535360133824700) (lf 972862741059141644) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 253979) (lf 1135006070465912884) (lf 129755660517424) (lf 253979)) (node (lf 4362592313) (lf 6443089950) (lf 4362592313) (lf 4362592313)) (node (lf 15369543845) (lf 918834384642506806) (lf 15369543845) (lf 15369543845)) (node (lf 3309861) (lf 747687708499165220) (lf 3309861) (lf 3309861))) (node (node (lf 128104447385737) (lf 117660831105102) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912724033677) (lf 139649252048968) (lf 114912724033677) (lf 114912724033677)) (node (lf 8855504637150434525356) (lf 1144031961552699456) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3359063) (lf 1044936279022436408) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13355786375) (lf 131954482479132) (lf 891803994811580424) (lf 13355786375)) (node (lf 1482805) (lf 98960341893148) (lf 1482805) (lf 1482805)) (node (lf 135804653068487) (lf 9371909854331165917228) (lf 135804653068487) (lf 135804653068487)) (node (lf 69826975260759) (lf 1144046255204073568) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 12013707411) (lf 94568939372588) (lf 8781623039076013375510) (lf 12013707411)) (node (lf 417835) (lf 963864884028997662) (lf 417835) (lf 417835)) (node (lf 8523603999) (lf 1144009971320225838) (lf 8523603999) (lf 8523603999)) (node (lf 8389533761) (lf 1130511268139532302) (lf 8389533761) (lf 8389533761))) (node (node (lf 417827) (lf 1135014320695902262) (lf 1044943977549987896) (lf 417827)) (node (lf 97926681115943859833552900) (lf 783720904437121068) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781927) (lf 8855355989767643299894) (lf 16577781927) (lf 16577781927)) (node (lf 3522863) (lf 882796796832153638) (lf 3522863) (lf 3522863))) (node (node (lf 26941055131661) (lf 1144030862041055299) (lf 26941055131661) (lf 26941055131661)) (node (lf 12322920488879407095822) (lf 138549740404832) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 132507192058031) (lf 139646433083464) (lf 132507192058031) (lf 132507192058031)) (node (lf 3514795) (lf 1130533261996294212) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11342520455) (lf 13086867486) (lf 972886380290703368) (lf 11342520455)) (node (lf 6936804533563976614036) (lf 1144014369366392860) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564384981) (lf 9371756733043346669614) (lf 14564384981) (lf 14564384981)) (node (lf 140204310192311) (lf 137997836484616) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1237015) (lf 95662343831587) (lf 1062958374717325348) (lf 1237015)) (node (lf 2056347) (lf 98962489376798) (lf 2056347) (lf 2056347)) (node (lf 1876163) (lf 918833285130944564) (lf 1876163) (lf 1876163)) (node (lf 3178761) (lf 85222083657748) (lf 3178761) (lf 3178761))) (node (node (lf 125906229502117) (lf 131954482479168) (lf 8560262135479863541828) (lf 125906229502117)) (node (lf 44535120437257) (lf 963865989043896366) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080992019110461608) (lf 9298239977124063477814) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3277113) (lf 1130538757541249062) (lf 3277113) (lf 3277113))) (node (node (lf 130304812884133) (lf 139646433230915) (lf 130304812884133) (lf 130304812884133)) (node (lf 16107839692) (lf 810742495222071340) (lf 16107839692) (lf 16107839692)) (node (lf 7584210993) (lf 1135019264605536332) (lf 7584210993) (lf 7584210993)) (node (lf 3178869) (lf 130855172530286) (lf 3178869) (lf 3178869)))))))
set_option maxRecDepth 524288 in
private def p35345 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x203c38852ed83da148c1d392ec8b331ac42cc530ba4c6090a984c20d04854bce0ad92f2a60f14c43c153058e86203c92cc6ff00dd1e0e21992588e3b208c3c182e08007440c964804b21f601ac034805f21ca430c82c93050d2a1a2c34891012216442414d854d088e188c331880910161fec3c687050e3a000a982c06900be01ac82c804b00ca4c1485243718aa60dc2982d0e521e2430c14990ed2607056c10a800124de063295fc15b257d4c0629685830c2216fa285c50b0bd14bfe18d827ea5fb058c8f144438cea0ada21fc43f0926110a97dc67508d544160f69104a5f30d2c1b552f789fa17a297ac4a3093a1192979c191048e498e93187428e33203c38c52f18526064a971c34b25c501e60ad8078a5df085c5c352ed8b02165a975c0db020d4ba62a99226a5cf141c284801ca5cb0d3429692e380820f141b4521f869a154490f52e18e86203c37f8000a5bf179c96ec6650a294b6e30892d08357058c0d552d9901e201296bc79b00e14b5600b80a8a4f7056c02880798a9a49ea03bc5830b7d000603b800100f14b4e15581aaa5a3160c2f452cf8c22153c2f4424186820902966c1db0b7d49661a59258a59718442f452c9a206478487d52c78e421cb2935c1d906011e6e935879aa58b009c92e522f8aaa48ba161c2c3068243b2961c7db09cd4b061a08246a4e3056c149927100ed4afe10a8190a57b083406052bb86820b0a951d2a30e994ae6149826b249a4a6a95bc009002a14ec218836aa56b12741e352b38a3215aa958c50b0bdd4abe10b8190a4bb0d14293841b06b911b61a6925c88d711ac24d846ca55b01ac8fc52ab880e11a2954c41d06b94a9e29d843124bd46f61a591bc8007041c0018074a54b0a6c94d52a38f1a1fc42b352a1804a008484c529f8fde01d494ec7d70e0d0ae62ae805f06ed0ade15b82ed057100be0ac802ea537056c94a47138e8e201c389529982b6064494bd26f00e94a562a3805703254a4e1a683708e37056c06d82930326041c3a487fb0e350a260328374850b0a241728284a3c701ac8f1529188ae0dc2947d28f0dc21b6c5f3528f97be4a3636a8be0a517125c24883390d95171633792228b83171427e85c08ea71ff43a95289839a089a943c53f03114a1621684aca5070cdc15852818f1a1fc20b6c159005607bc0b6482d82c606b62af81ac8f1720b417087970f15209e15088270ef320343bc527f881218ba400c811100149f60b281d3003949ee14a8192a4f31cf4401c7fb100549de1288300a4eb0ba417d8202a4e7058c2ad8514a4e3064c937c5ed0dfd49b603987398e7249ae4088700a4d31fac3b2c8070ec9499e2b4819124cb17b43f35263901e1d82930c38b1d111ee640687b8a4bf0d2c92ec03b06d5496e28a86ab0c5612b292cc04506d5495e0038737101e1ba21adc34506b549560ac816ca4a708b42f45251868a14741be835a805f099c28f802f02dd493e28e83810ad549361608743101e1dea32cc6590d75492e1c884b3075519fe35484e10cfe1b2a924c13f066202dc0a943b38d52199436543ad875a121c1d952478d4e131c32586be889f113c922c6f70e5d490e9218dc51b821b446e15243a486397c36a8e5ca4871b6436f8e608d7b132435e52418d4e1aec35e86270a6a145291fc161007214f413d81bb030d48f60228366a47702bc91cc7010ddb001c37686ea86f301a41bc52378d521994365849b0c5d0de61a684630aba0de291ac33b0d9d48ce2988364a46314cc0d9857ea45f058c15481b7035548b62fe922b8a8615b2914c51f02d9489e1a68740a44b0b3c34f522386721b22910c4810d3d175636185d4a43f115c1bb521d84b20c0290dc4c507994866329869ca42f0d342a98376a42b48243be46cf8d521b3a3bfc7fb0efd481e1a69206a4270d2c0b080470039484620384ac878714dc1e18364a41f0744101471590221c523fcc80f0ff13bd677a8ef30959483629f804706d11e763eb879ca41715641bc520990221ce2903c45906e547862a992028e8311641bb46f58dea1d02046c14301191f263fd87c88e5747843955205869a0dca901c34d06e948062b0822ea3f30d348fc427784ee14f4314865aa3e747cc39551ff87b647f637c87308d9b1aa436651fb8dba2c828fcc56106e947de2af81aaa3eb058c0d651f390461f628f8c0f301f200728f7c1d1046547b6262843aa3d70d341bc51e9869a15841bc47f582c615840d6470d900e1c323d4c8230f511c5e3fd87168ee7201c3fa46fd8dfa1dca8f3c6a70d794796408879aa3c715840d547bf90461efa3d6c7210fb51be637c87ac8ea3205c3a851e19046204a37bc6f70f85477e3ce87d70e7d47763b6880d0e451b2635486c8a3b71e6c40887e8a3b3160c2de51d783a208ba40ec6fb103947560b281670601474e0e88208a3a31e44390c8170e41473e0b88319040547363c8876b902e1daa8e5c34f06a212b28e4c403089d471e0348374a38b163c0fb51c384a247060e88319060146fe09e84c3028d46f629d836aa3771cdc2f6c80f0e8517ae2f585030bd91e5637e87948ebf1bf43af475b8ffa1d6a3abc8230ead46e6203843c902b205c40a51b78f1e46d6411872a8e671f7c3994821904620828d9c31904091bee37d8726a36304f425b8309028d46be09f84d3064e05428d6c393078d) (ReplayFast.packedGroup 6 0x14743fd520789d20d6a8fbc4c50876128c1e4456f8fce15b62b784e90ad9476e21b91bca38b017c902510b80be485a7a3cf451e8e12b2884c6f10e95441e1d1835aa20314b4308857ea1f71a3c22050f5a3b63d2a876d2651e9543967a5851d00621fa48f2835ca1870e6c1fc50a580aa4c4a84cc54703213d2e28e8568904715648f5481786824bca408c3a324a1203e35086270d3d203629b8368901315ec344868f0c5e1452389c0bb0e260642403c55b0351001e38b80068ffb02b437647fb8a8e499a1b5c51906d51f96028930c8fc70c548e2437586960dd23efc04d26251f5e2fb92ec8fab014495f47d182b248a232cc6a70cb11eee1f3924a828f04f40a3414d827e05320a9c13f02a51ace35186b282d705640b5416f82b205ba0a4c13d0291052e09e814a828b04f40a24359868a0d621afc34506bd055609f815482a304fc0a8414f827e053a0cac15b032906360ad818c8323056c0c8418f82b6063a362c6a50d891e5e1c0931a8e6b1e5c39a47298f2e1ca23c6c7df0f751bce3c686f28e131e3438446f18fae1bc2387c7d70e1d1e9e3fe87a68f431ff43d0476d901a1db23c3c8170f0d1bbe40b86ee8f4b205c3d2478990461e223bac8230ee91f3e3fd88088f63201c3d8470b90221c2a374c80f0dd113e63f284f88f9b1f8c27c448f8faa123a3e5c7cf091d1ece3e8848e8f131f2c24747878f9a123a202c7b308090b863c482e08f0b1e1c17046ef8f0a0b82003c6ef000d1ba637480068de31bc400346f38de6001a7a4c55925250a261a682889017058494348058d5649fa0b6c52502d91af635386bc8feb137492447f1869648f23b0c069240d0f0e1a583c28e9b0d2c919474380d2489a365c5552461038e0a080e28c5f1aac31746c78d521b1a35fc6a90d9506a60b181a8834f058c0d34399869e0e620c4c1610311061e0b08186830705840c1418582c206120d2c16303490d9e1a5836686db0d2c1b645898d5a162235dc6a70d751ae635386b88d6f1a9c35b425d82ce09720c0c161030119fe35386be86d30d2c1b4436586960d92157c067055d1186033922e88bb0ce433f43b980d61fd21dbc34b24190dd61df836886e70bd417782b28007000c87d420b880e1192001d31f21ca0d341bb820b00b60dcc1ba845908ba118427d85592202441c00192852149000e1bb80030a8e056c1a68f491e96015411081910e9a1d0c3c6880f0fe21d8492790f5007611b41b484c5095a43b41dc83b70bfa426412142b9870247da105c377057201748fc90fa840f081c173820a8573430c1bb800321ca056c2a390fb00be201488090ed22164a543a6878d0fe2202c15c9108a2170ddc87d805f05364a6c88547d3891e0b8497487d2a20b0e04882529b8aba480a884d203000615742ac910b220e17f433184ed0acd20161bb90fb0006151c978910b053643b494d874d0f1a1fc41bb91090006159c2fe9319220d1bae1a6844506e50ae61a682b906ed13de3f487e71022203c3758805000e13dc33142b9888a111c15c910aa63f15841bb931d80be480a98dc03122094c6602f93178ab2480a978c34d08ae0ae2971c53725c5470e19b91c28e4f1c9c17092e98fbe1e22884c3770006146c28e9109254e43d20dac05d036a471a95dc78d0e99499e0ad82170bfa499a957c60b0ad14aa62709234a523160c28a51f78062493c8ed9104855f058c15791f6a50b03241bb42ab82c60aac2af81a6a38f058c8e3520b8bf2159a8f1c55d25211ede40b87b6a20b0d1428e92a8a20747441a15059886a4a121bbc37721d90d761a2835c8327056c0c9478182b6151c97841ad80ce058c15781ac86ef41643c08376a1671e3438480008f03000c1c6800100060e34384878d0fe21e0427491050add1e0600191050ad91c1e38387d70f024aea1bbd0590006440488190fb069a42cc346869323c6442c884860b0a8a146c31185670fce203c3a188052632482c1bb844508b2198c861828b05364bf4872520b8ac21564872910721e3056c95750b3a202120487d91012206416497490b3023e008c878834d0006158c861804f24160e1487a931706ee15742b0855922160adc88382970bfa187c5ce520b869a000c03a87090e0e1e343eb87f10e9648b498c920b220d4c66001806b00ca439498990a4a62f000c03592b721ca4ae488451e380a2478c0b190e4a62b112c3e1c48f0f8620343e751e380a2013c87290c30552478a989c547257d4ba60959100a5a714742a185fd0ad14b263f792818fae1c1c00051c78abe4b4a882c60b0005440e0018563038a4ab487d4741869a15843a0477b804601ca38dc06b23d10dc6940870886d7180c2b44003a1f6440c2a9834d06e20dac02b800322061a2c885854d02b60a6c34891090c461a5488084470cc620243fd87490325117e3a684f90f1a1f9222dc06925d10dc68e390c286d7440c87d8553069a441487242c380ae1c6a001d0fb2206154c1a6800300be0dd2001d31321ca43c487d9059259201a486182930006442c02880790e86203c3bd82c280074b24009800920b2440c87d8553069a000c7a58f490d1244041c190f50a620dac1b484c506e2116c22f8667095a0e4c28a4371a1f60d341b89102a627440c87d93118aa64c3e1a6910580d60dd284cd10521311fce40887f2a61b0a5492680788e23)) (q (ReplayFast.packedGroup 6 0x153c8588159212a0224010808f009a412c82383cd20b2185494984e10bd60834037914d0e021bfc38585ed26b64d248b64715885e449c0ac90952162013485f80230e2a45b4037810521c64dbc9b9c54723364d448d3537180460e0c995536fa162056484a804d085e449c85f802300de1bfc2f687fda57e4532082c6ff0e3217b4380815b24ae0a4c06d84f3031a1ff4082536d84ce05aa9a4c42f224e056484a90b1009a0634149936d23351c5685f8715234e4d248a643678a7e0d9a9a4c42f224e056484a80232162013498290a48e2b056484a87152222008c858804d26ce4d2238ad14d216210bc8938159212a06f42998023009a01bc38086ff0bda4afc279919b0d2a468c38a80db26db4d4487147158e2a056484a8023085e449c0ad90b1009a1bb404490a3007e061c12f827b01de107c8d553678a5209b49b3535780864d5a9b5c1b3030d4da601e80fca4934924000536782de1cfc94e806ea6a7010c29e827d030d4c56266840326294c3e3e0844aa4934a743f7922b8c1615b28d4c51f264d430e29f804706d9225e22a8000885f002c2ad842e8e2f01cc22ad29d112d114e3b28242885f4c3c8cd43bf8be215b21ddc51f0a8617f4924932687330084026807280174d4c8d391a907320eec94e87ef001646a49a9922b234d0eee00583b582b2000484a43998bfa45321b3c04725f1002e9a991a70732438c1b391110a3e002a1b3c159212a0e64871804f06ce428c9a991a70716467c8cd838d23460e148c280212096411c1db83b507760efc03792050dfe17b42294399a6a6469c0ac909523360e343b091a280170d9c8518159212a0084027806f02b242549a991a7070a46141c691a323360e2c8cf83672146008482590470e021bfc90485ed02de114c22a842f077e0ed490184fb0a060da40058398885f0eec21783650fe214ec85f826d2355114e9a991a7235201ac032845288ab48148cd4453a24e4d9c85843bf88aa114c2564367a6a6469c0ac909521860e2c1c68385233e466c8d1918500820efc9b083b706ce145c27d853b2222104c21987432356009485f90e304da036c38b816ea47b0e6c1ad50c3a186056484a80c52162013403980c5216246a49a991a70a861bfc94e87f90fde45342fe8f4b0ad246142758517247a4d841eb919ea6cf088484c50c3a352056484a8027230a0094888853f26c2467c86183d7018a42c2861d353234e007c0ac9095004a44440139185004642fc9b391ab0a3646a42a185fb0ad2430c3f553678a7e10dc13e836d014a06229b2c53f26c14d8e2989360a6a74d4c8cd536180820dd2974c159212a0e241bf92e923454d4e99f9352a64706cc99150f18a9643c29a9d35321614d7e083935d888a47aa9add35b0a6201149ab836922220e6c0f3809aa6b7056484a801f004a008c88890bf26af06f42998279030d4d4e0ac9095229a46a49ab90a326a6007c0128027004644448c290bf0a664c1c8d1935b0dfe00041c48375233d4d6e0ac90950bda4d64893931123354d662a587d4a69709a49a5535782b242540109352a6ab05640379094a6a7056484a914d009a46a48cd91e100d601bc89386ff0a9617b43ea535180d247829a7c39b269b14ac1ad533b8a96008499d534b8a5205ba883c52b220d4d2634891aaa68f0e4c2c4534584a20ad29a1c02100dd4d0690a82c08e2f1c5c077533f80ca478299ec54b00a24cee1109298a62715840d4415982b24c4a993c02b03ce495298cc03104ce05ba92bc0570526064a0acd14d24ae449c0ac85472336017c993933b0ace1f9c2f6931900ae438c22cc45923894cee0ac851d0a36461495391aaa633151c0c8821726314ce62f687e70c16159a99bc4290f971ee43e553358a7a061a92bc05d24ad4cb61288337056949a612192690ad949f6248846882b34cb48cd805f02b2444401c927d030e4c3627d9202a4fb45348cd805f261a469c993932d02b2444401c927d1776480c2b08559224e46a430d821701a22ddc99484fb03094ca618c91d2a4fb466c02f93292336017c9968159222200e41a691a307020e1c8c2919f0a7e4be40688187030a03ec18c91c50412101c17a927d2663042c071532d82b244448d181bf234e4cc41c3932ca66345348cd805f02b244440df91a7264e06c4893856d0fce17b48529330a66708545bb50c38f62430c1db5331819242c2924d2092491056606481590236438a92bd1f92335225e3f7856c82b3033c858805302b205a48a690a3040e00ac0f38089024e42fc06d8087026245b4133889724ad4cbe019852b2656099c3cf86f502dd4cb606a919ea65710741ae5329a3c2469a979c055042a151c97953278bfa4c62992c3bf233d4c8e2aa8533035606a40c391c303094c8629f8186a63f0bbc1045257a4ae05aa98dc53f03094c6698b91a8a627469c986d19b25db017c8f052e9a60e461238bc7170e7943b62a390ec87a301443bd43cb879612541e85231806248c294dc5b10c354a56115855b23e9201e1158806a1eb43d4408410581b60412943c63f0a294a163a98784a4ff1e1c3ed52678abe06a2932c6630f9e1fb2925c1d90a2949263f48564a47b08642eb5233873a1e22918c41d06b11e0602b8780a1db429430690ec8adf4294306856e902300b4408522f8a4e0d722b7c5ed0add48a621992f8a41b) (q (ReplayFast.packedGroup 6 0x4fd410c82151eed4fd625584a10932129c76a82171de94fce0a180c0a7e313c417482fb041212ac0a082f10932050c7cf8eb11f463d049f881ef079e0d2c00e8163045e3d5c467822101823b62278c2e905f6082425581410932050c2788f9f1d624fbc9f883cf0696007428492031f154fc67a081ef0282050c46d83a71f0e0d2c00e850106d14fbe0a0814302c24fb600e93eb869a3e2a9f4cf5f042a3b729f2ceaf1d4e3ab410a81e9119d21b60a0814310d913c69f48141028613c40f481ed1d5a05849ed529982860304106929890db06140b084ff003913c617482fb04124f949f484f1093212ac1e7886d11b64f1e06688de91b705040a188db11ba007246fc8df074a0e8475a48df9d760e9c7e8486d85f605041788143045a233c437801d11be21b49e388da90df238446e886f278f02dc76e83a71d4d13c617482fb0412050c0a0834b003a142428093e927ca12ac24c836924060f349e384f11d714f1e0a1814124263cfc066814302820d2c00e921305e24f1c7698215119d13c60a181410696007444a850106d20e6c43688df0a1e142490982f10a4a05b439d92090ee61fa49f581c501964f1c2f488cf0be202dc2cb8eed09e2159a9f5c50f0a120bec17886150bd2033411653e98282050c9f3801d0a12480c7fd53e58282050c0b1801d069a4f947fd53e7869a3fea9f2c49909560d2c1e793dea7c748249f0c7e90acd4f7e1a6834b1d7207b446e83a71f95233e0a08143119e232c00e53dd83d23ab29edc01d069a3ae29ecc1430282484c75a80391cd60e149ebd2c90ad11966263831b0cb1060e13d8182a7ab025c0a453d3832e0b2c0e353d185ae15f409c804303914f3e2ce85a90a294f361f384b3012e05248a693c2a79714dc29a8438a793161c25653c782ca058c11653c584fa4f029e1c4b3271944b62d3859b0a29195e32386570a290b6626684d11b7d07ee251849d08d107d60fd82d903e944a626884d3164501de3098076a0c744a4896838320c54e3e043938ea76f0c1c11c93b6a78314f40c453bf8cda15f434f53bd833207029ddc33b046b19b427086be846308d41778230a773021c0e453b7839a07da9dac5ad078d4ece2018788a763065c15b53af8bc24ea29d6c65d0d7d4eae0cb8373045d4ea619d86cca74f1dd43b453a58abe069a9d1c63704e5089e0e680b7044d4e269c48818a74314e40c2475f844e1d7c1ee539f8626461431b8729103e4e4a9cec1dd04dd4e6e9cb8226a73319bc35f53978e661d729cac1cd047607da9c9c593097e1aca9c8c5e10b894e3e16b857d03914e361c883aea717193435d53898f7210a29c3c1a125054e162d5859f0a294e060509380a707074419d8232a703027400e537f893a0f329bec39107514dee07d843ca6f31de439753778ab6069a9bac5e1067608bc9b9c0630465102e20580e28f7b1ca43de536f89ba02dc0aa535b840614e40c35355880e119a917c4c3245d4d261c883dca68303ec141532580c6007298cc5af23cd4c0e2d880a504114ba68fe83dc8f171a94330824b0f1520a62ae92928f5f02dc26e86a50ba60f743d587af0df21e1c39a882902aa1124362522f84960c4431b80ed04e61dc43b686fb1032052c359808f0b1608228edc4dd020647fc0aa51ab85ea08128d3c7c32345466e04b919a8f171e2c36251a389b6198423a919f8806112a0fcc26503f1466e1aa9185229a0eb28c2c30d0972025c8b6c0ed02951d7e3af87aea29b1e9c39251278aba4c72888c20303aa16ea882c43d08722036022880ca1c7065c11650c780d2481282fd0c720be015c82950c7809e014486350bf8a564c9a858d34b04d24d02851c04d00dd425698c90598e720002825c7b50855056693693268017002c0ac879b2335037e06f825ca093018c94a4807804a49b48d44785844e1d6c3c247fd8a8e147c30685688f37019498b474f8c2a15fa38ac0230ef61e6c882442f884648ba1dac6f90f650dc6031880682b31c54094842f224e1d3c9b983b502b24254858804d06e2461401380730dfe17b421787fd224d41162a3924e8e9f45b41da8159212a42c4026842f224e438c149930322990ed61da86ff0e2217b43808159212a0dc48c28385234e0e0c8d1919b08b6438c1bf919f004e0d14217912702b642c402680d3229a428c10a842d8112063405c81010dd90ed61b8918502b2425401390b1009a4d521b8c715085e449c0ac909521620134822904906e2428c1da91a3260e10cc8d3842d2222009410f807307164c943f8421f8a3e00942a3804d0e021bfc90485ed0fa205bc3ef90990326092c186821b043e10d638e874f03ed10b638a8045076a468c219853f25f10ed61b890a30e2a10b48d39363233e4ba41da442d82b242541c683b5876a10bc8938159212a42c437f85ed085a469c3ef914c885b1c143e4837121461c54022800b0a9e14c49b1919f25d2466c97c84132526111423d43718e2a011421791272162056484a842d234e151c8ed91ab0a3610d48d1838d07320dc42b54435885a469c38a804523b646ac21791270a8e056484a90b108664be429f911120961d1421a504b82b242540109209269604bc8b6450b8a0a142a21ac7d5229910b68cd85310e2a4c1c005854f008a4be42168435093a4784949806908d110d638a8531008a4be421a83690016) (ReplayFast.packedGroup 6 0x3ae20c1c35f09e2060c00f931703da3fdc3018c390e021d8c121820d27e6428c7704c398a3212ac0a084a10932129c0a191e5241205b47a392131f960e9c1c2835a88ab11541cc4b6d848608349f980d68c1301442a392988b330e2c3cd8ff683070d7c278818316da30e429293270e761dcc0f6806d01ae1e6c7f690030c120e942cc4b6d83061494993873f253a0d7c278801f028647845b68159073201447708efd1ec52db630a8c3905d207b417d820918821a545b68fb09883400c0b482e909320bdc2538ff107063f2c02282871e0610f4136841f180530e629293270e7e4a7439d870d03da007c61c8005813600140374c3f9fda0e247f84c39803e0ba417d820918720e9429293270e7e4a740f68c3f21463b943cd8fec987f0e6c3a682e909420bc430a8683248e1afc3038c67184a1b546344c39874e07b446f86150d223eb45b6c607068230920c1c35f03da13c400f82e905f6082425581410932050c620818316da484c0218177037a0f3c61c8c3f074e3eb47af805100de1bfc2f680790d063fa261fca39180212642538c3f01da30ec347843a987f3c043478c2b07063c2261cc49909560f3c17484a70cfe110461c8c01147230fc61d8f138c6e03b47894c39874e237c7d68fe51e0218541358c090b1a302a5b6c06d05ae07020c1c1ed06be0ba417d8209095612640c1860716d618541e68003074a2d920c1c1ed06be0ba417d82090956050424c8143242614cc1e793d91872060c33f8b6516da237c2c6861516d530e60f68c391f594f660f693c786822d82620c1ed00da0d7c17482fb041231041b880d70c2a181c5b54c4183663102975c1431dfb08ac0604c41a3c23d12437c64305051f5e064823286d748243b1435f85f60bc41af822f04660834278801f0fae4f741b5852524aa1cec3b2860704851f5e17d82f106be08bc119820d028605049098c410fae21bc7ff4c4190de3ae23ebc5f703da090c3b187f30fae3f2c437c56105110dae25584a10932129c9ec93de86bf13c417482fb04120d7c9ee836b0bee31044378e7725d63bf479f52eb86be31044378e7705d20bec10484f106d617dc9ee8143278e4f648fa93e727de1c0c3b2926325d54fbe00f84ab0942126425390a31da64cfc7a353e7803e39dc9ec81c905523c54027806f0bee12ac2508499094e1c0c3b292631da64f7e1448f46a7b315847a253c782862d7c10c92eb81823b4a437c86f05d20bec10484f106be0dac2c093dd0bee14940b6873b0ee6165c1d2876524c6090c10b92eb028603048fc8ee0a5d73b540668f6690df310417482fb041213c41af836b27ba007c7568e6b0a4a495439b85ed10de3abc755c05121e121be2fb8ead0a4a007c92a92090fd21cfc94e87370e323aac7608eb9267e21ba755c5430ad20e141c68eb51d723afc022874123d20ee47548eab088a0a2c02792ea98830ba417d820909e20d7c1b593dd18823ab4292803b0bee160400f92550e761dcc3b2859711be032c9318ea69883126425584f100760f3c17482fb04120d7c1b585f70b024f74620852502da1cec3b987650fae165c46f926301963b72931c2190485310601d8f43074e2b6e0418b6486d74f7425584991d8e3d4c1b58adb1d3600ec6204adb9d8e007c0b6873b0e7e1c3456d4c41879e3f8461cc3a716c92b6e94e8adb019a428c7794adb9d8e12ac24c8ada86d71494763801f02da1cec39f870d253a1e741b5803b17e23a6a56dc3cd202e0e9456d4bf18956128424c84a70286428c46d4adb8956128424c84a702862fc456d809b015a236e0608ef486d73b1c00f84ab09320f3c7f083a717e22b6c1ad836b010a3a6a1b5c4ab09421264253838501363ffc81980ad267e3bd21afc4f105d20bec10484ab0282126425381432426010c1e7835f1fc23b1c78883a703da28e45b28177180203b461d848308750d7e24c84ab0286050490983cf09e200e400f82e905f608242fb835f06d63ad4735852311b63abc0d485410aaa4f64760436b828607b41b583a717e230e406093f498732fc425082f10352157c3678c410ba630e21b5c1ed06d63d7c0d485611f950dae10b8b5e86bf17dc021803902860504909801f02ee4f1c0f6835f1d060dac7af8efd842e152c028824324c606421b5c1430282484c0d781b31fb2150c77e92c906d53bf617882f7071a3f2c7ea83b923d215843a187f788ae0ad21afc1ed074e148c3eb8bf1147230043fb82170f3a0d6c1af80ed1dfa39c40d983851e154f1e2fb803902860504909801f1d6a39ac29188db1d5e06cc760854327b1236e0a182170a9601440c8874b253a0304437d0a31d4d13c60a0814310de05849f7801d069a13c49f381ed1d7113c617482fb041221bc0a18141093212ac90983cf27de13c417888db278e3b1481e8fdd074640549ef88cf27cb033411953df8432033477853c785d20bec10484990956050c0a0886f24260f3c0b0801d27be4fba437c4f105d20bec104814105e2050c9f893e527ba236c4378233045e058c00e834b278e4f9a437d3dd0282050c467886f207a085c7b9816327ef4f9c00e486f919e050c060814102864fd40b1801d069621ba9eed3f727ba3b129f2d3f109e20ba417d820909560504178849902860f3c1a5801d02c608bc9f993f5119e4fdc9f28ec4a7ef079c0f68f50a7eb)))) (q (q (ReplayFast.packedGroup 6 0x15147518e8707a3115c8f5435d9cd604bc0a0814307a106d60978141028606d41ae8e6b1d060f469098e7707762b6c74d435da49204ba03bc3bd00ed0ae67658f55100e0eec028804d209e3df49758ef8836b04bc28e8141036a15ac15c87e90fde4794904929d000239ac738802d217e0d7492e8e7708263a7c021827d01f906d60da87e9245506d62a381410286479490487970c1615b43f7929d000239ac7438e791ce242fc0b18e7700860d3400e41578b0649ca097c1831d62237c7cd812f02ae3e040da8e7d00420e340008701253a479490487ef27d60f447c3851d24ba411492793ff1f4e3d5c2a085431f5214d4313816325223e8a1e8c1410286484c9f88f41003a147c0b1856b0a8e3d5a0dac8df1f3604bc0ab8183036a0f440b08163038622aa1e8c8df1f3604bc0ab8f81030606d41e88141028600741a58f8711be3e6c0978183036a3ac4255849901aa3e44280c3c927cd0f4601d8039006e3e1c7a0932f1dfd06d61c08b8d27f1055e46f8f9b030604bc0da93f9023a3c6c0a08143026204a473e8eff009e036c9f68eb11cfa008417d82e902c2055c0b182031eae07141e88837112a20cc38080910dd906d6097847111be3e6c25084a7280a14047ab81b50e1211a48f48f8a8e133ea40908e7d071a500400041b5803e06d473e838d0ef63e1c384811d1e354fe61c08387207b3e1c9f78f908a0314041c683811cfa2e3601d8f868a03151ca02856b0fd21fbc8f2929d0a0240f23bdc0010e02479492e86871f4d1c26027838d280a007c02380451e823bfc3bd8701253a48243f7816f04da3e9c9ff86871f51170e2c186cc8a0300ec01b8f870f2e3bfa097c8df1f361404a02812f003e3e5c0c182fb05d212645c693fb1cfa0e141c58f871f223e2c02383bd04063d041b2843127f205bc39f929d0e12140c35d85c2a7f700ec7c3837d01aa3e425c6c8df1f3614047cb8eb1171a00ec01c803701aa3e1c7a08eff1f2220443cf86f5005e04dc7c04b8d91be3e6c2809405003e3e5c73e8b8d00e64feca018f80a80b147428f8f87008e3d02a01d4010d1a3ea2a00d29d0fde4ffe2a2856aa7fb05f410153fba53a1fbc380920927e23e1c28e856b0a863e8c98b8f8aa7e3011c0228f41005e3bfa5c6c051009e3e2c7ab8f1b0ac21d0a097c501003e3e5c46f818309f614dc29c85351f0e3e9c5c680491f3639f41c28f4127e21cfc9a5812f1f014fc694e8073009e3e2c3a18f1a971b3e9c7a08f8705d2126417b84a7006e3bfc2208287084609b40418b8c8a033e5c0a1814127da060c28093ef1f0e237c7cd93f1070a035473e53f182c2058c06a81c511554fbe29b90f5877a0da2280c8df1f36060c17d814105d2050c9f7801d02c2058c280850f04063d5c2a393f121e94fe621984311dfe09b47d353f18a02491c97c8f8b08fa47aa87acf911d6212ac24c8f8707920df487a85f10b7d4fbe7c888df1f363ac4255849906963e1c1e4837d27cf0e8c4c453df85d212649ecc5bb25cf1a3c35d52af8c961aea923c14102864b9a859c52d0afd3c2628185c298033e8c77f8f8705d21284178849905ee129c34786890d2a3e9c22086cd1f523e0414184230d8609ac69346098c22160c404857e8a470ba424c8617077a1a3c35d85c089e3192c21e418389e2060c7cf8eb10a463e1c30480470076007c6008f4102da1cfc94e8e7d1e123e2c384c7430e113c267cd8f4102da48243f485250a823e2c98b8fa31dfb17cc2b34c01808e3ac402282e905f608247a08f9f03de3bfc174849905ee1a3c33f8fa7050e09b43588c0a8e133f9478d4609807639f47cb8609071a3bf2304c03b1cfa011c7a0905902d9148e0c18eb11f3e13c42558499094e0d4c29183a7079e18240f78f410072010c73e8eff0e123e5c21d8383083a373a384c0391cfa007c784835b0f3e1c24600503d800239f2784c3851dfb237c7cd4c0180e201440278f8b1eae1d0478d4609893212ac1a983cf03063ac47cf83a709e20ba417d82090c1200e40218e7d1dfa30040bb8b649dfb3bfc51c83530932129c0768c2b18760e1421d847f1f36485c7c54609893212ac1a983cf03063ac47cf83a709e20ba417d82090c12012409483a716ca072446fd1e11f1518267a080371dfe182413381311f01182617482f711bd060e0c18ffb262e060c27886091d2e00e47a893dd1dfa3f74762801f207a42fc784873b0eca4784817837d0bfa405493180cb1de13c2685f873f0f3a441c755c0d5202918260c184f11dfa3f7400f90b3205e0e147848ffb0c1240f496982890fce15842f68eab1ee518269f9822b0c123dca784c18309e23bf47ee801f1d8a3c247a88043216640bc1c2851d1e1e3bc402683990e2a1bfc94e90250bda1fbc8528f73255e15148238ffb08ae47a2784cf09205e42ce8f08ffa9e1342fc39f929d070a0e6403983bb1de2014481e93f304563dca77ec01f008e00ec02293dd1ea23a5c7878efd1e1240947f28f3300de01447fd87411ee53f96027806e9e130004851838d1de23fec99f902e9dfb3b14380920924aa46a49b68529205e3f0c348904091bf3004098827e8137022404d435f81ae1e6c743418385d20bec10484f106be060c46f8adba62e3a1a46fcc390956126401d83cf01aa00ec0f688df15b53106859879e83070d7c0c18c39a62e) (ReplayFast.packedGroup 6 0x4f949f981b5030613c4483861707c604bc0a0814323c223bc48488c908e2047c09a812b122623ec5f688fd193e23dc5748a4b11f2007425b84d309ce0c4c00f80490fb62dd436581770e42417c6378149028e01bc04880e72471244e0a082f105ee050c48f823f15e229646628919122e244c66d891509ba0c9c00e84b709ce007c02487d90d9646d4158905f235e054c647806f020248ea48fcbf90dc62fda477c14102864fd40b186cb124208e411e88ef123e30ca490d3f502c6248411d8c1d15b2172c05b8ef2924305040a1897f1b1e247e00e88c902560122484cbef195a08fc64a480d8e061d944068ec70bfe4b02406c7030eca1c0490481e7217e090c2ff8fe08a4701343ea874b253a4784464807289e3185c2968499094e0ef440683650b82148c2784907a3c23a1a466c2171d0217fc1a08ca089ef154c74342b98d221aea0dac1830b06184c0da84f7057123267e583831fe122b6174849925cd1c2601280211d59195e9cc85e689ef14b42de854f05d2128417884990bce1aec34186be8573026415c43d180864f121dfc6570d7506d60c1809905f60ba410181b50b06184c29c8161077e3fdc2ab834d23d6145433b85e6877f184c2c184a105e23fdc2ac870885734c5c7fb41b585721a240da42b9830612842a786130b060bc438441b58a9e04bc04c81830b06184c17482fb040614e40da81430282484c0b08499094e1a0c21c86bb057200741df91cf0afd0efe0a080fd1322267c4958f1310910ae62a7816100224b7a0dac1430282484c98b8e8702c20bc417b84a71f960e0c7fb8ff10a9e15fc36581bd0d1220247b18fb10566401c14a8341129502660c182fb02820ba40a181b501320ae41af9213040601da1afd3171d0e0e1441942b981320d7c0da809907160dc47f64099836a05040a180990572484c1b5c36b070a0e2c7e8436b9d160df474142b9813206d409783bf071a0e2c8058ebb2542405c0018fed0bfa079c8d4873b0e7e1d9494e8243042e3d9c3a08fe51e5102660da812f03060bec17482b904060f441c6838501323afc7568eb51d72009429b83bd101a0d941548ea908623a9c764804d26cd026617d82f100420d74154823301323d4c8d4873f253a2fc204cc2a90bfa13dc04c8f4d06d63ba227bc5fd1e860dac76e40998bfa0aa417482f70a6e4fbc1de804506ca10c414380991df63b341b5c1e723520dac931409985f60bc415482330042158c04c81e71da6022402682190aca025c63884f7045515964548a2489ef025c073890712121bb204cc5fd004213dc385920923523b4c044804d0432026446488cd17d2039c37644f780421c043b18fe524c6090c767874127e90d7625584a10932129c7a3835d1ffd0f4615c812f077f39ac74d8e7706bb17f42a1851f27c646a215cc1b5025e05040a19213057239ac74d8e830bfa150c1c08e871d1e0aa47368143028205841a6801d008639c404492131d0600b428e834523c61d8490292031d4639cc222856100a6036c73c8567053613da15cc1430282484c0b0812f05f61284178838d070a3f5475a8fe11f9600841a6801d00863c0415482331dba022402682190d9a0d348f187611fd23c843618fe501b6248448f923885530bec178814301824804144422b8e0201ba0dac12f06ba0aa411582b904560d7409781b50552050c0a09213077e159496483d08acb0d3409782fb09420bc40a191e324061b3c2b0822f01824fd46588cab0dae32b21e8d02925a63f5215cc1430282484c7ff8fcb25924b4a115c2b905520d7409783d103060efc0a18141242620cc28e8583004214e498b860b0aca15042a385e91ec608341158ee107321c0438191e50eca0d6c121839b259920ce98b8fca87a30f4461c8ec687a304bc0c185fd106501de29b8076855304bc30583bf025e0d742b183d105522eec454d1f903890f46756851f1d724c5c76383bb8a864f5a15cc12f06ba06d40c183bb1d7e3aec3068eb910663ab428f8001253a1fbc2b485410a8a0f4415c43bb86ba0eec45684ab0932050c0a083bb24260f240c1853906ba04bc1df88a90b0616fc0ed80010e061d943058b6d025d28a610693f2915312ac24c814302820eec90983c9025e0d741df81b5115218345148fd50746374a514c12f036a0d741dd88a90c1a050c0a0921315b63f8446fd2c9245922a60a181412426402c80b8fd10bfa2b6a1ddc12f06ba237c1ae82e905f6080c0da856311523d321b8c79b01ad0aa62b184ab094212642538f47100e0eec028804d009e3ffc7b18ee11e4a0dc494a82a9039122b60a0814324263f2c7f68c4110210efe1df835c91530084095811f026a000477d8f1503921bfc02780db115a22a45b18a2901221ba256dd2c925a63d2c2a0854507a2413a46fd05923510efe000929d0fde0efa419ceb9069a05040a181610a72484c00e8eb5003e010c75480010e024a748f287ef085e4b4c7a58ec91d8e15142a385831d963abc31392728ef74a7c7a545659e961fbc94e8399019a3b821aec1b5025e0bec25082f11d1e2b6c74d8e87069a0d740668e6d04661b3410c8cb10d86478c751435d86ba2b6c2b1861e86bb2b6c74d812f0bfa0d7474181b51d1e39ac3bd85651d151dee0668e9b05f60bc47368233043232b2384c6bf0bcd1596305851d102247943f485650a82)) (q (ReplayFast.packedGroup 6 0x8b40488005025e3ae47578ea7042a0ae41acd24724050ae6255849900760f240418b7b16ee0f945bc4291810600720f5c1e71e8505ae04880050956050424c814302c2484c01c83c9013200720acc0c9000902661a68005025e3ae47e583a301920d347b182fb05e208b4770821512150246002814102863fb41a6809102c200e400e40919ece3aec002812f05f60ba417882030006079c064822d1dca08545af8083119d01c60a08143112a226400e40498be2090c12381db03ce0d040018fb5007206ec4364005809201c47f6800500e202447e583a31d710246002816b02b20f94097839b013201c47fb818309560bec0a082e90942126425381432426080c9808eb91e8e3ffc0f3809125021d9a0acc0711d7201c400283a31f9605ac0978049000a02640388ff703060bec0a082e90286484c101839b2602050c0a092130a5a12ac2508499094e3d1c7ff81e7012230b43b18c3f24120d94993843102b10016002816a836b0b440e0416b80e23a1a074c2e9093215fc15c81c0808b14b40744005830604bc04c804900e23fdc29684ab05f6050417484a10932129c0a1804506fe30fc75c8fcb2426080c7a381e7000a02447ff80e98b06184445685bc8123050c300926304864af4770400580421d8c3b3870b253a0012022c0711d7204bc038802101d206d47e5809101d20ba417d8169040630ac1a582e905f605a410181410286011446b801c82b314a4801404585d20bec0b48203004201c40228363146e30bc78180ed00021ce40b540e980e212ac2508499094e3d1c0488021025e01240c1809900e23fdc25581410932050c90983c9176a06cc7b1805100e61c0437f870b0bda026c87881b302c205040a180e9260205cc4c4801c81d312ac17d84a105e212642538143045e236a048c0010dfe17b4380812f03ce00840248183013201c47fb815923ca079c0ed84ab028212640a18f4524260f247e59301068a0d6c7ff84ef0a4e43c48018f6307a206cc7818a2b012203a20acc049013201c47fb84ab028212640a180511ec63d1490981b307922ed2074d1e50dda03a41ac407180920264097815923c23a4c8088371206618040388ec1028605049098f4f03ce0d340b1801d008a3c2c808801f03d60e2481087411e5e3f94380920926da0a3e09a8fbe83d73b040a1814124263d3c0f3834d02c600740228f0b003e07ac79780010e0248249b6811d1f7d07ae2b089091fca0a2c38191f50eca4c22038c12f013201248f0901106e240cc3008e931cce3b040a18141069a05640b1801d003e158409d8fd906fe0e8c0da8f4f00863c2c48381eb03be2444797804f121201c414587010e064bf48f287b1035e0d641fc8fbf084210641ea83d305220a3c3e94911828605041a68163003a007c7609011036a3d3c0218f0b07460dfc2b080010e02479491892272041242602780db00e21bfc38c935e920f04bc04c815923c23b04749804920220dc481986011fb20dfc1d1814302820d340b1801d003e06d47a78907095612641e48c2a920f050c0a0834d02c600740ed8173262608349408767048506d61bf81b5217d241631f862e91ef058c47b48f991f23f541bf900a91f30e0c1c48fd091ef14b417b84a70b061454348868b0c5d2336039926f21e10dc6024837091533d9c1bf8f5e913b014498290f08a47405c1bf8fe089ef18fc35d41b5a3be441a0acd1e100920264097814102863b0474990111ede008402881b5206613dc7ec92131e9e035c2cc815909d24a6227bc05100420e8c1bf80730e021bfc8f285ed06b613a43ea819114523bb20dac051004205040a18601042e43c43a3874b0eca4a74121807303ce0dfc7a792131fb1012604c812f036a012476090331d2613dc29191f91ede014487887452412480c923804500863f6485f8f4e8a4713dc04c8049025e3b040da903305f6050417482f102860aa41198eed0432148c90982031e9e079c4548b5e8a4704bc04c80491d2613dc0da82a91d823bb48198f0b1fb2148c8fc8f6e8a470d14044804d0042056c99d90f107061d1481086ed0ec2036c79744f781323fdc024c1b5025e060c17d82e905e214b430b80490406148c74d84f70afe06cc0de8e79045e2332291c2e905f6012410181830c2e06d409782f1019a08cc47c852311ee1b2c9fa8b768a4704bc06682fb036a0bc4119814302820ba40248203242613c40c186170956128424c84a7113a15042aa85530aa24fd47b189050d9e148c5c38b8316f6172477a489d91f204bc06682fb036a0bc4119814302820ba40248203242613c40b081830c2e14b424c84a7120e24140d493f5113a00740be804308763d8c0288a2516e201cc5be86ff01da17b478893591d9922769fa889c920b06d406688f9025e0bec1788233028605041748049040605840b981b3003a4fd4482490782c205040a1834d120d23e60a1814105d20bec0248203242605840c186170a5a23e4464834d0aa6241e00e81730afd23e60da812f019a0ba417d80490406060c30b86cb27ea0bc4119852d05ee1a5447b857f0aa6154492382b302fa3ec45ba8b71057e2dca47bc1830c2e0ba417d8049040606d409780cd0d964fd4178823302c205040a18173003a22b448e88fd0dc22442477c52d05d212642bf850327b113c601080271d6901260da82fb05e2) (q (ReplayFast.packedGroup 6 0xcc9369254820b060c76281410286058401f93f71ff6012c08288111ee6017c03280691d2e3bc479986e91fba009c7cf821521da01cc81786ff0bda06440c6854d0526411c3458fc28dd301a40328ef100be3a5c025810510223dcc17d82f10dd23e7c11693328dd33bc4799810510223dcc0c18ec5007e1ba4817854724e23f0c7cf82150fbe18343a3874b0eca4a74121807303b6008c40582791e1d1ba67998ef11ee60bec17882f7037a3e7c1168fc3056208541498c82820b20447b981831d8a00fc3e9804b102e3a5c1c5837f07121ba47fd902f1fba40947998065260e4adc7788f0f004621b40de8fe5020a3f0a436c53305d20bdc34a8283030d205e3e9805f1ff520463e987d780d63fea3e9c1831d8a00fc0b0814102864fda389c183018a3b120c1c7131de2023c0c1879f80ca3fea389c08f0e263a5c7fd805f03051c4e05583e3011e01b406b46e987160e247fd902f08b64092279c2210a960f5c38940b982b61c442f68191031a02e427981010dd11e7605f80048ef7137c0a9476780ca4fca3a2d31b1ea1030603180c08e830dac3bd8fd08e173e4480b90f11ecd1bd625082f10d99195e08186611e7518261c2838d1fa914065db8b77016e2b3a220cee108470f5c7ff442180d64c4a20fc79106850f4e002807b01ad0efe17482fb041216bc178800500d6019411684a10c264fd43668b85170e1b4c5c043719cf239f474d8217102d0a4610b930b21e109ee2968013002a0bdc253854f0c1103be00280ef1cda019474342418c16090a077ce6b1cfa001400482fb05e202ac743806b1cf208b410a824101de3a4c85287470eca0efc74b829107a6090a077ce7d000a3a1c035806905e202ac17d822d1cf20854120827b02b639cc7358089009600241748371052214b45af820301de061a13dce731cf20bc417b8e8105620a4c5b940ef84be1264253869526ae09ec7478e71087a3a7c20f80db00522434003c00701dd0dc61208e7d000a3a1c0358e79042a0bc405582fb045a39ac17482091d2e07b45af42419cfa0014743806b1cf2085417880ab05f608b473582e906e209041048e9703da15f43038bf8848310841b88e871cfa00140358e79042a01a473982f101560bec116804b05d2090474081bd0d160b341018ea305362faa120c2151ce60a4c0c687470eca0902210c3710a5a3a1c73e800500d639e410a80691ce639ac025800903b6079c73b81bd03123a0412f8293249a06321e9c5f10bfa3a6c2ac92d0877f07b4301824286e30dc40028e8700d639e473e8e93214a1d148f281c7038a0bec00482e9026a04a41688e8f1ce21e5c741880b076e0ef4104429183b60a421b8c0ab01ad0d663ec84e68523079c9d08e7683d70efc2dd412f8cda1192048c02302523aa2041c469238901c61a08964807714dc01d90f4800b012406a8004809300140c1809106b2156c1488049202206e421081aa809300140488163052205040a1804900720dc2024c2911d7604bc04883590106156c0d4820d000a058c1e98fd10306160c255849907920bec17484a7040607ac00191a900e22d9439d80370eca2d8c02483550b7e2d9c29a8440810700140488163052205040a1808306e300741a68fec85230014048816307a604bc0a0814306e2108c0dc81b10a020d3414845019fee12ac2508499094e3f2c408879f0dea46a47a34423800a02440b183d30846195c280850986fa3f2a280c657012200140b183d31f96050c0a0809102c6142400e83710956126400283d30a01142632b812f08460244002816307a60dc417d82e90072080c28488110f3e1bd48d48f448caf02441ac855b2405142601c816b16c5108e0c1809109561264002816307a60f241ac855b03561084097837105f6050417481431fb20e8c7fb834d003a00e41018f4f03ce04cc615837b204110862ad858309420bc4211437181220d642ad81830b06128417883710356108476084238c22195a210c12f01220dc400281630282050c210803927b510860b183d31d6a0df4306814102864f6c0b183d31d6a00dc7548421238e3b2c2a290e50846107476486931d7d108601b8ea91d5a0ba417b8eb304fe099c5c54371800a02440b180830282050c9ed435989560014048849902c60f4c1e4837106b20ba417d81b10406060c041850886b30dc4002809102c604bc0a0814308420d6475d9017202217f4385834d262600741068039000646a4229873a8e173fb41acc00501220bec178870b0072491c1ac470b825e001404883710842058c1e982fb05d2080c8fc84ab09320f2475c8fcb074630ac1be8ff68a1305040a1801d09fe143430f85be8843076c210803910d913be76081e71e9d10868fc809886e3001404882fb05e206e42aa83598fae06a20f5cebb03ce000a0b5c1eb1d69056616781110cea0ad2048c1590121026625584a10932129c75c81e71e8d024617d816b01220014097818305e208b41b8809927ea0ae41ea802b03ce10648d4873b0e7e1c343ce835910224fa21acc53700760da41cd809b1dc200ec1ac44199dda08547b743d59e7e085476942b98b064b3a04cc12f06e20bc417d822d05d205ac10180990a12232c0f392031e89026604882f105f608b400284ab028212640a183d30792026415c801c87a705040a1834b007600721b8c2f105f6) (ReplayFast.packedGroup 6 0x31476c804d0e2a04d47cb41838ade09041a68077020a05040a1881108aa0e6c1e287170e7201cc38086ff23ca17b41cc92511e863d7c0b087df003a01940c147398282050c0258051003a058479f471780ee15bc22a8241069a204438b8105078a0e6c380929d23ca1fbc1cc92510ffa3d7a22ac241069a20442b78077028602a40ed84550fa21cfc94e871780e6014402680c51da911560828143015208041a688111e823cfc30680510a8e01cc37f929d0bda1fbc3ef90991e9611522b7c241069a01dc03681050286007c0138025004605ac408860d04f20f1405481db04023cfc2b7926908ab060c106876684f33d0c780853906ea08040c48279038d090603b810504821c5c22a810502863fb41e080c701523b840ed8201009a3d1403987390fa11c5e22a87170e0201cc3cbc04d018a3b8238bc1050956128424c84a70286479490485991f9649441cd80a903b608043e88f468b334b8c0824455807e00f402084550e02000222acfcb23ca14747818f45212a10bc3cb8fb120061a4c7f8439987360f041e28f9124a23e1a0b5c14302d50d761e083c51fa1090600f8027004a02ee25584a10932129c0a18f4701763f2a0c1c1431dba02ec769416b803e009c0128f871e8202ee1e28091840202a203bc005012202ec0318f63000a02ec031816b020a024403b81830482008475c4241800a012c03986ff0bda42647ff82171f15060e002804b1f363b047b790330042233203bc07708aa3fda0b5c0bb019a02447fb8091017609049708091017605ac3ce81050b060014030806303063d8c79292a5200d09062cc8fec82d7041430985f1000a02440258ff71d723fb4010838b0e2d02ee0488005009601b4082816b1fee3e2c7708eb9011211541cc86ff0bda1c448528f63048202ec10682191ffe156c1ae44ef85d21264211d24109420bc435f42419dc23e2c75c810508aa0e6437f85ed214a3d8c38187650a720014004806d0846160c2ad824101ad11561c584ef1fd9108e75c8ee1020a3ffc2118fed08aa13be1c283bd1f9511562fe84548483184c2f4820d033206140ed824086bb1f4c968416b8122001402581050e1201dc039870124123fdc7c580990fa23d1203bd2751f163fdc75c838b070a3fb47e5807706b90246002806d00ca035c036800500d602440e282f100ca0bec116804b0012041420c93ef02d63dbc79f8f571d5e13bc7af416b800a012c0b58fa320663d4c7638fe109df0e14403416b8e1249d4002804b03d61d2c94e8073102e08845af87d702d60e1427747d79f360e147c341eb8a9643c40c880b984423b62048c2f1000a019417d806b045a01a4025806d020a07ac0e387d708320ef40488fa31f0e3d5c76c8f9b1d620e1499d4091817202447798eed1daa483476e409181221bfc94e85ed0fde21b43ef9359206521b67b78f7725a63d7a20cc5830ab2184c2f440b9820a0ef4278881701720e147af8f210fbe1d2c94e8fe48173205c2788ec11e5e3dbc20c80890171205e77683851db91f5e03680050e27019406b43bf9dca3ca475d8f670122008404482150e2502460398399012107ae002806500da07ac7cd80d71d6200140328ed900d63d5c025806d020a0efc99d87d71f450efe1c283bd1f0d07ae0028009020a14e40c2818705e2019417d806b045a01a403684a105ee1f5c9fa8acb01ae0efc5c1886d102e2e142d181eb06de15745bf82bb0d9e2dcc32b8b8683d7004c00a810505d212640f5486d8b722e1440bc6dd17010ef61de83b68faf0bc4002806505f601ac11681050b0615642f487d38c26035a3cfc5830c224b7a3a2c2fb05e2018c11981a686eb00fc1ba42ab85f60bc41559373238d143e9888f8a86eb14e41008184806b002401a8004848f05040a1850d0a1e0072024c0d5019e01220c1c5570bd104160c181050f3e3bc2082c1830fa6091c7ee81830012041480a87d70e8a3a5c01280211ea23b1429f83748e8b1f5c1238fdd03060024082901505f60ba403e80d11d8a082401587448faf205c3eb8f73048e3f740c1804b0012041480a807d1d2e21b476280891f3e085405cc0b924b121b69b183750a7e071240bc0ab0fae3dcc1238fdd03060024082901505f60ba41788f9f045a0854069820926364f745af47d78fae060a3e9cf3300d23fea389c0b90dfd091e0c187d71ff63e7c7b982471d2e009c38981830096041480a806500d23bc4799821500e61bfc06980b901123b12389c2471d2e0e140138383205e3fec812818300d23ccc00a800910223dcc0328ef100963e7c1fd86951f850fee10a8293214649bc0c64247820a3aaa0c1c105202a034c0024105820a060c0678ec4820b3a5c12387131de201340828f51004a060c76287d300820e2c1c4902f204a14c491492f91e1e10c49b39040848f050c0c18ec50fa6010417d810505d20814054839b1ea23e7c3898ef1009a00941a58e6902760bc403987010dfe1c0c90485ed0eca1ec47fd860f07f620447b9822d257e0854274818d048e090c0b7824b060e0c8c0ee8a4d0e3a12dc38f8148902305040a1816300d600723e9c1051ea23f74295803307c6126425583c70e263bc40c18ec502861f4c74b837f009a01cc374870103b64794054803d1e1e42549b8842f1f86409434990408fa70bec1748143006a081405446e98a56))))) (q (q (q (ReplayFast.packedGroup 6 0x1c2c27481911daa3ddc275860f07ae175a1afcf211ebe3f847d6854b24e10d762a992da85570d741558fd10e16009c94b435d82863d4c7f080250dd201cc0ed8701015247949a742ab8286180415581db01520e6c1ae90f10e8e1d2c3d8929d07f201cc1eb80271db90d7679f8f5f004a4b5c9a642ab85223cfc3748f5e855301b40028713001e007c002835d0556012c0098015020a0004296806d1d72008403986ff0bda035c0318f6321e23ffc2c186110a9e0aa21aec04b002a3fb475d881100d201940108f671e520efc77283fb1f690aae1cd800500da1c4c002804b003e00040828eb9014e008403986ff0e0617b43d8804b1ffe180487883f91ec6018c22042a98bce04942dd4091804a009c0a193ef09e23d0c1e0809084f306cc1ba416b8a9e18442c185110a260aa2092c58309dd03a62a785830c220bec1789253000a004c296854f002a160c28a861105ee129c074862f0c8618fc9b592750b7903a6009852d0a9e00543cf40a78026005429685830c22153c28a85e709420bc41d9401f803e3e2a03ac61707fd007e007810500ea007c7cb8389070640f200fc075003e01941a6800f10223d5c0288001020a09ec7d181eb0e964a7405393431d61029e1a6881100da050c9728f8706fe3e4430b83c111de02a403bc6950402070203ac01f00ca3b64178834d001e204417d822d1eae01440008553020a01d4758933b00ed01d600f82f1069a003c40882fb00ca08b47ab80510002154c082816b00ea1bfc2f681eb00ef4b6c7d1401f80020d3400788110286050400e8105000a091c9728f87003e01dc0b0806d242e22ac0e0811d0942129c345846880ef3d5c17882f7243e116c7d482bb1e360a6c4a6401f8a5a0dfc1c18f911f2e185c1e093de801f00040048005008200f403b8f87001e0e0c7c5931718023e5a007c0770002143c03b8f8b0012001400f8001020a3d5c0078fa3267a031476c400f8aa60024007800480ef0024002803f007a0104000810505f60bc403b80a70aaa03a413c82ab046606a40db8fcb1e063d140928fb085570024147c0c5000909e60048005008223241208617078222b405085c081d30004053855500120014082800f8a5a160c308800e814f029c03b8f62814f0024002804100ee09e4464818b007e0414000852d00da0a3c2c186110a9e03a40534279831601dc0048005020a00042968279051e160c308854f001f029c2c1800f00220aa617484990846179a147c01f00a201cc37f85ed21e23ffa13cc009000a00fc020806d0482185c1e088ef0d2a0702120cfcb06fe3fb20c1d0f10322153482740a78b76029c2de41258a564252083c4a70012154c0088105094206dc23088f7055611a48f440b98012478203bc00923c20006036810505f60bc403b800125c61f5c05c838b070a0dac304835d1f960494004801f007a00fc1af8f011e863f8415482330a3e3b7402682190aca01bc44e87010dfe3d7c90487190ac247a41dc816f0e86111414580e7020e3c82092c34d020a050c40880a91ebe031c0ed82010a8e3b747a187d5004a46ec3e840b9800201dc08292e31fb20dfc0699010800302e47fb80b900023dbc02880771f3616647ec8027020a050c092800900ca060c77680731e9e1c0437f820123ca17b405492bf043f0e6c9034125869a02e403b8141028604947a781c582c200fc00e412580ee000405c8f6f00a216647ec802700e61c048f2852b030600f4785932b212a0a3c8104001817201dc2cc8fd91fee0d34408803d007e3c2c7a7852b212a07147df804f1e5e049400090210e0247949b841c5817201dc2cc8fd91fee0d34408803f1e9e14ac01e8f0b004e01cc84a87011f7e4794217932b206e1a4c81041838b323f6409dc52b004e050c03986e90e02076c8f2923d015102e603b806d020a050c120834d030602e400f8027004a008c408835d04f202a41cc820106ed02e60c1824100ee041405c813b043e071409d834d10220104419421f80ee090405c834d043e2044020803f1f0e3f842fe83ba843f01dc1208183017204ec08281410286087c90983990006405c7c88f670a3e1c5210fcf871ebe15bc028821f00e50e6629b9360843f3e1c9fa8716827704141ae808f0276050c004804b00d60194054839904024fbc7a180731cca3d7c10f8edc8173060c1208077020a0bec178814306a6115405c80090096019411683990782106405481db040201cc3748f4107aa1c5a1cccf910e723d9a05cc4550306090403b8105017207161cc8f6700a207121ccc2fb05e21064063822c838b0e642a381c525321ce677292970fbd071608282fb05e207121ccc10505f60bc47ab8f9100a2151c0e2c419253208b205cc4550a3a0d4c0c18241069a01dc03682fb05e208bc1cc8f571f223e8c0288739007e071415480b916ed1ce608283c10282050c00e80a902c2076c3748f40873315bc9fa8399009a01cc38bc6ff253a17b43f7909910d90e6676a83990e2b01443fd456f80da02ac1cc80c70a8617f47b380510e8111561208077259201ac0c19317069a204401f806d05f60bc422a823308420ee416581c888ab02ac1cc92d3019a3e421ccc4ab094212642538ef5018e405a0c1c39903050eee7a1851f07763f821ccc60d112d060e03b8183008200fc01e8f411f0e501477f90951f02) (ReplayFast.packedGroup 6 0x39f474780131cda00bc74580351d0e154c9728e8306f6011473c822d042a329c1eb92db1d3501160078001003e3a3c0178e8b006a03bc0828e8725ca3a0c1bd834d102209e401e8e771ce24cbc0838e80806b007c0008e87001e000400f8e8f005e3a2c74983871cfa18340098e6d01de04140a1834d006a204473c821521da42947418747078a1d9405481db048500d67478e8b1d260e1c73e80ef0012010474190ed23f239e2017c01f00e9004e0008013003f01ec024400f803e003c02f8048803f000473e80ef001e0d340828141028600bc749801f1cee058401f827906ea08040de80a9003a39e40228e810782012c74d8e8b0c02152c1b8401f800203bc0628001020a003c0178e93003e3a2c22d8e731cfa03bc1a682fb05e20bdc7368035008a3a6c11983d7043247848f1806b1d460aec0748e78806b116c7398053020a4b8c74180330a560d340ed80a124aa204439b8e790bda4afc878854d1d363a8c13d921e805f0004077810525c600bc069836a805f0004077800f020a00bc74980c5017239b407780d31d1639f41a682fb02820bc40a188111cf208b410a8901003a09ec74d83d7194d00be000810501de034c74592e31d0639f4007834d0c1a00bc4088e79018a43b4736402f8a3a002401787e925a615a474d85451046115c751400f801e01b2017d209007a00fc7388e77005e04d4740400f8092035401a800f020a0bec17482f105ee017402c822d1f163d8c7f68ee1214a0854306874700ee1d9428482430a6e4a9c92f92e303b602642198185031206ec141407780fa1402007c00f1fed01d6000801f81a603ba009c0c501dd003e082852d00020ba425082f105ee003c00985550d9615fc456868f037206dc34482811cfa3a7c73b8e810d7e09a41a08cf919fa1b4467d4013801e041429680130a9e029c022857f000a080434a80cf0381004e007810505f6128417882f7094e08bc7c5801300da016402d93f500fa42cc2a886950d9e0acc237801e80db00047434021806614ac92a40138002004a00fcacb170e2dfc32b8b72801f0004007801380260012007c001001e004e0678e86801f041430b800101de01641e94001820a05040a1806d0002003c00980bb0042058c00f861704820d2c971801d00c6035a00fc105001e004c05d8001012200842aa81251ffe007c296806d0d9615fc456868f036e01dc025806300ea1c2406b93ef1e8a3ec40378701101a482410c934b1ded01d69718241078201d203bc005048e01da092c52d0b06184405388ad000a01de2dd92e307820902010c1050002003c00980bb012214b403680210c22153c05380450afe01dc0024021820a003c00980bb01223d8c00f8fff042e0082048c8c927de30fa010c105002602ec7ff801f000201b4048824125c64c1c002804b01ae018409d874b253a049401080231d5104ee8788f62824b3f94792409181760414000800f003e02447b180d3027502ee03680bb000a019406b834d001e204405d800500ca007c082800105e20bec116835d27ea01a400984a105ee4fbc0928f5f1e2e3ddc1c18f6b0d121a5436782bb1efa3d6c14b804c824b000400f8013069a003c40880bb000a01a4032810505e20bec116835d27de02442a9812527ea012c25084a7027605ac3458469252505ae0b58383113a3f820b5cf2d07f63ee209dc00500961a249828182824b3b5444e8ef281770314082834d001e204400082fb05e208b41ae800126a20d340078811003e4fd417882fb045a004c08292e309420bdc06988a911f2148c8f186cf057602ec1bf8edd1e423fa41eb80e98536321a05dcf29203a0a6c026c6c31925004e00f800f020a000417d814105e2050c05d86170122004c1a68811267e08b420c93f5120232b400e804b00d2034c17882fb045a4fd447f890300e61c0437f85ed0e2217fc25584a10932129c7638f771dea10b479b4013820a000400780bb01224fbc30b801f0a5a3f2c0268005002a004c02580730e021bfc8f285ed01d2018c7b190f11ffe160c2a785e70bd2049410685bb043e0642074c4a1093212ac25381050002003c05d93ef1f96013475c801f0122001402580730e02482485f8f470e0a1dfc37f85ed0a5a03a47ff81eb1ec615540d9936b0e8a097c14582c905823ec2026c10502860f0406380a91dc20804026813b1e8902ee00f800f0002041415482ab1fda02ec13c8f45004a05ac7ff860106be0d6c7e5435f82c604140a0814306960f1400e80a90096018c0ed80731dc21c0c10c845282d70aac0828001055202ec13c8f450aaa058c007852d0b0618441ad8fcb06960f1428a816b0b750d6e3cb813a8177007c1558fed0552003c08280010a5a050c7b1805106be05840b48375040202ec0de80a9004e3ec41cd80730e021bfc8f285ed06b643c403c85271ffe401c80185830c22153c313860f068225fc28a435f85563d8c028801f055204140008f45004a01cc37f85ed21e23ffc2c186110a9e031417d82f124a50aae15480c5069a003c40882ab00a2013476a42ab85e20d34007881105f608b400f814302820d7c00e8161048e0aa4000810525ca154c96582aa86bf0aa4000810525ca0d340078811003e0bec1788143009601a4032822d06ba4fd41558375040206f4054839b06be009c03987010dfe47942f687f906b6)) (q (ReplayFast.packedGroup 6 0x144400d825c9d63135c26d8e289453135c5144b7d84960afc5be4eaf8e422fba756c2bf1af5026618e80989d5747445f747738ee6165a754c4810cea1a7a565cacb13f93a9e26392ae85c30b7c12482e096f303b45bc428d851a0892751c25705693a7e23e92aa9d370c8c1948d7c9d2f120c09c4e938db23862745c721028939a62648e8a8387070c73481c69d1f136472a4bb58c962ed2745c5b31d07192435b46bd89921af435d85a10b664a1a740c5530a2939c617282b48baf192c73842678c961ada131c6d91a6907c61338263250a07c2130c30d04c107ae9ca85d703d539f62418438836f06dc09d4e798fea311a0dbc2f5036d39de15f8d7c9ce7095c0db4e7189061a82736c6d9158539ae38f87230e3a1db49ce42618e3e1c9438e875304c139a601c93c085c30acc0c5822484c30b7c13081f083bb07741704e678c621a62732c1a1045932b612b8300994f081401fc03f187f14cc0c34c3984b230ce3208804884319d4088844308422042617c65d0d3d30b635986310d3530ae07693a29803193c320841897e3193c3504bef861e12f40768146878b0cb41e24bb78e3a072c1044bb589061a6a5c6c5510d012e2e023932096ff1c8c3b6826e8543040c26c82a126f205425bec343239a09c25bdc76d0e5d2de68ee827296ef193c28a480b89860c5c40580ba8c7b0824102803f266918e61a8834b087100f601f803d04fd13b631e84ed0c712dc618381f28833178c20c4b6d8ab6179a5b3c30703ed07d62c581f496cb0a0c021828096c7242435c49c389be0cd40a8477b866a1dea2e4ca0113ee17244e14b5f8b26385256dc32306852b3e299852f050922a62b888a8959725ec36a8a00949b05940b1822e946f4de414e4a2b833608c2514c6610d89068e12886510c86068a512c6ad24d527ce18d938a935b1314908470584a20ce4382494d935a26c400e492186724e6248fc27f0a7a0a0a48ccc630daa319248ac1cd11ad244e25f858d0d65244639982e092130a0429c851e920f109424583a89203070c0e4805d23e923fe0c582b291f314e48ec48f7839a07c2477c47d2371236e33782b491af172c25348cf8afa1882466c5d703e101b639687310dde1d6c036480b8e52202a465c13d0e4d22b62ee86c88e9717643a548ab892210ea454c55f0d311fae201816b89b205aa3b9c7730fd52276086938680830db48618041040521b618b91be9067103433386430a45205e2e48da690231204235480d84a20ac2405c81f0d6515ce2b98514900f0bd410447fd85ea080a033c48100cd1fee07281388fdf094433782b2806b062c01a47df82fe03a23ebd377274a1b223eac05d03551f4e9bc82a68fa307240e1876780ba20b2255c33b0955019e9d283b9034a019c23546cf84a21b3c8e186ab0ecd1ec693c863a8f3f03fc0a8479d86361c523cbc309060e29023bfc5af01dd1d9e12891c3066e1ab40d1474b8b3a4d1a3a2c65301f60a123a0c5570d011ce60b88206895717942f184aa8e6f19bc94586ba8e57171c2e245c3850a0a0c29c82ed0b8616fa0bcc65102f20a1238cc5b1040d1c5e22a855f045d1c562d686bc8e27124c25183ce8e2315f430c470b82ce13c2384c1d10676178404884550abe475a382c66f0e0703fc15a46ff89224dfa374c6ad03aa0c02367c31902fe1944140467d8dbe2afa33cc12b050919ce0bf86510509195e39586b28c57050412991c08c134edc2ebc7530e4916f603381a88b73160c10245998f1e46d43fa8e308adf13ec97b4569811e02ea230c2f505ce0bec230456581e20072293c4bb0d65148e12a862e8a3f0a0414180430309144e4f989f70a29143e2c78c3c8a13095432192368a0312fc2618a9c89e719b495444f184a60072277c6df17b913ae328869889570c648e091d504aa1452253c7f506624e6a237c5e10c3d101633e840488ab08bc22a823288c34754925830088b70c9c1918b0c88a70c94229445580c606aa01ad3790069114e1918c8c889f040c0a64441860247540ea8514885f05fc103442da36e0d0a211c62b0a2910662f28514880b19e428a43fb83aa4d1a1fcc4d902a50f56193815287a7178430c43c582060f0626c8150877f03ec21f43bb82f207221d9c36b0c31068e28a839903460aca1ccc6690ce614521bbc17103910dc60e8820486d7176c2ef851486bf0cb48ed435d80aa13ca1adc3132799053e266814e85ef0f9c9e1402380463f92160c055257d0aae1a4840485530c4c0f541078906041a077c31b01dd02ee18b80ba854b0e0c9624031806210ba151c315272509ee299936a809314e40244279869a2042123c04726350906023880a843f0cec2f2819b23ad07ae26093d4838b130488193d4837b0edc9718202836f065c94141838cd219cc9e7416b889e0542003c0890052001a0a7c473239104ee19b90e2824b0e4425c848e820f124424d81058ca64dea077c64d0d71022e117823301164c92074c31923560a0205dc4c3029102e62d88208814f19b434d40998b721af2048c33b0bc21b2203ec4dd0d7e1b1c19085c725d2054a03bc66b25b901d61918239039a0d0c170806d851a088a024c03f04020622022c53502ad00d615282db054500be26e91ff029d007e01e92d526d1004e0a081430389003e2f3866d1051000608282fb05e20004007801f01de) (q (ReplayFast.packedGroup 6 0x200e2a886830d16145c27e85330aee14c42bd801f145e14b45ce8bd100de181c83244ed900613b423a82c5171e1b643368b9501de2f9a5c7cb8f01de2f62037c38317ae3ba403785f5229e003c8ab4ee9a2ee17d4007918697af43cc2fa800f21f101be012826902de42c439f828b253a01bc303912e80df4bf45eb805100dd2f5e2fa800f22352f465e8838322ea455487b918306f2009486a90b105160a4c97e911897a341b4849905b20f6106c134803309da49e40b74b9d97a22e7483686d10dbe2ecc841866f06f22e5c97e9055052641825cec3831fee43dc8c186df004a2e74162921502dd2f465e883830da21b7c3588bb322ee19b49494bd18da21b7c3588bb30cda20a48434bc986aa109a5e1d06325da44aa5ddc3f31dd12e4e8ae914f070641aa5b5c0d1213528be2bd8ba3003e15ec3718bb8803f15ec2bb8bbb17261a0c345853316d60a1407286890aee14b4298857b003e402c32e8baf178628bc36a8be510da19b438f8bc917ae1efc26a919e978711d45eb866d20292e4e29985770af62dac3a28bd096d715dc2bd8b930aee15ec5dd8b6b20392e765e182690d6243da5b5c6890d0614c421f868b0aee14b42bd801f20162ebc8089017173a0afc5b586b122aa0e0c093906ca02f15ec2bb8baf0d1214b4298801f202e402a808c57b0aee2ebc34485310a5a007c8059011057e405c5ce50118a621a2c3419010a03b1a24341868b0aee14b4298857b003e402c5d78bd10c6e405c5ce82bf2023456434486830d1614b42bb85310af6007c8058b6b0706404280bc66f202b1b545f250118d061a2c2a89163263a41c27fbd15917871ac48aa4b6b9fee459200fc0ef04ce39cc7348bbb145e2e4c5e88b6b17862f7423c80ed012e0d5485d801f213d34e636d8d389d573aac1a1500b8aee15ec5f15007a0da17d48375003a21a17d48874fff8946125421c4ffb898a10e27fbc6b122d13fc693c84ec9fdb1eb427345d58a9217527f4c86d258e05427f2c251058e4d027f0c5ad04cd3f7619d86c89fb3154c9494fd58b424d1a7e8c0b725d1235e05b88d69ed70c3c0a34f0fa27a0e1489747ef85921fba758c3091ed539ce18e8f0e889f0cb42274a4d859639ca280c4d11d61104625a850084b7096c20842fb85f600042c582e9041101d63ae807481172934045478b865e1e2a3d7c3350f5d3f2e2589314901315d440441c5862607127e1c08527a13efe1978c808fbf14bc3ef4fb98cea119279dd07706fa423a79bcf37214e42bc10b90aa9e6f3cec79b91129f6b0c4c0a44fb182224bea7d6c2510256047c1418fa985c60ad27b5c3131ed53e9e7d18de908e6378a7d1c47708f239027cfcf97132a11cc4c84f9b890247aa3a2c2d50e893e5e23b847913a13e461548c0e84a703c41294b5189a2134c2668b509f17158428a4f879b6a11cc6de4f81969e11cc5a442af855e11927becf5b20fd3dde18981469ee7364c23c8db69ebf05847af4a95896a12dc54a4f6f85ea094422a4f6b862e309a7b3c38522f13d8e18481489eb73d6c8c74f5f82ca08127adc38522e13d5e25984b11965103e1b383ca84a7103c12947f1876e0d943f8853b05093d56297853305012a6e25b84b309622a6a7a9c4c9078d0db62d385ad06d93d160b08f449ea3028c00e425384a64cc2784c4fb1e113d3e25a84b709662a827a6c2ed1009110618c84409e971edc2124ab3896a12dc2588ab29e8f352c1e28dbc9e8b058c0e045658e420aa229bc53706c900de01b85649e870c24183830b148920368f9815080c70a4c858406180c2018c4064f41993a0f146404f3f896a12cc6cf44f1a3aa13c41804f3b843208548914f37844245120dac17103690a7e191829e9e6713342254f2f859e021c2ba819e9e5b2fbc794d2c707890536198813f02992dde3208b7684cf131c1334e6b86520c9c5ab41eb812e16440f54775827a03b47358bee843703b45bf8bee829b46d43ba871d029a086c14e4f2584963b82790c10d03420ada759c52d0a6a1a620cfc19f038d18a675986289e3714b48ec4373859a065c1b9813a9e2f1b7c6314f158dbe2d52789cb9b17220afc5d64ead9d5a34ca0bcc2d302f13c460e68784855b1b7c4bd40e1855a0382211d1cb084612b2787c5b504bb192435c40e181c218b412e4f0b84960a8619682a09e070c3c25e916c9e0304f409f8a1c9dff131c21c4e73821239ca130c653268107c609e826103e2052a514c32f14512de63188b789df7092c5bc4ef9860a09ca5afcb5f056d3bde15f8d649deb056c22f818e9de731e415f8c8c9ddb199c7764ef18cce19c49c24eed8ce24f3a107c20f05393ba61aa91509dcb157492d4ee1839a0c343774edd86221aca480c4fb0a722402282c50525612d7e08f869e84cb1d44377826503e523fe39687310dde1d6c12488ff0445143e2878e1718c6164472e450f96be16342874b5f96be318276cc3c517a93b566bc83c51ca118a631484189da72fbc72344f7863a13da216c2bf08593b3e18e830089df13bc5d64ecd82ea081a765c6df19b915ce2bc85729d930b5c2be81c69d8f080c2c185390b752de61878b7917dd3b162d185b508093a7e3368e9e8cfb19f45604ec1857e0d0a615c30f17de47746154ebf8b5e3aee31e86b89d7309641594271849609c275ac6d516a91046208862e9d67) (ReplayFast.packedGroup 6 0x12ae7f7837d1f9d11ee01c82fd05d60be429f8369254e0a0c0c49303014a082401d82eb05f20a0c17982b31f663e3c7b290091e0a40147f7829504d6183467544599fea0e1c06a8fee8323064423184590be9118e7fa83811f9d116601c82fd05d6125c25284fb1fea0e041c38fcf1fde045c1b3803b26c210f410486530311064617e82f31f663e3c7b284590aae08bc80082171f1e3ecc17582f90d0a401408b83411e0a0a0c0c844598bea3f3c1be8fef0c160d0406592f31dc506360df818d1ff106461358c6e831b06fc7ce81b11ee206ec0c8818d01923dc47e08f3105260be417982b105fa08b423180d508b1118e35686a90cc506460df81b11ee206ec7e086ad05fa0bcc35482f906f240ec15982950322032411680d50cc611668098eef206a0b061eb8c86832306fc7ce81b11ee2063610b8215206a1e6c7774079837606c40df82f305f213b42f681911f823dc47ce84591e623fe403c92f120760acc255874280f306440df84ed0bda06ec7e081b11ee23e7422c8f310d561aa423d8eef042a0154160818d00f215041458463207511ee0df81b1037606447ce84e9069a13b42f68fc11ee21ab417e84a905fe127c179849702c21e6c117903501aa152c10b818f08f60a54772903a88f740d47ed90231f3a125c25285390a7a40c481c8439083617dc30d8ccc88b31ab4354805724ae0a4c8788541031a181481a419189da17b40dd81b10d5a1aa42b5845908f6151c852853103223c7c76880590a8a3cf4793855d0511151624f84a50cba0a54234818f1e4e085c4118f388a6342942a385311e3e3b442a28f3d052a063c79382170f363ce22a2d2f11e4d14c62a386ad0d52064602b9257254a06448788fc51f8e0834303447b83623d9422c81b11e3206ec7ae82f905e60ac4276856b24561fb43e492d905fa11ec2ae85591efe08bc7bc829719060864387447b8a8a017c1a686ad0d5605842fa85151ec214f47bd847b1efe0a5c311853088f71aac354868125e211ea2a2c34d0d5a1aac35481610a8215142fa85151efe3d8429e868125e23dec23dc4451eda106c23d446388c61a0222cc45906f206c40dd84ed0ad617b439e80c90e191cf60d88f648e1f032476b4459836206ec276856b0bda11640648f650e1b429477146e99bda376c1f38dd28cc715642f74459837e06ec22c869e8ad717b417982f91eb23e142a3856b05663eac14a8079031e01547c78edb0d521e6c6ab8fa50ba635422b5c5ed1f0a1e0478e83791f1d13b60d881bf0fce13b47ce8f590a8e15b42b592b30a3a3e847c485f500763e542fd8f8f0ab23e92276c7e70f3206fc91584ed1ff100c635686ab02c217d428a8fdb0a7a00c481c46078aae17ba2fac6ad0d5605841a5853f0a2913b60df81b11ee206ec35682fd09520bfc24f82f3092e12940b0834d09d23f6c276903b1dca4bc429e9023087240e420d925d005a3b0c061822d1dde085465444ed837e06c40dd84e91fb60d141a68f711f821ab435582f30d520be40b0865d0a9a0a5415984ab0a2a145c29c853d206240e431184ed206a17d4302c20d0bdd17d67b882950a9a017c0c787490f9e14c69ae866289db085c2c08ef489573dc414a82fd05e6156425544e9869a3dc47e086ad05fa12a435582ff093e0bcc24b82f902c214fc772851520760acc2ac8295095708bc81a821719050b162a38f6484d3147428d8fe6804346ec010414d864e0c141258343029a1e3a0b6c0b71229026e35484aa80df0c648e086e90bd1018e01581e70136018c38784e90e7e4c9a031c2c101361c343a3401f9146229415f889e801f0b142a8857b00de1a24341868b0a6614b4298801f145e2e74134877d241205b488586750faa19b41bc8ee9200615ec00f806f0d121a0c34585330a5a14c45178b9d04d21df4904816d221619d43368ee9058a15443ea83790aee13f47fb80630bfe13b4007916a89db0a4c873880322490b162a8857b00de1a24341868b0a6614b4298801f145e2e74134877d241205b488586750faa19b41bc857709fa3fc42fa416d858a18143038bc3171e05b489842c5a2ea458487f8803233109a629685330d161a0c5eb84ed22c243fc8cc913f068209a416244ed97ae2e740378a2f003e15ec298852d0a661a2c34186890c0a181c5e18b8f226243a489b86b104d205b4276873c82db43a40b68b6a971f43ac5c79140a007455486a8293223117d62fa8607001e44d27fbcff721a2438440190c49fef181c7fb8bc29fe317d43038bc31dd23fc41498ff7a19643045c7c6b1171d3fc600791169dd32e5c36c8ba080c72f0c877914b21924454019806297af154498e806e973b01bc97686890a5a007c5e89190900700cc9a5406f803e14c4296868900de200c8c086072265200e34485510d1613f42bb852d003e01bc401857b0a661a0c5ce910d21224684012919106f24374858828b05264bf48904b9d8d12007c0378b9d0c0e41a25cec6890aa21a2c27e85770a5a007c03788030af614cc3418b9d17a3181c89d4b9d804e0de400790030bea437c8d290b105160a4c97e9122900745942fa9167001e4572037ca2f003e15ec298852d0aee14cc27e85170d161a0c2a88b9d17a201bc4018bd71dd22e3c803800f20d53ba682b85f5001e41725ebd0870bea003c84b4b8f8066106c1348ff12695)))) (q (q (ReplayFast.packedGroup 6 0x3f8c08b87e70bda064c145876100623c8c14d8fea822f159c2fe8f8880e70d3435686ab02c214f4349847b0a2a0da47d78f61088e15041ae85f91fc50196003834d004e1ab425482ff093e0bcc24b82f902c2145c28c847b1dca063c0328fd704d20da434982b31f5e3e2414a8341172d01960138b8b06ce194c22c4055800e01c40138e951d0a2e2c1b380550a36194c750405582c2001c742853f0bea156474e849f069a125c35684a905fe3b9475280711d2a01540168e8c80ab0d9c20985f50a82009c5c5825f070e17ec74884311d42188c31d880127c100b60138437048d001e1a686ad05fa12a435582ff093e0bcc24b86a905f205841a280070a3a0e14016847b1dca14542a0855900aa012c034806500be0dbc73a82bb046e39bc73d8ea51d3a0a6c110815b1916321c64981950b9a197c22f4055800e0e140b0802d08f60e041be80551cf61aac356834d0a2a156424f849709520bfc7728ea51d22009c17982f90ec239d415d829b1d3a39ec17e82f3045e01cc73f405582c21aac356834d0a2a15642a0847b004e0bf425482f9094a00e40c281db00aa048c096813701c600749c0808d019647147b48f2b1e0e3edc22282c280ab403c81580cb1dd63e647b685fd00aa0a4201bc12d026e0a0a016c00707020e1429e853909f614741a282f305f20a24986804b00d201ac02f8e751cf63a4474c8ea11cde151c2238e9d0b0208840168ea50d1a0ac4018402d82b6188c14d84f925760652003c071005a3a5402f930d004e01c40168e9500be00e41a6816108f6061c7b8800720260dec0999022800f056c12f834505fa12a417c84a5019603447778ec3011a015400e803701b2038c786800702461074811407182c214cc1bc402d8706009c17e82f3204600b4346903b0ec23cc403892fd1ee20a6c22390351f3a08bc039c21716e501c634682f305f24ab415d402d8ec23f0401382f305f23cc40168f7105620a4c018903b0a9a06c43538027173e1f94241825f17324cd431b903880631aac354855d022d00b697e87f70e35009e03892ad004e01c40d9802d1d123fe41c5838d070a3fbc7fa81af1f9d009e21992c90062009c03881b30ada3fe2018c02700e23e3c0d98ff90d5a1aa42f885fd16da4002013c16100e211ec29c8561086606cc0138f9d1f42225c35686a90be217cc2f38fa4804f0584038847b0a72158421986ad0d52151403881b30866058423d85390a7a13b42b08531069a009c81c8f31009e01cc38091e500620a94786812b204514c635686a90e8614c42a2c8970be2180c2fe85e7207d14c601390392046310492e44ed89da10cc03881b302c23f3c7ed8f8908f614e47ef8603112d13b6219807103661ab43558161069614fc939847b20023fe446f8f8e88f71ab4355834d1f1510ce038802d255a3a220d7c071035e0bac17c8367086210cc141847a89d318342fd8fa488c73e5485290f108c511ee21b824088c740647f7879b1dcd10de02382fd05d610da22cc5190a36410c1de901a888f1ab417e82f30d5215643cd822d0bdd10de9b293ef041101c616b8070840317fc14841bb83b617d40288f9d0ab240d40dd8ec3040240c42fb8290837717d42ac903503b601447ce82fd05d6023c1048291077a18048094071805a071c2ba81610a660de40dd802d0d5a1aac17986a70d520be42fa85151eca01c402686890566402414a843680e301c47c7443792be25842be86d112b50de635686ab069a3a021b4c6ad09520bfc24f84971fd63f3c1a68ee486bb4a8c93d42c58aa6071a0ddcfb30d5a1aac0b0834d03763f042998e80837700b42b181c6836300240218f0d0dd60b0a0c7cf691ec20ef47ba418d9fea3f5c81585590be9045e22b86808107146477e407985e60be415881171f6501367fa8fcf07063a22016c1b1037601e40c6804d005a449c041405780ae3f5c1be900e8107020c17c82f305620bf4355849f0d52129423386810aae08bc7d98f8f1eca3c9c8008ff50526085c64584771919045e17e82f3045e3e3c7b28f2720020a4c10b83411901020e9788117058a063a016c04d031a01e40dd81b1037e00b41628083022e063e7d98f8f1eca3c9c7e787810a3a4ce208bc367254e10cc7d98f651e4e401495c8f0481070b142318ff506ce3ecc7b28f272012111c1618f05086e1a72016c04d093e1294016808280af0e041c38fd2805b01340c68079037606c406a805f069a00e435682fd09520bcc35482f9094a058406780c9045a023400e80d901c6045c0168663031d00b61a2837d1e563da47db8ebd1dce015c3c0815b005a0224884418f9ec23adc7e98edf1fc602241ae41178a7e1e0a026c1170ec2013403c811706f20d340c681bb036206fc35686ab02c21a7429e85150a8215641b4845907023e6481585fd031d116617e82f3045e0be41598feb1ec23ebc7c48fe3052a17f410b8c8e86d317c40c78381070e03547e9418f9eda3e647de902d20563f5c14a82170a3a4a8c0c7404d85f20bcc0d881bb022e0de415982fd0d5217d42ac822f06d23db47cc8fbd205a40ac14a821700990da60d881170bea156403c80390a7e0da423681bb06f206340df838701aa064617e82f3045e0be4159901f1f2a3da47db9019052a17f410b8c8f253648640c44117831a01e40dd81b10322045c22c847b01aa) (ReplayFast.packedGroup 6 0x282208bc34d069625ec065c341225d02e61a5834d009a017c27f850700f20b5c2bf40838dc611dc07a407980f20d341a5804d00be15f446188bb0da611dc46380e3116901e61a5834d009a017c032857d116611e445d405f9eb60e341c19172809b056c02f8065069a013402c84ff00220d4409780830c2e15f403c80ef030e1a44341905720d6119424891e7063a420c83381e9278d020e1a6834b019501e602f8065025e013402c834d06a2185c2be80ef0d6e124423280790d1641ac789847911650196325818e80bf013402c834d00be019450080e320fe0d341a580830c2a032a041c9e5069a006c00a85c5110a255c089810320a5019602f89fd009a01640ad834d069641cc1c090810c2e185484190850d621b0c84386832111017e02f834d0da61b844c380e312ea11dc83f405f91860d34026815b08ee11e42be82d70d4241ac34f805f13ba27b43298fb11282257c15f898280bf1b84369805e80b30164041405f930e19b44ba404d869a41fc02f834b069a01342868507069e0d4405c8065022e192c264812f095a138409685e708f21724842411780ca0d341a5805f022e0e04840868306a206440c98479032a27a44ec846b022a47b20cac6d70dba283407189ec8327143428384ff069a14441a8851313ca27f423286d109c228020c8c50d0a0e13fc28884770a260ab44fe406587fe016202fc50d0a0e13fc1a6851100ca11140ad8477025e144c02f818f136216ec4fe858d2105063e1a583511dfd063636b89868303006c00880fd13e613241ff406580ca056e1a6907e825b27644ea86d713c1019628684ff069a0d2c1a88065025e017c21c84c70b7604b4841406589fe0d34843850d06960d440ad805f0872124426380650b76420c3588a0513fa1b5c506415b822e106c4ec89d50dc625c2097cf9713ca11d44ea412d935627a42c689ec822f0d2c1a6907281eb25fc4ba86d7130e038e2708064819741cc064c381210102e61a6834b11923a1a041c34d20fe0d341a5808306fe45c2041c34d231101e61a683511f7101c644787f51239016602c834d069601c2031c0cf0192428403190ac80e70e1483e4071a0e60dec83e405987060162032c34d06a204ba02fc4c50c71016e3dc842680b30d341a5838922dd015e30b8206809713ec28185be807f101c455935480773c3c833403787ea0fbc6e6403187e20fdc1f58dfc804f19c42324007800e009c35386a9177a2efc36a8ba2805b4a3c5d98bad0da62ec2003c031006e0edc003802d004e14cc026868920121ab435586a70d5205847448fcf06fe3fbc01c90010d8600ec2aa85150d1e015450690050d623ff201dc031006e0edc003802d004e14cc026868920123a247e7837f1fde00e480086c31eca400417e82f30d5208bc9778f8e8073153c3a74037805a00c4003803906ce013401385330d1e1a5435686ab05d60be40b0811f02560a0c61f803f002200dc28a86cb0a9e01e201cc0270952125c01d803907920dd41e34039807200b401380430a6606140528007007200b40138043187e03d4299818503b60bf42548161006e15fc36585070a9e3d94066808d003a012c80082011f1d00ee01c802d004e4d5c9a985f5260e154434d4037804e12a424b8037048e0f2430b83ce807300b40188007004e125c2528039171643ec026403985d6125c17c84a50ca610f434a8282806f0bf417580b8805b00b40038ff8805b001c01892611d123fbc1c2802d1f9d00c601b8059000e035402d805d002a1ab417e86ab05e60be40b0822d007200c42558fef1dc63d947938f8f1ff2085429986890a2a0aec804854f05360b04800403981aa00dc0038027048e0edc17982fd00b2017411682eb0d524c0c2f58fef1dc63d947c7900107ae180410a8cc4806f00e40038027007613fc01b818680ab185c2bf40378696035417582f9006212ac01b868f1ff100ee01382fd09520bac17c803b00ae017c02a80651715017e00384a905fa00ec02b81330061015e06880cb011900ee01c82f9094a058400e803b01aa01560138007092e12940188b8b020a0d9a018cfcf1fea0dec7f740078062015401c805f069a0bf42548161000e0344065808d003a015c12991c480af009c17e82eb0302061c29c82088077048c09680e2800f001c0188055007601c4099805680e3001c01880550076009c01c8071069a1ab417e84a905fe0bac24f82f3092e0be42528161048e14fc5c585f508da0edc23d8ee50ab203ec98191d700ca10f491f8191070e13a47cc818d1eda085c5c14065a54e00da01dc02700e20bf417582f302c23f6c123853f0bea0edc23d8559014a4c0c7b890351f3a08bc10482170076404c3008b828063001c03880311fb601c40b0853f08f63dc401381bb048d00c6003838b071a01941a680270d5a12a417f849f092e058401882470a7e2e2c2fa83b706ce076c23d8ee504be15042ac839b082601cc041902b20a210c482686230c761ffc2f692a50ec23ce2041c5f50a82482c02883b70736009c12381db0fd21f9c3f985ed010616042f985968107118c24f834d02c2125c35684a905fe14fc77283bd0016409c95287611e6901ce0c78f790b0217cc3b980828063009c7eb80731fce00c47b092fd00d61c6c1459317088a115c7f18feb0a86045c31192648063062c2a38051088e)) (q (ReplayFast.packedGroup 6 0x238431880508107038c038801b01f60c2405c8f9f018e133c1f584e70fb21f6c3908083135627441548bef11ce1dfc49a40838f52008409e801b010626a41c882a907b223942e380510b5e1a3c30c40838f7e46d4201844b0cba02440418243869a0d2c1c883551f9a1e2205ccf9f018e26544c68991131213341f384e70fb61c840a48bef01721dfc495407181c603ec1218f9f00e1090e24180210dc2267a038c0e31566090c4f689cb13ba267c266840307d6139c3ec91b50f7e112c32e809100e1090e37080fa81c7120407141bb8f4e1f720adc33b02b506e62b287da81f703ec241805881f72594010896508e212040c780fb03720ff4121834d069625b40dd896912e225d443c839106aa100c09f8fcd1f961e1c32e87ab0d92094e2e383d884870ce419d896d12d225d443c894b11fa08de1c880b706bd085647a87f5129d06e60dc887884031be43ee84e6837301640dd81b912da133c07d8471090225d416a84e70fb2047c8da8127078a252a0f3c7d9236a0f120ddc4b50966260c00d8968837303ec0dc801b037625a20dfc1810fe906ee1a6834b00b2120c4b8896506aa45ba0dcc059130624a407d84ff069a144424189710cb618dc8c6418f899e134c43f4181a3e6139a07dc96d07d62592068c7f5072202dc1f392e8818f12dc259884c80f3194c24183be80a30c742d786b8809b0c7498c401b87fa1324028401580f203ec00d801500220064063893906361dfc32c885b0e2a23ac4ea84bd129a25ec15487bd0099031e0688079031e192c4ea848113ca100c238863104be031c42d80fd030206c65f787bd0851063e03c81b113aa120c0c741b180f2216c18780c704be03f40c081470e461ee44bd804d80f203ec063834f06962664026847109022794201842706aa26c42d683fd1ea501e603c88ba81eb03d48af407981f606c42be897b13fa0d341a58079026600ec4cc41b193fa25ec07d80c7069a0d2c2be8341010e0b5c03c812b133203d485b41af847206560e68193816e129a07dc0fb10b506361f4938c83030d2c1a884c1097a26c44ea848323d903ee0c689f712f61b6450086df13fa064c07e864d063603ec39b895681fb006c008834b06a203f432584c71cf903ee4bd89f70dbe27f40c980fb00360054008834b003219644f989d5099225341ff8bbb133103ee4fb834d00360054008801906820afc49c80fb13e613244cc8181129a0fcc89c419393ee25ec36c8a010dbe27f40c9819512ae22ec15f89390c9a0c6c07789f3050a124426481710b8506564bd89f70dbe27f436c8a0103260cfc28685070cde488c9458921110a2ed44f984cb0bd2275449c8bef0e3e22ec8da879f2761064e063834d216906460a892c717dd063616b88ba82b717841194131899227ca063c0d101ca0d3408f8133026a216c4428481090627944cc89d501da24e4063813112ae040c867413184a2049c565812d8c9a046e18d8282818f25ec286850709fe144406389fd0dbe0d04289811b1175049e128833911b5046e1a6834b0afa00ea063c64d06360a14141825112ae22ec1e281710e5a23ac39082a9018e27ca07ad06b070a453a068c0211331031e26489b081870b4c0b88284817321244c4809711b1020e43e87f5121501e601086e11331018e19c87ee80b300844b240558e520492028c34f06964ed201fc021133500ce3698982804300840268033069a0d2c08d812712f611dc23c8975007e25c2026c051006601341a6837b00aa456c1a09138809b0d341a5804d00ab04c4010404d81960d341a5914e807325a41aa8970806700841a68033007244740dc918f069601348b84039869a0d2c8b8803921fa008402891892276033c03183a32141014606a802080730d341a59171006600840df8038806713fc1a680110066061c05c82d522ba0d044534039809a463a019c34d227613fc283834d00a2463c2bf90fd004200e48c4803303ce07a4850919101861844856919307ae22c2019c5f1069a43f41a591710a5600cc28380151132495439d8765048608340d4911d042e08548c990ad0c22030c103403989fe141c1a68051231e15fc87e834b22e20084068805507fa4284103919103ce00e2028c34d069645c4010804d86fa03548c44039874e2372010c50709fe0d341a58059009a017c03c80830072015407a8051025a141c1a68015232200840f481ab0352226419b81d10466031c103405180b20d2c1a6804d00be13fc283808300aa00440c380ef118622ec37088a680430d341a59171223a46448c9805103d20084878408386960d34026805f0afa020a096c079069a43f207ac07901730d3489d408385ae020c02c815b0dc61b7409680f51306038c0c68117003600540898879020602e20c6c50d0a0e13fc008866f24464a2c1ff85e913e602640cb81890381056e041850700f201641f1850d12fe1b6c3708a09140a038c03289e913b2133425884e70fb246d40ad895b0cde488c2f480cd06e5056e1e28888825f04b44bf86db141104b6371818c822f252c371895a817301e41a690d8810713fc283850d0a22144c04180b9059a0b4c4bd895712721b6436f8a0113fa038c03289e513aa216c7968884817301e41a6915c81070d3403c913b068225ea03cc04d06960d3405c8b9300f20e0c08b8477010603d44f486db01c6) (q (ReplayFast.packedGroup 6 0x12fc1c8848e8a5f14bc29686b68283050409182fa83432e2c1e5414b81ca052a009c33703a208b40d086a7063a004c09181411959004e18e86a7066e074417d921d0025151e16a812c88c3120c2e282cf0cde17642ee82c70d350e66230834f8c960d3a1bec3050a8d068e16481a2869711cc1a5401b800e0e6200ac015003501ce1be807282db08ec0b6454d800e4c8a2a5c6111e350446167811088f7131c23d41278592049a14dc2ef05350fee2d283fa85c30c4c3ba4265861a09920f8c31303e101b6195806c80eb1e4c03a42db85b60b820b3c1670c51151e1918b7c83470cdc0d1454589ae1e2a2a1c13f0f5d15061768f6e8a6704d47d645318a5a2402149c2c90525041624181048a5714b43ef426185aa098217ec2cf1d510a6e17e829a8a3b13841eb86be89f30964317416382ce058c27c44a9863a12a228dc0a50e3114663538ece8a2f0cec1804515864e10b41e24513857e092c77c44a98b5e3d7a0b2c16302ca12a2288c2bf038905860b3816125fd143636d88c48a0f184c1184421859e108227fc3090982051a254c33b095113e616782b289e3100c0d844ef8b8e064a276c13d0f1e1e4438e872103c63ed2274c239068512ae38f82a88953178411744a78e4e4612252c24b039a232a24fc2d7010e3d1224bc661054112561258c2a888703fc4e141118222110a23dc64b11dd107e377841e88db138474f446389a6137c26e8e3488c319ac332818f04cd117e15f8f0a88b3166c22c86cd092212748f382e70b11116617182ef23ce12542c444578512488a223c2bf1df511061f49348810b02140b981c0886f08cc0ab822c886701e41db874488631a8c25d8786883b35243708d78874f0e9c38f441983b23f52209c66b0bca3f72202c4b906aa0ec21ebc67b0cee02a21dfc2651db9004e0e891ef045a474c0098202877b06ec1d443b389c21b1a1d3d1b50fe90e8e7e887f4836312f407681b0873307f40ff830086f31aec24884990d7e475403b43758cea0444408436f86de0dd45d786dd17610dd637186e117c50dbe2778bde86d70c6c3268b6286d30c7427b8e7323ce168c054435d8a9e44021a8c5830ab202a21a7cea704ce0b9417192370d9217740c7434d8cde48921a5c403099a113219fc109021a00ca17cc4d3101a139a008c01108810bce008870a85d7004427842c780222dda161c0111d890b060088eec8577004477842b180221af20d1c01103450ab60088418854b0044600409b8022026a14dc01108c10a4e00886ce85130044202408b8022022a03bc01100ed060e008818282af00440ab404580220112142c0112709090e008836a842b00441d941ed80220e620f5c01123e1063e008912c825f00449e7412380224e02090c0111011038e00892728153004428a401d80220072032c4e10cda1b1a02ec05d0246021c93382b5034901860088f450ae500fe9568466807b3b843c8403980220cdc0e88251238618ac0a182fb007a00740308e64806f0bd4173827e8067004404f8f508027004429c8156800b004400980048063185c35c40218c4e3ae200dc031006e374a00ac39b07e20f9c01b8dda8023005401f801080330b1c9964011802a004436d89a30042120c00a89e10962006c4dc8065004211e41f8848109ce27c43ec89cd08060d341a583551f92090a008c01512ca2114010834d00220d2c00c803f0066006c097848312d200e4071877f11aa02a404b909c81c7259401f801b0042120c071401b825e006c019411786721b3207ec137024211aa07dc38b20e500e601c896481c7038c01980fd069a0d2c08b86db137221a44f080fb1289045e1a6834b108a25a44b8892901f70d5407690b881c7259436d89a2806700cc50686e1130d00ce36d8032818f0c4c0f6814881070c4c0f5406589a2134c4494059859a4ec201fc06500b2020c01f40b99fda2fba02cc0830dc60162041c0b9090611c40718135023e0a2404186e312e9020e032821501f611c426680b9018e038c2418065031e04d408f828907ee139c3ec91b50266143428383c50106214c4a983390cde1b2414285e8810711c406383f709ce1f6c3908065022e0ce43378127056a0b9414987370d1e0ffc041429390c62fbc4a04289818e01944f489d91336222442f89b5099a0fc427387d90fb646d439083c517de256c093893c84d3040c3f5421593361b8c4b2418f80ca1b74370897e817302e40c783ef07ee26320c7c06513360fac4e340b9890602e423880e3031e139c3ed8721042a274442b8bef126a25d4370813113d9085623884830172063c27387d9236a0194286850701f60f1413485e90b8a0852134c471090602e40c784e70fb246d43df87db0e4203ec1e282690cde0b3c14288530806113407f93b110710a16167866f08e2139c3ed87210fb21efc24182851166047c9d84285859e19bc238840317de0a1422680ff27622282142c2cf08e2049c07f844c84d3120c420895317de24944a586e10262257a07dc06511121b8c43c40b9896e12c44294083869a0d2c038d16f00e6462a032c0710106120c032408381c63e7c038801b018e0d341a5808310a2212442b8853109a133c1f5840307220d542738fcd1f9249fa041c0e31f3e01c400d80c701f60c2405c8083134a26fc4de83f106aa133420184e70fb61c843db82a9084a) (ReplayFast.packedGroup 6 0x1b2c30289cf0d1a24c438f89f3055213244d346cb80b21b2c4e78477131d1b2e02c84730d951a4e02c8693139e198c365c47913251a4e302830900b21a4c23b8473131d1a4e02c84cd0c0a12dc331868d0e3e1f640a482a909ce023c4d383e30e2a39a42d682e305ce1bfc3a580770d7d1a3602c8349236a1efc799865d0122220448687f51375198e02c860517de03b439187b90cc50ec602c86050692277c4f784730d2623c41d889b7099216b44f9868d0d6d1a4e302834900a21dfc346c6310362250a1d8c60500b212dc1a28347012e0aa439287230f4e1ee41d886630b1603b407789428b87016437186db0dc2181425b8345068e1a345058a07098e099c7f0804d0b1626dc47880970b860aa2346c0590dc618143468ea70732099c18e858b11da120c3498bb50aba01dc2d089c506b626ca349c39905ae22fa346c0590dc21b8c50189eb08ae25741fd893f0d1a01642668091111a246c4e4857909ca17d2346c65d08be22321fdc48305aa01e43a286530a7e1a6c3508077086615f42ec83fb048d170e2e187248c130164346823505c60cec31c8ea713ae22044868715137618244d346398c72280a346c9df1416281c2d9c26708fa007c2d3859b0aff19c433380a880b316cc4bc805913fe1a94302813d068a0d241a386d50db227ec4fa857f135e13043c4871f0f461ed4346893701de1dfc2c588e9012e0ec2346c60509821a4c474804d00a2131c318868d13a51a4e30284c1068a0d1c04b91850762274c31dc58b04cd15fe02c89ff12f21b644fa86d513f616cc3528605027a0d241a38fe1099216b44e989f30d6e12f449b86310f1215fa2d9c0590c7627fa2bfc7b50d1901664bc8883064e1a4c4f184d90b66274c2bf89fb0c0a1b2c4aa856d126e27045f7871f236a01640a846cb8d9615fc4fd869313c6220c26c85b313a618147968579126e11c4345c64d0d151b2e34989e3110613641a4865d0cde1a144aa4511847214422d9c57f13f60e644fa89791d4e0c74474823f05c6192c1729237098e27cc49b82670d26278c3028883064e14544aa866f0b8a27040b6890f0b660a944d78eb3057a071235ec3230a2116ce26386bb0d6e0b942d985a1050a108c40282a487c3171c05583e08d2b1ca45f746938cda138435f82e3067625e44878693110615fc4fd86bb099226bc35c86050afe27ec2c5856b11d201444fa89c107d217d2349c69313a618144bc845d12aa15fc4fd8631088e193449b46938cda138435f82e30afe3a9c4fd46918bb211622bfc883138225e4193860509861a8c09e8349068e13743c3857f0e5a01663fa890f067603fc11a89e30206255433780591171089e2e58331044d1a363028345069203b4215468b85aa1a6a302c60510b118368fe83e08c0b1814306885508ee211a342c103078a4914228465f8db6197a341c7f511f519ee4b9847312dd198e1a283490962109a32fc6d712f918ee26d89c08c0f171c303896a876b0ed41f0463989c227ec1a393af00ca272448d85eb0b8e223426780b707c247f40a94629868e133c1ec461b8bba0192302c60510b22154306c84f10861b8436d86e310c2219c42e84e1275e08d441e82e3106a1c54425860987ce17d2303c34707de0f62302c84310b2133441a86e10af2218441f86db10ce1b8c42e85c50cde171c2ee85e1109e4a2c41e8369035e20ea301c29704e517361a28349068e12c42e646018c623d2a100c34704020f622fec6e10db6282a2fdc3ef12d5046e164811a8bef07343af45e78692179a2fac3310b7d063e0c7801d06c610ea2b9c4d90ae517ce922844c8bdb187431f82148b93172443d45eb864a0c9c43845e78a3a4c3a2e6c7cb084d1726481898b0b7f02dc2df45c38f4e0ec22dfc34709ba47fc0a945978df20f622bfc13f06920d1c247873502a115e61a48573820611343e38735078915b618d864d0e6d15860ba85790391107e19486a5039a0c1c20f411b84a2046a295c1d1042a1c4431e451d868e0d243c3450d866e4eaa276cbfd0db62fb2074c57502e246cc29580e903aa190c05444a98b5e187224fc7b102dd007e00f85608733007c1cc4013803e004a0a0c01f0281118600f851c88af007c2304423803e115a19fc01f067d0d3e00f834e86a3007c1a843d7803e0f5a1b4c01f06d100e600f80388067007c01942c7803e108a161c01f058d0b0600f82c28577007c16042b1803e0aea156c01f0561068e00f81a2854b007c1564293803e0a92144c01f05250a1600f828880ef007c03b4183803e060a121c01f0509085600f824283db007c10a41eb803e07b20c7c01f03d5061600f818e825f007c0974123803e048a090c01f024102a600f80a8803b007c00e4165803606120b1c5d30329007e24f801e82c313b41a1401f914a20dc45b850d0dc622f400f833902c5007e0b084a9112a059444d8239061221ac193856d0e5a46d4390878f23620d0c07282bd003d15b60b2889b0fea22ba0b0c8a511821b8445b401f82c2007a1b5c2d506d5058e33781628a2b0c1428a450d8a1a22da2b5c0970c120aa22b3c0e508790dc60ba8370855f4bf4157454da6ee4e9436342f38c3e160c310417d82fa0bca035c06b0a99159633482590569158e25e80ed08511586263864b04ce169c2cd86bb0d2e0b942b88805015115760078bf08aa7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33ea1c0c38d070241d23f7c61b0d2202a23f6c4791bed01f61c880b700f91f9e3f386e30db61b8473147e981364ea23f3c7e70da61b5c6e347e79b921b746e547e58ae202a23efc61f0c3a15c412145b589c2168c2da809b07ae48d23eac6510aee1a823e7c1d501511f3637580ee8f97003c3504069880e119403492aa8f93133c1c883e707b51ed658c8af717de285a3cdc4b5096e2a3a1d9c47d080e1384336846d0f360eca3d8c4b709622a1a3d7c4690f37119408793168f3336dc67e8bef15211e4e69d8e4f17de2b223c5c4210afa0bf23c1cd8915022fbc67647818b5e099a24ac2bf09291df66838a9701da37923bac1d50411145e35481d10a2d047608e869e8ee7026c04547658dc2386a1dec39107791d861ba92ad022116de249927c8b4b16dc2d280a88ebf0ca41998fbe8e9f199c3754361880e0b0c2bf83611ff51d2e206862e8e930b440b8807f27791d1e16b81388a33095c28c4743896a12cc70f473d880e1314082473b96461b4c59044f38bc213ca38cc65d01210a1614280908e1f065c1658eb88e1b099c5da85a103d51c2e18e8ea68e03181c58d452b863a16bc0288e730c7e14aa22cc5e108b24ebc24880910cd6199437981851d050eb67398076837712cc23c835509ce06ec1d646f380ee3f72378c309060a299a27bce7306d213dc152866b1fb91bb62e592888dd716d42d180a88883110437186db1cb111066dd86d71b7d0f4e2e58440843f087c2f0833b0afa0f4c3648665048518062be82d7101e1a84300869e8d03157c34046e5833201fc764455d8aba01da365c2430c311a4e1878148885b10b43fa468d86aa0eaa345c63108551a163fa8da48d07134c341465f8caa197a341c4cf167919ee2be86988ce7176c0ec85888ce31aac90e45fb864e17ea02cc0590de5197e02c87cc8cab0164378463980b21bb2314c327064a2bb22e6c6210b16060c2e64609897618dc76e46078b7e3692302c6dd0dc236ea300c1c30abe065c34045fb86462c2a2fac6d30dc236fa2f5cdbd0db6396a2f3c4dd1c5117562c5856a841f1cb439786ef0ef2083a2dfc4dd0b7d173673386b28b7f172c05b87f523fa11022bcc4d107ce14761c8848f8fea02dc2e992e887630b543394365881a02a21a4c171271d035e04380d6868f138420384c70d4e1adc8f3865505c60ba423093c90d990d16043813885bb0c7404c83650a6e14ec35c41938ae2061202cc2dd0326181402c84b7027a0d241a389850d4a1344369865f0f12260438f83b112e6123c4b7867b068a179c3308948891f18142638fe1009a259c15488d2868b181402c84b7068e0d2409e87890f6a1c7c1a285cd17de109407289270c62046a1d8c60500b212dc1a38349027a1e2438f83b10c0a016425b865908f6249c0728f6a876325bc5f785fd124d0b760c982dd076208d443b83210676123c47d85bf12d50ec616e8193076113d602282b687630ec43028059096e25cc43b848f09ea15e427389490fb217143d4860689eb25cc02c847712c5123e2fd805887630ec402c42dd8326016416e83b189a621da16ec6010a3a064c24784f505ba1a8c0c9898107320ec44b744f583261b0428e848f0d461b9441787f912d625cc43b805909ea15e41e285eb09ca1cc42fa86f90baa18a2247c60500b212dc09e8349068e123c39a86390c11198e1f584e68c7308d443b896b06761a0a304c605027a016425b83470692123c39a8973078a21da300c19312f917ae02c84cd06921a1228ec1930bd61804167897d1242132c24e849b0cde4a2c2e2845d067202442ee85d90c0a016425b8317068e0d24351813d0f121c7c0a4851d0f82204c3ec87b50c1213e431886b30cc602a43218639139e2fbc49946638b1618c4047860500b212dc1a283490aee14ec34f83cf08e2139c21283a5134d18e61a485651d7203fc2de844d0afa1836238869e89f31a642bb84f90151182616186990aee30e40544601832625222f5c949068e19bc49085c50996171c43b85eb14062724048891b0fea02dc30645eb92fa170e33789210936080494585c50bba17640c28e830151080612c89048327016436d86e303260c9c448888706460c9c43a866f012217aa0c9c0590dc61b6c37081930c1208042e18a070bfa250c3318479134117f6240883301de193416a81850b9319c434d45c38326080402c86e10db61b8c304866d076212042e1868b1275170e0c980590dc21b6c371860904020ec411a833b122e221c33184e50b7e27121d8c23506760b8c02c86cf0e2a0ec433184e508f217221d8c059125e21cc479892d07ce16fa100c0590dc61b8431c85fc8327016437085c3032617f44ed89eb08e61334100895d0af22232100c60500b212dc2e289c90b8e26741f582008327170c02c86e30db6064c4f389d7140e13342398663127615b44ac8579110d064e2e180590db60ec40c986cb0d9e016430084cd0d1a198c46886eb00991a3602c84cd11c601342488921110215e44a84601939e198c49941938d9e1a4c365868d12661b3c02c84cd0e021804048887311e624bc2bc81cd0472248c39581928c03181402c84b7068a0d2432e86650cd63ccc0c287c10c021ada380c059099a1bae2488921124615e443946cf8d4e27cc077831b0c9a124c24885a70b360de403b82ed0c5e1b1c2ee81848d1b) (ReplayFast.packedGroup 6 0x4c06280bf051e20148e98671054a0b04911490f943a2afc2df8a57148208fc48793bb156d243e0a68a790676287428a8a6913e603bc16a850909224ea45169301054a021c1dd414d924219bc2e282cf093612442f285e3029a02a43248eb30d6d207618b863717de2074489490d9cee34d2143ce5d0d460c2426c83c502061cb47f4872101ca23ac0478bdd050e34c428a824b057e083a485ce610dbe397a3e6c7cd18c215ac66d47cd8dbe318c0418cdc85a31204419864d05aa17243e6403782e20b4401b4909847a2e02375d3010d2d082e23f820a8d6b0f14796872d1a6a1c8432684ff01ca030c5f0462f8926168c37586b5075a18ba482c3090a2a0afc7558b4492072d5c6be8c650f7b3ca4154415f9846025c545415d82ba057c38e45639e061ef42b147b386aa45f2202c7b30f4e10122fbc5d3016e17da480c4d527651a3625c839107ca1a32417c571048620ba47ec5e1012219ac22a48fb89aa0e441f283d880ab04f48c2840300a907e60e681f891eb0cdc0cb82cd03d63ae2472c0ff0ac91cfe31b81b08cab0f941d1454382063fa224bc8e525250936125849682df02dc1ed40b3872202b61f28542812b1a8c09f803d0b2608e40e6830b064a1cb43998751102a1bbc03a8b6716e20a8c12680b3015a025429486550e7e05ba479c3e506bd233604b88cd055100f619282bf049600f427441f18982025c0f881c4883f08e415f824b083d23c61d382a891df13042c88097055245340c648ed84721452475c4c11ec523a68bd919d0706423228cc1d1066e1462473c05f20e523962ac871b046202fc90248e38ab24ab411847eb88ea1faa143c31902e2473c39c880d05ea0a1a470c78f09d1237e2bb80a891bb2a0c3718a9e90a336643718e0e8ecb1d9442848db9a120fac67f48d989f6177421148d58db62102469c77f0cf52346647856b182d22de348804d00a239cc1d68491116d1bf637e8512919746dc274c307064a13a20dcc4e703722b92464ca8d0dba2a3a463c35b1c5523168fd8b1e8c0b18146de487b8b8a018c43d812690e330641548a808a5f21c454241bf87ce06fa142c6910bc24ebc14284910b4e14bc30c48c38afa0b3430f862105e6169c0f586990c7e01140e1467b8636193407782c904a2169c2cd890903d619ea460c1eb0d3122fe2fa8dbc917b2bdc50b84f1163122ee578823f15a922e611e8a42916f18fc36387098bba02a210fc5e1043e171438448b5878a303a459cc270dba30920bdc17b054922361f3888c86f30c64354864d01de39cc2d1837891631aa419d862b03a20c640ad9375017a050409193fd05d51cee0eb873a915f0d6c717411b8c9a046a455c3e714a1229e2bc8da48b7b169c2cd81ea85ff1a7c15a82b30afa15c42de403985120bfc01c48a586460c9c58348a38e421f6c43984e691430fbc54c485190a2367a44fc3eb1c0121ae1fa83e710d61b6c71c4347898e4f2c1a3489b913630a43708c6a91371b6c3698c26913310344824895912a30a43718c68912b1b6c36b8c248ee705fc3708ac88bbf177c515473b866e49da33fc6d71a9919de1f388948c8f02f405f801c8b6b16d436d86e316b516d658f86d716450dc639d86db0dc22d720bfca8f0da62a4201cc2c90071022e19d84e12752178c23086bf0cee179435381d1063a022c37583711d75022e18e833b03a218ac2da849900020bec2c580a1236619fc045817f0c8e0a922dac33b03a216d499491b3014205fc3b9485d90ba2a4217bc59105ed225e1f392c2912b0fd45a0489382462012448c2a907e23fb2447c4cf189922361fa8aa883f30c542c986a30552025c38f872510161c743a981f8911302dc8ff488787ce3fb2068c4d301a122166ff83eb1ba9220e38f8bee91030fc41f38ddc90ff0ccc3528f2490fb1ea41c883d8885f16ac217487b8ab616f243cc0cd1e6d119e1f883f51be91196233846490032b8c1548a1e8ecb1b8c3b2436188fa0d82074c2d301d1154e351855282cb14e40b2470f866e1c3a295c7e7248509e6182880084031dfc295414d8cd2080209dc1d1027501ae13c806a826f0afc0a64075860e01d202ec13700b900e618c803890ef375c1fb8e1c90eb0c941938af090e721cc6ca83eb1b0921ce1f883e71b0d21c61548c1c90d70f9c1fa8da890d32a341f78a8490cf219c6ce83e71b51219e1f783f51b29218e2f482d30d3121862b58ac690bf36b43698daa90bb0aa4614485b9922049c63e485981fe049a42bc4cf09a62c5a42acf9114dd214e4298ca290971ea442548538da63292428c6dd1b39213e6c886d31b2521366db86d31b69212e2e983d89093329436b8ca0908f2a3436b8a90908b1b5c6db48438246473a253c313027a092c25348419b3a1b5c6d045e99066194405445b99d62052212cc2590151019e21080668a6b16e42f441bd876e06f410241a7834e4ddc2aa8618850f14d414345b983aa16e241fc0ff08e20be241ec49125691dd69688774907741240e34037806e473a3bac7750bd1119e0d684669073082440285ba906f15fc34d483589fa061a417cca704111d3e35c874f0d35009e2498491004d202634f88090d41208e248849d079d20368888206901314f42bf4805841214e41014803874e2fba400c311061e2a3a3ffc4b708f202e23fccd9f0da636823fbccfd0da6)) (q (ReplayFast.packedGroup 6 0x1c8c5c091b50eda0f146698347199603b4137834f82d24e3a143c5c3050e30545208ae1069e1b3c603434f869e31641a383d398a20e965f7871f06e746d473c43478d220d1a1a7c45f1e5a19741a78c50850f170c2298286868f0d1c3f7846107ae19147a64351810e3b22143c1cd04720a1c36782cb858229a2143c1cd0472097c160828714390b0618381c5119a05a40bc428794f20afc274878f236a1fd4553422b91961fd20dbc03d14f105e69c78f128003000400b8d9b1c2a1b7c70b401780022cdc0008d9b1c2a3a4c000801709ee2a7465b870b075a3814687803f900637ea00bc0011c2a366c61e823f060e2a7400b8cb7067605349dd8d5d1c1a14541e28d0f0e5a27cc2848721092212bc9d48147054a03940bc8bc0802f30f40b68dfa80030004360852b000200fc58e822b175a2a2c6e08287010a351c16b801719ee205c0db40c3904a20ac39087330886030a143ca8b1b82308c4778da6845700fc58e8dc1193e16fc6d341b78e1636c426f833504962fbc0768f2d061e1c7c3918db9236a20843b681b713861b14318860281872fbc7b58db101ca3a5a01fc001007e030a0dbc31d050d030e36c8bdc807f0004165803f010a1b645a98abf1af20b5c00b82c11a61005e32687490456030c00b8012807f021c1948f010d4a1e5c16b86d918c22d4c55f809709be13047da871f236a270c0a980ff015606dc6bc81031ca2120409c80e503ba34c432680ef13e61a8424993010462124401f41dd8982025c7da87230eda1bec15f824b04de07740e242cb80021b645a98cdb1c6213742e9839107460f9437442c18e16391418e8f2d088e3944318828682eb15ec0ba81c884e347f422740e985aa021c074413b857e09c2042c197149a04ec165808481d303a41bb417b859e19bc790808706e6065c52681c10e1e143405e817b00390a1e2408286810b02fc05e808500390a1e2e4874e84570744421415788d616dc1a891e681ef02dc1e940f18b8a13bc5a9408b8c7208aa009c0f101ee0072000cf010026022c6e18b1d1b8237145458da70d4610442c68317072216fc1f484dd193e00046a3832d277636e41e281030e5a3fa43d288150f0e03949be891308060d4c3188db1018b120c21f40019b82370c2c6800111de308c35491c319ee20746d8809b8b8a19bc167848305261a6a045c0131e0219f426080c50116397c5a98e5d1c620c9c351839109ba026c66d81d102ae35e49dd8e51078a040c3968fe90e421e1c07288eb0806023c72282fb050e34c41d881070fd10a1e1e2872f0ef21cc437c81030676137419382bf0496117c14e865d03163f741f0822c82af2d4c1938e5d0b8a19bc16780390bca178c7908d3102ae03fc08f8fe90d3603b41618e44813738c426e83911cba1a8c193830909821fd439687210f0e23ac200809b1af20a1c72884e1051f19b403284810f5d026e3fa872d102a13741c88339046a171433782cf1ca2171c20183a31c8a0e942418c2c81173c5433e808b0b7e3b2c29581d107d20e44354833b051e1b7c11a8d7b1ca60f14396872111d613fc04780e505f60b0469991cf26520ec48e0809b0b76140c2a042c1878a1cc437c84dd0a2a17fc1ec428f80720a3c36f8d32851f1374167866f1e420c9c36f85c50bca178c0ab80ff023e054434d872d05861c8476941578cde0cec0e88565056a0a9417282571125031626085c10a1e242c3e6833b018a31845a98e5d1c620aa419386a30722137438f91b50f1208d40a88e51078a112420e866f0015031604588ef1e2d022e36f8e328027004c58e8dc11b8a2a2c6d385bf11de327c61182c1063a351c75383ad277636c467b8f2d1b71004e04581571cbe2d5c73584631c6a16fc4778cdf18ca004c6be80c51a6a193416a8e730e1603bc72485a30d6a39542408836818b0c74739870b1c921ad45f784471caa1c7c3188481236a1aec35c8151092612442d180ff0afe11a2009c31d03a2004c06280bf017a0a3c1018519003a05cc5f041578ce2055c5a98e310e160eb47228d3117de1c7c8da87f519b60b049dd8d791e5a39420abc6710612245c3858b45075a2bfc5f787210f2213dc1d68aff15de055c192823d1d822c321d6c31d01de0de432682d50b460bb414183ad02561a6a48bc671122e13de19d84f709224ea435f85e30759245e385832702ae245c03282350cda12042e382ed123a16fc1f484dd199621f438f84ff17de03942a38c78923b0c246618d651c4208f448e87210f220d0c15e82bf0d36193468d491d89fe2fbc07285471a35245e385891d0b7e334c6468ccb078a3cb4396891718f124763858e291aca38841e28f2d0e5a346c48bc72106f20b5427f82ed01ca04b20abce73063a248433785c5059e1244285836923ce055c2a78b5e90871d2442146718ce231845a98e3105521c7c8da87f519b64eec0a68ed4868f11fc2038346922b2f74487c2cb036d19c648a890f277619c248acae111de2cfa338c90f0676053448a88ef18b230541e2872d0e621c8437c84ff01ca245c28a8c0713e614245b484910ce1246e15293a8922f17fc47d8c30922b311c71487bd1ac9243e487808311de330a487cc470b7e2fda338d3a902f20a92045ca1d157e2b0c55385bf14ae0cec487808b156e0b0453c837909ee29a424893ad08bd0b060e8831d0676) (q (ReplayFast.packedGroup 6 0x112420f436d847e0c9c00083430f1e11241b644058ada0004224840488c313642f34405864e000423082bd080a03fc337892106d62ed4265842b02a21cb43908bef091f295c0b68aa6880b0af419c84c90cde1012230c339064e0004264823f0f2e0d0c3c791b50cde248426582cf02a203fc202ce710809112619d8e6908920ab41728461054a106405444618c7e48da224c5030bca1bca20fcef302da3bdc1b5436da36a107c1e2836c8857332c0b68e20883f334c0b68e28880b0ce433787370aca171427a91e687c305b436c8e3487871b6466f436d991a05b46b2436b98f205b468d42cb873600020fac1631c6106de36c8c6482f31b645ab412d847a08e463040b380aa0c7400085af0e1622dc0268051095e18c40bc80b3025a114c0db8b4501da2bbc59f84db07222c34594851307ca212c3b441b7827a0c146be8e491be238d412582bf01da0d5413987690ede1dc43d3878d0d1a10ac047848d176d04b609e876116ae2d145948b3f16961a9407683550722100c480904a8167118c0db80b30ec204b46658e211bc207762e983910ca904b62238bef025a3232059c6a5027a02cc5f7871f0e4646d43dc81dd07221fd44808cd283bb37647148355080611d421240b3999638846f080b31c7906de66f8e49100638d20bcc8b714ae2a4c5618aa707ca0e4450e8aa709b6123a0a5cd7d088e3922096c3a71ac90156000814b00aa11640bc81dd027a13040968c15180e31942fe86590d4a31646288c3109ae100c6238391234d04b60db81f5010e15f416b8ec903362bfc32680ef0d421a640c2862d025604b20facaff05aa1934077836b0b4e0bb417a8255030a0854454822e836f077422c82a90e3e46d4165877b015606dc0fa8f1301de0dac2d3834785da0bf617a8255086d07d60db82bd03ba0aa438f91b508b20b2c4e180ff271e15f40b485d703ea17f41a341f589be1a9415487250ea61c7c8da8729012e04f417e83c51a520d040fa80ee85fb35ac6b88403024a35920dbc1dd05521c7c8da845905961dec05589c3036e2e445cd85fd1db106de22c8087271e15f416b82fd02ee175c07785fd06da06dc0ac42cb9a6a240c2fe8e5483bb116453c8ac314d21a9407789f30bfa196425783c3156e2abc54984d708060d5455384970722468c7e487c282f301540a58001059605e45708c15057e1164632825f049a31642d98c5117de1c7c8da89c30ef602ac17e8b6882f3052c000805502f2077415f8b0c83bb07745684285a30a03b45bf41dd88b24e3c2be82d703ba1204404880f09fa166c0f641dd810e3b240cd825f271e090416b857d0dca18047cd80f5165105e6000814b00aa0a14352825f08b20b2c26080971f6a1c7c39191b50f72270c3bd80ff0156077415e82bf02f23c4c2be85d71ad603b41a386011ae211c42018bc902b1077626080971f6a1c7c8da84591d3604fc182825f038a0bf45cd824b03ba0f1417080e517aa11ec5e742fd81fe021c9c7857d05ae177c12082fd068f12044048fc309fa062217ec2d70afa1b943008f9b01ea0562165c0550296000416582bf14f10b2e12f8a2d0dca021c9c7857d05ae3b24120819b05961a84407853d030a07b2165cf9b07c10a16182845918ca35f412582bf1586240c5f082a91caa4e3c39185b302d21db472480ed04dd07c6066861c82b3354c0818de680ab00040a584430cf60a1c51680551a46301c04b88eb0e4a1e9c68d868d1a0501562218287145a1304780828500aa319462886a517de1c7c623839112021d8462c4055859e110c1438a2d050a39ac19b8be10d4a05645688bcf0552137c1a0871f03e246d40e589c30ef603fc0558bc70aca08b411980550bb6038c5ea857705f905661438a2d15a20a141438be10d4a110c735833709be07145e782e1049205645ea8055178d0a1e043857d27a5052e00082870296337c5fb86a50596295c09e84c1012e0d1c63c80ef0bfa19642c58cd3199632ac26b8403080a0e446614347991a2fdc52b830704960afc1a385b31996461407687230eda09bc0b4938f17010d1e64682bf0496337c669866105422bba165c1f70cf631e20fbcbf70886332c52b8097230a1c943d38cc30d1a32aa0dbc57d1d921c6c07a414b80020d1c0db814b180e0c6c16a85fd1d4e31646288c310fe211d41aa81f716d2021c2be8ec907720d0401d41f7982a454c08f8ae1020643320a5c001068e06dc2248309098204f4143841f0d4a0c9411c81cd012e0b2c16a80ef0b1607dc21a875504921bec0a5812c8597073411c832505951126520823914d20c6c16a8ea715261fc451680870afa3b241dc803a883f319469a8ac3058317540774211872224020dbc34700020a1c0db8c65182a290409e82bf04961a94182832515c2093462c85b318a22fbc38f8721236a1c743c8877b04220d0a0dbc25f068e0c940008287047207341608ac30d4a3c040db43d3827e107c53c434780020a1c1a383d3089219ec6034449889219ec57f444991e219ec68d43d388920f4c57043b587221a94260813d08060ed21e9c44307a511261928239039a0c2446681f102d21a949c78be0868f28740008287068e2902221c2cf04ce16f45da4347868e2b0a1f0c0f515250d1e11c8163154d0a1e2e1828717ee0d1c3678c78868f295c6468aef057e092c18382a90e3e) (ReplayFast.packedGroup 6 0xfe00080170402015400080170402010c26f803e8167000400b82010f02010c3b080550a0202cc64f8a8b1b3636c46d38db9016e057a059c001002e010c3b085010402015401fc03f1a1e31e468d81dd1a0500fe000801704021e040598a9d196e00fc7024055963a015459b4061815201840cf405581662bfa021c001008622dc00b40438086371200bc0010132005a021c0010132000400b877f040222dc69a80b31c310006000804306361c540618001008619ec0a5832f0bfa0c6c7538055166e381470681611ba101560008043018619ec0a5832f0bfa0c6c7538055163a36e46d88d8d02c3040c33087ea8297351c02a8d5c8187010c00086cf06c1010e0008043018616b41fe88cf16d1030e0218c2300aa30f2021c001008633dc06185ad07fa07041b988cf18f234d40db8d1b02c62bfa061ccf700aa343a021c14b0002120c00f865d04ce162c7f0839906c23a9c17382e3088616cc7808161163a366c6dc8d470496010c64f86011e26030c2e387168087092c19a86a5061a073443f854500861cb410c844e82c3015459b8e0d08be35720afc5d30769052e000814b02be13242d683fd03821adc3188161119e2eb4352819703c632342238cca83c73c0401e8b9a832f28741e98a5682c3057c00081c107fa052c46181971759057e186800102be05846d88d9b1a8e092c545918501da1c8c3b687b9175a12e42be82d7271e05a413a86310d423634238848106aa109c2018db882c3057c0a586a5061a01544528d5d1c0a0afc1258a9d097a086c170816082bf078c6d88d9b1516057c8c287250f4e36343468da683c7000402a8e05166e078c0fb82871781078e02a803f1539052e00081e3099216b435b863106da0dcc561814b1b890dce26485ad0d6e18fc38a82e31cd21a4403b88ad01510db600081e307fa170c4618be083c700041b084590b86078c6d88b1d1b36327c6a38da70662137405b8a8b230a1c7c8da844f02aa36e407f84810cda08d430d85b705da0b8c13191e683c70c3402a88a51aba381459b8cb71bf60afc125813f04722a7407687f503c61cb21b0cdc500aa386212bc25701e6102a165c79109d107de00081f7196d098e2cd85a7030a15fc44c41f5953a2a9c1f28a92838313242d683fd1cd217b435b41b784722e020cbcb8115a208e40b18bc681e3137c28e40338066098a000c00101e237020bccb9104962e6a061c335020619844138a288087308c545815f027a10d2000c0f11846010c0988000808703c458e817901e22eb40788001151611246e28cf705ae021c0cb8d47036e0b8c17381c1048239a406181891b62010c241864b087d070617382e30496021c16b84491b8a0cd454581c9038215d40c580c31b622ed4133865d0b420d846dc81030fa60f12061c24b09be0cd45f784bd1e5a1c7c0618db9236a12040a8877b015608cc2e386c50cba0a5c5bc869a836f000416b84c9055a1aec0cd81b6832f021c16b84c9032e4f4c79781c10af609040c480a303ea10642c18587079d07d647a80a882f303c40bc41b78aea070a0bccc9f02da369a096c485089903c60bc8b5302f203c46bc812d1cbe0b2c70a84c918c22afc1b6813f06521a9418382bf0496093472884811cd206dc1a182e117ba391416b864b04ce1a6c2d0857e836f1e3c3c8871d0e422fbc722847b01ca05140ef81e281e305e41658e15099227cc0bc8b5305963854078812d1cbe34c455f826f1c8a2fbc38f91b50ef6270c05580ff122904b60bc82cb1c2a1124078c179059638546308cdb01e235e45a984c9036e0afc1b640f182f22d4c0bc8c6119b604b407881f51cbd0db64f98d30836f166427440f182f2336c0968c61039a03c4718417982f206dc0bc836d0596112461e436d82f20db460a8bf7025a0b2c61e879715c204c46038325057e0dcc1a1436d82f20b2c61e81b70ada0db21b9c3730f1d0db65708bf706da09cc628436d980e0e94520436b87da0f7a112c0770d3107be15c869882f308940f78178844b00042248001099227cc0f78225143a0dac229813d03de08fc3cb8aff161a092c15f83430f221c840f18bef01ca11ec5a2436b88ba089600084c913e607bc000823f143a0894229827316962bfc4828b0c84e739a475384830c96099c17282e3246e168403b80a90d92153c34b422583de287400084c9047e0ce45778b4b15fe0c940e6866f0b8a0b3c13785c7168a2fbc201871f0eae08940c582b305ca1cdc8f38631057218340d8426387960f341b18395003907be00084c913e607bc23186d904c609cc0f7832700021e5c5618d3506da35f41b580ab02a61cb43908bef07c10db6193813f047e092c15f83430f221c840f18bef01ca11ec724436b9a6a0f0c561426383de0004264836b13e6098a1b5c4df1d1d098e1b5827303de0c9c000823f04c6101405581530e5a1c845f786d907c20db2202c6d904c608fc1b683c387860f861378e4887870c9c5f7871f17c246d43cf890e86db395469a85151af90dae0f78e6c84e707bc1f083c284df0b3c734870c84cb13242d091ad0d6e0d4c34541ef86da4eec1b683270002132411f8797080a123c4f9836b046a107c17183431d4e1e44757842a83c71dac3908147028a09bc139848903de078c13244ef816e172c227939725110db600084c90f2e10144f9800106da)))) (q (q (ReplayFast.packedGroup 6 0x46d43ec85871b1506ee18d864d0efe196435c8c21151236bc2c581bb1b150cf6215806b06c212042fe833d0a82105c37086db06e21dcc292889b069200b2292c8f11c75105e2a08481067a17f4419912906e204fc219817f109a14941a4806710be03441c885790fea171c6e5872d0fbe1c842188879082e21b2292c52510bd1506240833d0bfa150437086db1c3d1506240833d0bfa1fe2232c3b908c914962bc87f5258e2172215c06b06c21494269842b0262165437086db1cb638b43fa91b50fb20fec71685411bd23e9c3314595826236f42fa83fb1b5e04c46de84b509a636943fa91b50fb2362c1f5858788f2139a2a0c4b509623902215c06b0f3a20cc2a083fd05aa1204016857d08561a822abc83b0c3d1506419861b00ca04bc2ec80a90aee0ff4310452580d61e742928b1b0dc22d3a292c79d06e220cc336861b00ca1764054857710c62b343708ad2877f0bbc1719302867b20cc336861b00ca17642f480a90aee1a5a178c4b5096e2882035c3610a8201ac2208dbb0dc2395c09880ef10a2162c55c856b075a316a035c2f1077e01ac3f3876500ca171c19e86e10933034471b433d81a236a2035c2f1077e0cc424082d510661a9c18d864d13e603bc168806b014e1a8424c84af0b16012c19e88950a5a02a40e685850602092429286db10c23872292c13f1b3a372454680970d4a0c4c3938148877f0b542da85570add0bc61f081310d5219b4270823500ca0bb417182f1077e14942b785870dc22b1416a8481014e1a7c328854f25a238dc3fa872d0e423d8c8d8808f01ca0dbc13f817725f21c4c3d7458787c204c42b7823505e21aa433684e100ca0efc29285c705c6371c546831705aa1204053869f0c62153c6d487f50e5a1c8440a80bb0d66023c06387751849031e3fa872d0e42031c0ca45839b520fac6c7456f918a1b845ac45418dc615043028b1b0262181c42845418dba1b8c2a0856f0b061d942df8daa8b070b5436b86e30c9a0b440538c291082020c548456f85aa23142da85578c9a029a2a0c6dd0dc60f84098866d046a019446282e305aa120434f854f1b5605b461380a50ee9149e4468a9e8a4b12d42588e4a8a3b1fd46d44519896e12c4558450b90e23612280c501047a08e45714501963e08ec56c44ab963e0fbc58b436180ba31bc02e8ae709a60c9c37086db0dc631f463f8c7b07320dcc2e18c751eae31cc6388c6d07ce12ac63b847306c112ae45b8be906e631c463980650b8e21f42558a4689f71984134437b865a0d8608182f880bb01741b043758156035a02ec2d50dc21b743698ae9194232941fd850f193632741ba837b06420cb42848c8104a219bc03185c510f60bfc02e85d90afa0eec071437b880611cc26985f302a10dd607f8103024e32021b0c37506f62bcc6518a5b064e12dc1b083df07f60d24285850f10f6335c28e8c9086f70b543bf84fb06f6212227dc64d13e60de40778e7309220bb42d1862f00ee1a642a786c686eb0dd432c8ca306c20fec1ef437589f614041ba8ca3064e0d841ef850b0a1e335c28e885b01fe146228ec1030a330be466383eb195d143e16a861b014e0194286c5d90bd113b624093be86eb134c18d864d0d7603bc264858b0a1a1b3c276850f0db60dd452e450f9936292c64b81bb19291436077858b0636193435d84c905aa1434371837b17f2296465c856d014e0aa44688f2919a9143618d864d0d76132416a8bed1942292c64b86d70552329438f856d014e46d47a0437597fa334465e8cb10377025c1f881ba80d71204326831b05aa09441ba867502222d94140806b0d39029e24080a68a17333c23c8cae86c30d84651450195d22bcc36d8af50d9e1b8c57844fb896e12c452944f58dae3292202c3fd080912e6519823f14b1123e65186dd1941122611d86ec88fb33e436b8cfc88a71b746a5443f9b521b746d54435950a0fac54043e18fce13241f0442b86a2233c022861e883f062c1a88b96883311cc23b8d88881f1b8c69c440b94ce11cc5324405814a16c4207851a84c30c6413043618dc60d821f0c9f30fcd0f7e36d86e119c90f7644688a087a708e494443c3847222e21dfc9ad08fa01a498b92f4860f0c1c11c88f68307360c0c1802c876b11cc7f643a589a2223a1bdc6e306f50e0644382a886f71b6c671436d88e6139a1b0c6e119c10c3636d86e11a75098616a84830ca609847f286a10d3609545c642e18dc234da10cc3fd0b62233a0d0c3fd014a16c40d0851a83ef3acc8ec41df827e0cb435183c50e5a1c8437781df0175078e198936e83070ff4166857d119e060c34c41dd853608ba0c7c4c5031d073e96884fb23b105860b08758833f040c51b844e832f04247514163878a040c51b415f862218dc25d815f080611d49c4416186221a8c40a83be82bf18dc293414b800214aa059c0c30165003600680090225037e06f831f0601030e061838111d1030e1bd8387071241e2059cf3b21150156285856f0cb5010e36686c909361244343843c807f155c0544017975a24245ee40018002026400080170efe000400b85f100861a940ed86af0f020804028804d0c6212bc059875f007e327c67b8a8b1a8e366c6d88da71b1a04f4187824b01da136c1c885d307ca0d5402a80b707ba1b9c3d588310ed61e9437787f304ea0ea40e785250b29) (ReplayFast.packedGroup 6 0x1e841ed8aab1bfe0aa46254359899a131427382f90fb2040c8da8c910fea35a210ec0b11e9e133420c81b90b8a21cc2e384e70fb21f6c8da87a90e4214bc28587f511f6325a0dcc4191e9e133443984b509ce1eb429740b18d5202c419d80910bc2087c9c886650dea063c0dc848307f619e418f81d9144a23f406f80e1010e1d1a0dccf4f099a11140dc874e81633d3c22280b10906115c1fd874904f2063c1ac86e114422cec5798b4316222cb409e8325049611dc10e8ff3201a1c6c949855910f10d6605883fb0e9209e422b8f4f142e2c545908ae9162e2c14589813d0d46092c195821d87ce133423b83590f521c7447d821d0f9102c67a784cd088a1d3c3708f810d3a2d0c27387d90fb61f743d487bf0f4a1edc3d080b08e9f3d3c2668a17162a2c8458c8b17027a11cc20183e7072210c496141b98dc2288459d8f8103711d2657b86e116051cf639d86e114422cec5728b1115e61af611c86bc8e77285c58a8b2116324e7c56c473788e606fa38bc51316f60f12322c645184d1c4e3518637266d1b4e6c786dd1b2119ae3358dcb194621fc6a5466b8d461b4c6528f251a9904b626683eb025a0be2311cd55186a34144768cae8ba319ac45641bf896606fa2e7c5d9093613e21edc0b1078a1fd46578cbb19221cac47d40b195e62d2459d888b165a100c1aa868d072223ec226844b26fa1094213838f00520f6c2e785d101b6013c29086230162197a25acf3f099a10641088358891711147d384cd064e139c17c87d902061efc8cf8d6e890b10fc46284cd072a121436e84b505f2139c19687d909161072242c4cd088a1c4c2438485089a1f143e386f90e6a0f643958f468e27133417c84e7065a1f646a5848b8f521efc2e2844d0b8e122c1ec470f99f61b7467c4211a36a111409f8f47078a1a8c69f82111a851c362018391099a1a943c387ab0f821b0e201847311f61b0c79946fb908a36ca374c3e108f919fe33f8d488c5b125c32a41a187fa16c446781a08b0736cc3ff8cf8872b18b42c141059b6611cc6dd40c1814a16c41fe810524360d4406b8395018110ae21586e88ddb03947258be301da00dc69b46e99bba0fdc71b45058b62233c08244c591022212254c31d0efe16bc25480511ce6233c31085050c7a15c43e74105898a02942d881a12436128c082467b91b60f9c33d4415882a1eea373cda508e6368a33ac75f194a0cac6a643bd9b0e11dc6d242719b0a11dc6cc418f8cea0fc41f38b2682870d541de410f84e20daa085c4830d521384203846d0216043c0a1818e8cab11dc32a46d98e7a10ca0cfc32d033d00ce262803284370c3c10d436b89aa0daa189c31311991b0636088d4874713741d1446788ce21da09dc3050275030e23880c28b2b02842ca446189a61182281c50311b11b1e33388988d730d8463c406b84be01aa02ec25f00b9083e195820e8a530c7475f449f8a52127a0c8c4d303211ad650d847314311a7659d83e716851a462e381ae8d172c843228dc688d711ac6da468786c22fbc64d42578d0a07045f382871b05042608482568d0b0ff42f080910cca0cf2293c13f19de325c69f83310fea092c293872c8d07092c48883c48cfb09049c7467b87e2340233cc5e109064ebc24d84910de615dc9e586188ceb2c941f58b308ce32b5c1548af88cc719541f5813522b519561f591888c8b36ac0b68ca28c5f1474650462d87ee0fbc6c34143828612b200ec66f003917263428c9c8107285c56c8b1f162a020c574452d8bc211bc2e4852d0de5140628088ba8b33166460f8bef17fd166615485991b2e03b4677460d855232ca303c2a915b9180e39082a90db6382a300cbef1b4517b61208070832f285c5f78b18803b0b3c7908337032e00722f4c8551a7d14be2978d94895b13142568395031d0d8e07c83630189149e60d8ee1192d0bde64b8ca11932025c17b44b99156293a1e1c3c309710f761ee85268b130a6c2c445e79b7a040c6a54523983e11cc6104193968e11cc5a6411b8636193435d84930d721a64291819280270b5418d86a70026046a2f2c3ef1b59177e15293010a7219e435045d5916a30821ddc57b077517262f0861c8b83056c04882f505ce076448f80768b7736642398d9688d71b746d941aba5fa11ac0d545179e121862009c251113a004c0a1873a86f3126c248843c817f0cec1bc40bd8d520cec3158319014a02f417d8516817b0c640e880a5017a16541048805017e007217ec84d0dc216ea0ebcd8309e635d205ec1d7017a0e5404f808c817f02fc17e455f899a1a0a235c55f08d516f642786e10db637da0bfc7730db605fa2ddc6db1c9d032642f86e10db638ea02fcf7d11ce017c06445a3959e13aa2d0c19b0aea071a28fcf550a3d166618984b7028d16560e8831927f9161e6c883f71b8d025604a83c48adf15bc37188c48a831fb4727418189a61fd41f58180848f1a842be82468a4b139c215c3ef07d637ca20bc57d0d410cf630e861f0ae204ba035c36100d610ac19e84170a4a15042c383490dc22f622c3c5411e86161c3708c5c8b0f07343708239157623340b4938f17b1150618d864d0efe1b3c35c858b0a821b6c62f45418ad61b6c55e452586c201ac215833d082e14943708e108a4b1b3c36d8e12882f2c6c6cc84b309a606ec6de85f507f636bc6d283e70fea)) (q (ReplayFast.packedGroup 6 0xf7c0818256812700840bf80e70551017601080230dc21b6c02e84830126068470f83710b7a0c9c0bf86e10db612dc266847707e2139c17c87db01fe040c3908d8323620b3c0728139010e00b2049c02100461b6c37084450446024c70f405d80461b6c01086e11a7605fc25b82fd0f2611cc20180ed0e461ee4213805d0342387c1aa85bc80bb008417e847302fe008c37086db1a76100c0d886310446387c1b88f2d0305008e010844501d60b540118039890601e43a282610ca6091a011c039080a00840bf8eb105fa11cc01085bd01d600e41fe817f06e212dc2668445019206041f5805d09ce125c15a87d90fb6198c89c811f026646d439090d720fa0f140a38707004503ae01c8021088a024e2de809307d60322049c1a107fa00b40438351271e15f438d85ec807300840bf8371096e13343fc809308660bf423980e70552226c2de83f109ce03243ec81e700720842073c7210fb600840bf84b7099a11cc08640938042063c010817f06e21fdc11b82fd0906088c0ed8279096e17c4266844504ee08340e880c907ce139c3ec87db236a1ea439083c5028e052407380eb01260b2c06685bd092e23ec89d90ad0b8e091405a82330ec618e419b89468597008415ac0c9088a18b42de427790a606fc0644237896e04f4266847308062fbc07681b10e3e1c8c39086370f721f6c6e5842709ce1a949194223804205fc25b84cd11360aa439087db021a063e23b85bc821b139c1f885bc81c30f14081813f060a145415f824b041d031e39082ca80b7100c39f402180421b3c22c88b706e60e642e180c701c2016c2728473021a063c65f8d611a2e23b4621418f88e6063c1b08c0311e2342a0c7c12d18262fcc11b8c3a825b04b46ad88f1191104b61e285150e5a08e4390860c821b11cc222840b14ea28f44768a5280b70c9c54d810d025a063c33d81a91ab230446438d61230a15ac20180ed0e460e8402d41a9878a0afc79691b5197e2384621418f9476294453988ed14c504b626684e705f21f6c081872119ce29cc5f78d60821b0c9c08683e707d604b467f8dcf1e5a353a096c4b914c229c44768a38821b2a6c26684e705f21f643ed8103236a1c843fa8c8506c22924644918517d5038654d844501c211cc2dd86e70a462a1c4788c9a81c321cc17a40c780420dcc1cc8a9b0b8622dc22c86cf099a031c070810d031e139a086c44508e61ad45998b0915ba2bec35e8aea81c31f6c3f087210f2a03848d8867101da181c59940e1941e284450a8a13057e13a2063c02107320dcc3678a9b099a21cc20c84e70fb61c843da40b188ee04b2022c3c5236a1e3c398875b0e66040c1938239039a13a403a8223091a3e4c14a84e502d5008602283fd0d0a037c05886e1018e0b3c19c84570b8a248433785030bb2126c248849d09f20384086833f07920f340978509004219f40d440e1a68a159432d812f0a7620f2063c0c701be1a141fe84cd064e0ad439786f701c209dc25b8a9514fa2aac081812c84ef03842668327056a46d43ec878f0e5e1bdc396872109ce09dc5558c4b198e16e4274808f17960af40dc427787d6188c6aa83fb02060d2c6f140e1888a11dc7d383fb0c45031e06f8f4305e228843428af301be2b9411c813d039a0c945a183fd099a1114596847707d6139c3ec87db0fc21d5c39087951ec613a404782bd018e0ce42e2866f0a06171c16d92931f1a1c72063c1b915a502c602280df0162037c34283fd099a0384167833908ae1714490866f0a0610642e385d9093613e431880c7150a368c20181b119e221ec284812f119d031e3cd81e709ce10d41f58eb11b22325460c87f5018e195a0f3c7d90fb646d439087f504ed038609f80df0d0a0ff40708a85193236ac60e8d411d620cc40e686a302060f14396872f0dde1bdc1258cf107f60d2c6d140e1827e1e6c070843507d63ac46c88c95183234f43518331039a1fd439687210dde16e4125808f19da2e8c16a81b9810e15f42ab80d681c31e6c0dc8d910d4603820dcc4cd08ee060427381e71901038609f879b1502325460c8d3d1d620cc40e687f50e5a0dec377841904960fec67640df87fa141420240b1808a1a1458b8ae907fa2c4c56c81cd142e04f459083170f36133423b83eb09ce1f643ed87210b72023c0588b050672115c49085030f6a1bfc284812e81631efc59086a3099a0cac38e824b0e920fec58c840306960a6422540459e9e02c402280912722197402181b90dc2131424540438bc21bd404886652722087c19d86a909060fec33c831f03b2289406f88fd01c2010c1a241b9808a4e4410f81b9016101160588f4f099a011422b83db0dc20c9c26282b506b21cc423b86f91bba3754657839102dd0f6e7a7844510e60bd423b83bd04e2325411b8d3c85eb133427387d9236a0f1469f8c81037e350215ac3c502a6324405b8d68843b1f643ed91b50e420f142f4404581623d3c222821d056a1b8419384c51f4e0be41ac80ff059e0ce42e289210cde140c02285ce856b08740588f4f099a106443984e70fb21f6c8da8721078a0f6c16783390b8a248433785030bb2126c27c804501fe054419882778d0e292a022c2b70aca0ad402282e505ea09dc10243db90e612d46a0421d843a1b847a784cd088a3e9c26284e70fb21f6c3ee91b50f521efc39087a50f6e) (q (ReplayFast.packedGroup 6 0x51c38f8725236a1e9c1e285d505ee05b46a0414f896e11140a1814f08e61b9c0a48c9b0b7e02642dd414f896e13340a7813103020fbc0f384e6830335046d18f2d19e1053e43382f48293111423985230dce05b464d4143899a12ac58c847309ce1f6c39087b502620eb40414133949603dc022801f150a285c2df816d11ba026451a411b9b921a9425b813d099a111437d810508062fbc0c884f101da1c7c391872101fe18c43c487b90fb6109c27383e3073a1b042648e6904ca1aec0f582e51f5103de00f81331b92046c6a48ca1151a01146d48b1f0af21fd4360872d04de03dc3744133803e32845468045099a111458f810d0a39046e00f8a8d027a328402284cd088a0cac58f83c502061cb439786f7021a37243528661029e36cc32c870b19f23c94612410da36a1f643968721096e04344338d9d09ce0aa4082870b1849043613981311b662fbc67c40f78e422fbc37d40eb83de1ada06dc2490e06078a049ca8501ee47f40f1408984420a9a022c01f01120114371809308ee37ca049c045003e00a42b780890dc638dc67087f5236a1f6425b84cd0a490116044801f0a5601142e285c70ade371c651843f0fea02dc39886f906d61b4a044c01f0ade1b743708ca11b521fd48da87d9012611dc0444093803e00a437084b7099a0e542734045803e011423b809301b61b8c6f940db808a11dc00f86d28127011423b801f0111011600f856f00620f14396872102060cb40228029096e0be406d80930dc646c47b18ce101ca023c1b786ed05ae00dc2418d3701c20afc7dd4093803e161a02ec01f0dc212142954045803e00a425b852b0ade017402285c50b8e03ac36e86e1012611dc6c740eb8ade1a2c3718ce1035e38da049c6dd0dc232846d481811b1d011600f856f0126007c2b78029096e00c41e2872d0e4216e40478103065a017409e82f907c6036c2c386e319c201141ba836e81b7007c370852b006215bc0818484812711dc0448df30dc61912044c6dd0dc2363a040c4770909017645986e30dc2319a018c0310dc6114a018c41d1afd00a646486e30dc22b12011c12f0c3a1884010c5d911bd007e0108023003e00a401886db0efe234c32c879d1536133416a811b0832197402e808107c6139c3ec87bf0896100c60f80e71b2d020616a87f108322a6c266844510e620a427387db0e42024c297405d8a1634f438f91b5078a2c4a018c0ef0b161dfc32688d30cb21e7454d831b099a111402e82d5023602041f180310d4211c427387db0e4246c4072854704aa1a041a88bc516de039c5df4081810211dc04082d50fe213342228829011238041f580938caa04cc344807081130fc407384e718ae050c6264081986e375c1ad8dde80bb1dfc3ce8659099a36dc6d08c2908e6039c6c940298046007c32c879d1536111401486db15062a1c16a811b0fe22a041aa8a8510523f2438640298046007c46986590f3a2a6c01084cd156a2a8c53f8473152e0fc427387d9236a0f14511401f804600a475382e705c6099c3258fe1098e024c36d8021088a120c221801f00ba184c30b91050bae102416b8681045e020423b8bbe810321e45c3405d804200a401184c71fc2099c32585a71d4e110c241801f05d2166c3538445220a126c2518409058e1d042b8861e8053024c36d8021011201741fe83e30042008c04986db005212dc266804f09ce39cc18e80510b5e0b743ed86310c7e1c8406d8f63011e081c10481d5015215c430c80e30ab20d440c3808100be00ec09a834101e90176010802301261b6c014805d099216b473486b70c7e022431880db01d60fac69084f11c4d03ae25b84cd09ce1f6c3908f63011e0f341c980a90ae2188206dcde509e2341a02ec0210046024c36d802900ba022623b84731bc9017602e84cd009e02241f8889e8113375c1f38dde809f12dc27387db0e4246c43be804f1a2a039c606404f8ffe180c62b4029899a29b455a8865096211cc20180eb07c60ff42738aad152e2a8c3ec87db0fba0e441aa87a90f7e1e943db87a107520eac1ec87c90696112c2138425071e14842c080290a92022402780db0c6a197a075ca6d01d616b44678a3081d72ad42018473099a2a8c54b84b107e20d5427387db0f6e109c212826d04d6000c8619151026a45e2073c4b71121024e04980230906007c75382e905ce0b8c133859b0b4e162c221864b1fc2131c02686a70042111407391050936128c20482c70d021d042b8835101d611dc1388c1906b60ef2075c61f045e21e45ba40e788863f84263804d099a2a0c54084b308ee0fc4273821d142d024e0118093099216b435b83fd0382233c51386310f6210645d48403036233b41b08cf1030222f2049c7b10046008426684190126039c10080510c6221cc27387d90fb61ea439087b70f321e0c343810d1b46174c075410d88062fbc212835519dd03ae6d188fb1b2d039e20c84cd11461662049c4190f6200842668a83150e2a4454083f109ce1f643d487bf0d862a1202ec201095100e618687f680470084222805d05aa00e4010805d02fe008c37086db096e133417e847301260dc419385bd080a387c07383f111d60be404780c902060bec0df8d8305120f7a049c02105fa11cc01186e10db6226c0498e1f004600841b883270b7a05fc37086db096e03241f5818105f2) (ReplayFast.packedGroup 6 0x36543518526803f04fc0688a851b5607e460e4019963636f45448c9d027e0cc435180191b32037c61085c90e5a1c847708bef049636bc22b8d44803332746d285c9002b02dc39886f90f91004e00c8015003e13343f3805d0dc61b5c54884b701721ba467e88410cb2004c1fa86fb0cfe11cc27387d9236a0f1459140b98032007c3f380b90e16017437186d7152212dc2da810504de364c33f847707ee0dea082c0190dc61b5c00f8895152221044778dac8173006402e86e30dae007c12f85e50265017600c801f0fce005402e80b90026196400f8019008a16d408286db064e39340c18d80820b11146e481050df619fc19a84fa8173103c67c405d803e006402287e700ba192c24185b5017209bc08c86db1b02117c32e8be505ae2ed208cc7e7098e12dc6e48d8f0cfe0cd423b83c502061984396816b0e4210042b38f6a8173007c00c805d0fce1c2c133858b112a011405c86db1c3a03ae1ad8e388173007c00c805d0fce1c2c133858b112a0114420835b1b51017600f8019008a005426685b500ba1b6c1938e4d0322060c5f780ff1b021c7c8da81530156243c5f2405d8fce372437d83351e5a19fc167811a8097160c6c74045958e1b6c54640198032012c3718045002a007c040870f19e2297c22484f719de23bc5ff401980961b8c3d88045002a007c26684450032112427b814d10ce017405c821d09ce148c37388ef0b7501763d884cd142e2a1c10e836c80331b8c3d886dd099a11142b7870f087e3e1c1f784e70fb246d47a3866f003203fc242404b808a005400f80eb00ba026c040810d1602112427b804a81030cec03c87450a12041c29f891a80bb03ac02280150676007c266844500ba112427b814d0292012c4f980ef0c9a142416a84910bbe4ea202ec045002a0cec00f808308e6017404085c50cde0b3c2f1810d00c64cb428481a301c61a6434d8119159d04361708cf880bb007c2b780eb096e0cb408182f900ba10aa075c045002a0cec00f8a6b00522a344f986590ada12445588a7b0d7e11cc191865d04d2287a058c4b7070102066a486e11afd011600a8045096e007c26680810dc602c4224814d09ee219c05c821d09ce11dc0758d411a7e23bc60740eb878a1cb4390850a81732c5458b88ef15b102c604086dd0dc6005402284b7003e1334222843f07de02c404d8db51f0e02e2058c0810dc6007c21f83ef008a15bc36e84b7088a00c42f3832d05f211dc3694081802a011425b825f003e133422280810892053427b80eb030202c42398bef1e5a1c846b388971abd03ae27b814d0892192c13384830b1603ac096865d021a305c6b3835b1abd04362668445078a117c086412d89ee11243758fdc81d72b8c5a0835b167102c625b84cd088a35b40c08c530f7a381a040c015003e011425b84cd010200c404d808308e613c45f786370e421f6c21584e6810711ac3708e4a8103007c2b7832d02060f1439786f701021b8471b80b11be502060408d8e808b005402286e3003e00a44348a17089205345418a6f09660cb408182f908ee2a02022c25f002a007c50f8aa9099a00a45468449029a04b446e83dd14f619741c883c51fba1cc42e38596802b011400f80830dc61b6c00a8ce3029e03aa0c1c473096e1b6c7968103081e0be41f08466829f1b6c00f86e3158e19643858267081e22542c582390ad638741378d810a2a16d2075c015003e020c36d86e31c722b1c67184cd1c9a11cc2da87f5037e1cb470e872107c22fbc207404b9a2233ac3de8c08802b020c3718045003e012c2e282cf124219bc2b688750b8e12445da80eb0a3218c407b814f002a061c1b081831999005649084910cde0b3c2e2809906d200542ad854f056e20fc1a64187830e060c68e818f835e30220c3ce23035e314a0c1c47309e1053e2228b47032613c458040f78dc629645548a1f01a2237404c83c3032a290a025c045003e03dc26382730e16192c1338ea70906012c17192d10d9a126c882412d94f6287c22f8a6a81ef020c3718045003e1334222851901ee053c09683ad013206040c18d111a3a1cdc6924183899a060c2398f2d1ace06fc6af41839ada388c7038515057e092c05b80d1042e067a0c0cb4703262ce458086770171053e5788c8f06c23cb4666412d825a04c40a781811ace06a468e41818fea1cb439787210dee060c67581811a49060e5f78d6d11da314a0a7c30910ea2c3c5a3850116020afc755412d899a11140a4812d029e347462482c11bf9053e26687f50e5e1bdc0a78473037e357c0c0c1030695053e62988f11c0d04b609681a91acd04b63fa872d0e422fbc0968c52829314640c98b390cee3fb440040f78dc6133453d8a5915522ac450f8473037e237404c813107861454535408381ee1b5c041801f008a32942da81439b5a16fc0b6884101322252099ca91096e133437d83b50f31020e07b8045003e133404185c5059e2484337856d09222ed407587b1028618c4099814f013205240c084e707de33c42788da283031f6c0f387210c0233c20a7c2cf0cde2ed409987b1124212442b685c510ce053c1b4855b0a9e0adc08f834c829f13340a48fed0b3104ce3d884cd150a21a454381e706d9020e07b8045003e04cc25b8445029e131c139870b0c96099c75384830106012c171830325a21b3424d843d01ca))))) (q (q (q (ReplayFast.packedGroup 6 0x387c0bf804d1136074402182fd06e21d0c26781d70646120402e404d89020d6c947858b05ae4e3c2be87110bb62022021c03b002a05fc06486e10db6387c1f384cf009900ee00f8015002600ec06382010382010c2d985fd19e633f452f8cef17fe13440738cec80870b6467a81bb1b3100ee00f80c70382005401d85b30902010c058c35105ae4e3c2be819b101e20240c284fd03d9010e513912910e62ea43ff8ba28077007c06382010382097c00a80131b7e0b646cc8c2115121a940588d4500863694197835105ae4e3c2be808707ce1c6c12085d71b5e362c253919b03c200ea058ca89027a07046cc82011842025c35284431b5e461439287290f4e369405880df882a0492063c015002622fc24080c700730ff401c82d7271e15f41798808818f005400988bf090200e41a8938f0afa021c2de92ad01730edc02f405d80ba167c2d582b101721a5c32082150fbe031c17180d3241d031e0668436817315c41ae80a908aa0bb4619405d803e07441c883e7040a081c171808f0d261c7c8da87a902a602ac12982328007101c00a801f03a21d8406483e70902000c5c580c5087614f4320863d266a124410a82e30012475c15781aa80a32dfc7b54003840e034c001404d8ffe16f201cc0150059007e00f80150f1600e436d86e100ba01341b08ce5192629742d9805104960afc5bc8cd0809b005401c86db002601ac00f805d03421e2c240804d06a20b5c9c7857d010e0ee434f82b1076e186402f85c71bae2cbc0688dde809b004c035801f00ba0054016848100a216bc0268e730a5218fc2498491018d017601c86db002a007c3c58481002601ac06f8b95002a00e436d801f0f16004c035848101be2e1c00a801f09021e2c01c801300d6037c36d8b6f002a00e436d801f0f16004c035848101be00b42d98ba1146201745e94039803e1e2c240801300d600e405c80510b5e0134739863f0926124423283510a52031e0ea80a90afe15c43d786188173007c3c58481002601ac06f8b89002601ac00a801f0f1600e406387150606120406f85b30cea2dd400a8bb3159a2e9c35285d30171031e00a801300d6031c1b08cfd15ee33bc2bc8cf081cf11e407340c7802601ac00f84810f16037c5ba801300d6007c240878b01be2d845d28015003e1e2c01c85b30cea031a06fc35105ae4e3c2be869f0d4220b400493c0818f2e5c0e68bb31752289c35284a68073005401c912906e20324009806b034200543fc885307ce0e4405b91ff0fe900e600a801f0f16214c009806b007219d444d817f027a0dc4335872d0fea032200fc013003e0ff400a80190b5a233c02186db17b5010e0098baa803f004c00a801900d6007c36d8cd91a5e384c5a88abd018e317c38584a90086390a063c239039a0c4c1a78bda80870f8c3ff8dea803f00540098dbf193a36644538b1a803317d42f54015802a004c9dd84590d0a157c10f80190dc231747088de9003e3e8c0738aba803f11640214019802636f46cc8da51842164c1ad8a88802b004c035801506c2007c45b8373003230146868d1914ce23c457e401f802601ac00a83610e92007c19880650b8e031c3708d1f016e1fd406887311a261d6c06f83d31815031e03283b30b8e11741b084d319f6297c67881050fea33bc39683fd0e4202ec0478b8905ae06e200fccf50dc234b200ac01300d6005445b83730732170c54d8019003e1bc4314855f018e0464096871f0e4a46d43d3811b196a2fd46608c8b199202c404b844708361eea08dc7f5023504b65f78693189e025c701411b9bf231142888d628233295451f8aa514ee08e421640c78c522c2c59a8aed15be144450d401f80d62c6c54485c9258e166200cc61b046a0bb417186c704c609743f7401580321b8400a866d08ba019411a85c705da0b8c17783210766007c06f80c70232324452d8ccf04960afc10d8169271e2e1208cc1190236312c6b4805d1c49046e3fa872d0e422fbc0d78c54823329140d78aaa818f2c445a48ae515e6288402ec2bf018e2fba00fc6e1002601ac02e811909a6046c00f8a5b1976333c1f3887d1105046e2408aab1ad2389412582bf088e086c31881690d2e1d2c9c7882e82332d2434e8b431442133c3ff8b2c80bb1b8413c873d00ba324452d8cbb17f6333c663824b057e0d6c14281e90389017600f8aab1bfe312c2888d68803f1fd4068872d15423abc704401580321b840098b4f19ae005470880df18ba38b411c87f5032a46d42e3878f0b8a13a415f8d74802b1b840098e2d002a1fd200cc2790026006422e8065046a171c19083b3003e037c02e8119151e328c6d588031b69046609f86a30172292c6408c9b0d0e2fb412580ed0c6e1c7c39187290e3a1db440f827503ca182205cc13f01722a146a08c1d1b46092c0e6872717dd02e609f80b70fea1cb439887210eb602e40e68ee10452092c20f40b9946a2fbc60f405d84f22ba45908ad9160a285c0cb86a30949007e009801900ca0ecc11a83210b8e215c22e806b003e017405c81051506325c4018d96817302e46d5410587ce034443e8a4b0e3e1a1a05cc3b3046a0c8417782e308ba19b42708481150a35046d18191245e03fc15e8469014e1a7c20685770cb5017642b8b19142e2c5458b83e70ffe2c4a00fc73b00ba007c5258c9b19464e7c5f6405d9b3e) (ReplayFast.packedGroup 6 0xce001800117bd001e00180010a56000c06f928d0006138c7358483010e4e3c1a8857d03161c6c05c80050daa24346be8d351caa2d5c1258162800b0ff49c78007090604247978051006600140978409095902e600180b91ba1037e00184830002037c0718e5c81cf000c6998083049a35ea071c00300020e6c5ef80030002021c9c783510afa1c6c05c8dee81bf000c241928d00060b5c06f86d51a6a397c72a8b571afa15f4617845e81bf000c36a8e5f1caa2d5c71a828719be03246f840d19202220a064c4d90fea0e441f2888880ff000c03f40c780062462061c46307a902ce9d3829e816302cc06180b111d20dfc8bf40b187163d9a04cc0031759024e0018ad08107000c756407f9d6a2d5a03ec2d7082d01ee1dc80f480d704fc18886a304962444227405180fe014202ec0030976100c23887131b1a0e7c0af4051833a3b22027c0031c69012e337804a809b190c3f2404b8672171443d80630a1217642be84eb01c5011616688c080871a8434f81c30fa21d9c0d683d1027100ee2f182930aba1a6a01cc13f0d0500c634f86a10a7a01da013c66d2441007e03285d90c3613842bb8365051d00662e285d90a060b3c337833927220d3417f857704b100561828ada8027104c2c486f28007000c00a8019003e1b8c36d8013004e103c1f080ef05a2011470e858b01d62252013c015004e004c00f86db0dc6006400180450b6a38e40188e4d08f6013c0728ce3074e46c2018c4d3007237d2013c0190902005401384c70c96099c2039104804f007c37186db0006004c70e8e39099e01144358e4d0ffe37d2009c01f0dc6006400a800300264eec032806b0b8e009c1b08b011a3a03446888099031d009e00a8019004e019411a82e3055a153c2ac866d090204744084027802a006411a82e31d4e007c3718003277621d403285c70902009c07f80f7006206447038ccd01a2388a018cea716722d045a38677099e1ffc595401f800600c400a801f08fa211c09e80190dd20b4444a8841225200ea018c01f003200540018013277601ac67c8cf1046a0b8c7538af709a601942e393bb06c204140b68cef01322ffa00fc003003e00540218847096e097c00c91290b6a013402786fb00962fbc36b87211b5a1f6c1f78030809f39a432582671d4e11ec1b182e505c60b9c07986470d8e10da025c003003e211c894825f072a012a026c13d013222540268dc9194218bc396872110fe2fbc33f826f0df5013636b814309e9010e00f8003002a010c38586fb108e2104259825f10d644a45f787210fb600c601884e68087000c00f88471082005444a85b5225204fc01dc2a90e421f6c39287a70e52025c259886b09ce010c6d4803b06b618ec37d404389661b5c2c8818d1b5900ee6e48da90d4a037a018c04b0dae3dca00fc019046a0b8c336801500ca1204013801f055a153c08e401f80320054240802701fe08d41718ea706424eec0018867003e00ec0188d9703222c5201dcae90322326a018c481004e03fc11a82e31d4e0c8433684e10062064403e8da28063215c03285c704be2c5c3da83910e3e00a63d483d8803f215c46e801f1495009e11a82ed0d8e0b8c336806502ae16dc32486ba803f285c0498a8c8033005400180130882007c00c86e31a5601ac0778131017e2ae42c58851118e316a00fc0130006110400a80190dc6007c4288e2b089233541398ab91c7e2fbc38f91b50fea2d3200fcab9003e335427b814d1c56316c2fd8d7306b6092c15f858b038a099c0f4821b1c7d007e55c801f18b61c2c5a68e2b100638fa00fcb4d11e238aa00cc0130006110400a8019013230842248c9d1b7608ec6d285cb032a2c6a00cc003002636ec220801510a22a243808c9d09ee36944778c20802b000c009852b002a4eec00c806b021a1b8c3874019803e000c2958013002a0064371845d0062042c0418029088e18c405382d706dd007e001852b002600549dd80190dc61b84670856f00ca171c24c876480330064001852b002600549dd848f0ade042c235802917de1c7c8da87f5087d0066001852b002600549dd848f0ade01942e3876501a210fa00ac6050dc61b8472b4003802a007c01d86db000607041008019004e16cc2fe8a6d1a4e19ec6838d2108f2133c02740278032005400f80030382080401d86db002634bc7098c5f01de2af42c588ae8033007c0018201038200ec36d8015003216cc24080b11462010c01383a5189a315c61b83e70ffd010e7058e011bae133c01cc3eb0ffd009e04b82a90e4a2f345e98bbf0f4e1a3200cc25f002a007c001820100761b6c0098bdb06a20b5c9c7857d050e1b94043819b048235dc8f582bf01ea37aa001c013002a006401d86e10db6007c240876103ae032419184cf000634ec41982d50db205fc1b887d5156608542de854107d60be427380ff0fb21f6c8da872102a646c405580e5046204e4043807b0355000e00a80130032120401c803b0db61b84009801f002a00643b081d7057e16f4001835105ae4e3c2be8087255a0edc07a4003802a007c01d801300321d8406486e10db6387c0bf804d1136010c17e8371080e0e441f3874303ae0afc125830504be120402e8169171601440728003018a10ec2cf82b1058616dc01380ff11c602ac017405d802a007c01d801300321d8406486e10db6)) (q (ReplayFast.packedGroup 6 0x58e0018aae82c3000c5e7415780062f020a9c00317b9053e0018bb8829b000c719414b800638c20a4c003154d050e0018da68273000c5e34133800632da098c00314ad04be0018cda825b000c64f412580062afa08ec0031c89046e0018d788233000c59f410d80062d52084c0031bdd04160018dc481ef000c70c40f580063982077c0031bd903ae0018df081cf000c4cb40e380063742070c0031955037e0018c30819f033c05840d185a60dda064c5ab1d9903060e88ec723a502b60018dc281130a6c119407b8d561ab4054406b85c64c7a028c0031cc22b0c6be8d35092a392201cc4d5080611d422640338006010c58e80011b861a8c67b8a8b061e36e464f83310092014461181cd006600e46a340338006369c0018c23039a0cc40008dc3098604f405b80331b8208ec2c78161091100ce00180011b86115c6d88637080600ca028c003193e36e458e8da700a2351c0358003016e06846cd839111e63632028c003193e1364028806b9b82000c2e580b70fea1cc437c836b1b19014600180011b8633dc22b8019034236c402e8d9a8093000c02180011b863714368800300862a2c6dc8dc10092000c0008dc30986014202ec4030c6e03b409e847100ba158a028c0031b8a327c58e8da70342366c1c880ad1b19012600180431b8a2c7464f83310002370c67b8a8b061e04f46dc8c23039a01246a3824b0206198443f806b0a8a1ddc04440498006010c6e08a8b000633dc0008b1d193e0cc41678c231b86130c187813d1b4e1fd40fc872d1b362eb440a83fd0afa1732021c0030002005402180471a66394c5608b550092020c6bd8f0b1e5a145432e8e47047a120c66e8bdf1fba0b5c01d4049800600040248cdd02f62f7a024c003000238cc00180010b9602dc3fa87310df20dac6f740478dbe0052021c003002a17c40a540158006000400380151a66394c5608e5d16aa011c0218e32808f000c19380011a66020c6bd824b02060f143978779053a062c1a88bde8087000c22b93911c8e200c66e40158006001c7808015157e39445a980031a62011c6bc8e3100860122023c00309b20c9c3518103092a038422f8fe91c8a336c32e80e509060cec7ee86bf05260de2021c0430136000c24183390cde0b3c7188cdb0fea1cb439089210b8a4a2c1a680bb10da126c15c854f011e039421d8775040e011c172827b056501260018d31061631840248d790496077c28a40498006318418586a3059e19bc19c804919b605ec5ee4049864e02dc3fa8239039a23fa021c0031a62391431b8403036211d46f6401580063c043518007002a29a40018aff1a52346c024848308ae33a41e2872d0e42010c10f80c100a1010e0018c070552343c34286b9008608aa024c0031a3634a46918049180e087c0d080518d72343c0648d028093000c20184d9009233a41e287330e6a049468786850d7202dc03a4049a722171434886b8802b000c0038f010d46005455b8a1d00922abc22b8a790006038422f871914ad012600184030c6e12ec26c86a3154e012454e8391120210c440987ab0546290410f81f502de295a024c003064e0c2c351868507fa068452b8a41016e08e40e6806b14f20b3c33783390a0623fc01188e503c5005600180070092115c22d84831e020c2c3518051169638a46b882bf049601ec706839101a2316410f8cd31bce1fd41f2872d236a0e8c377878f04260052068c0030b26025c40580b917a901ee00186850342334c01e8c5880a3000c003804908ae116c24186a300a201ec06881db043e037c15f824b0206038428a83c51956330c398872f07ca0e4437c877906be23ec14e80b50521037e0018d65191a03246a940d180060c2c35180d10496038428a845f03be19740488bf681a3000c60a8593012e202c05c8b9a80f7000c1cd845709062c3415f80d115c2087c5948ad1010e0b5c9c783510afa0edc03d40d18006164c04b880b15a202e6318807c80a3000c22b84831e020c2c35180b900a2357412580e10a2a077c65b821f18790146001830b0d461a140d0804300a2092c070851503be2fda028c00300a1010e00182bd1e2615f402140b980062cdc586868503422bbc01e8ae08093000c02480b91c7a2d1406f80d11ad5037e001830b0d46092c070851503be332c10f8c5081a3000c7109391199603246f040b980063c04001939f01a22d2c7148c59043e02e2068c0030c6e03b420180d101be11847968bef1aca1ca42a940df80062cfc58684d50dfa154a068c637006501260018049169638a47068e3d0d0a02e65f783a719a5012600186a300922d147108e050d0a06846658c5101c206bc3958d6a8093000c07686370806012459b8717036235742388018809318dc34283fd034200cc05c808705ae4e3c2be88cf0aae012406b40b980063c4c24a8b0d00a332346b2822b182900ce00c84710361001e0018001000a001c0288d331ca62b047308e5d1c2e391c19483fd16aa2fbc38f8033236a4e3c1fc80ab01ae012446740518006001436a8d351586395472484030c6e06c423a8df0800f000c0028001000e2b047308003000234cc00180011ca6391c20186a5027a135c71986950249001e0028003097e1a8c78086d51a6a2b0c72a8e351c920e4406840058006000406f80071ca6398472e8e1716aa039c01984e30009) (q (ReplayFast.packedGroup 6 0x5fc02183550766058a05cc09b001e03e4208886d0e3e46d405c81330fea08da05cc86d0e52207c39087910e461db438f91b50daa0c241a980b9021601e407583550401042e1fd82d50a1e012c07983c504220d5411040f383f20d5411540b98daa0c9c05c804309020ecc00f866d00ca08d40138697049a0b8c17782bd05ae0d0c0db863d01e502e60218001033e1e2c24082170a2602e494740f98002091412484ff0e3e46d407c401d86a6000403c801c81f31fd40a640f383260d5406f40cfa5261c6c16240c586a601e40bf835502c5026e007800101361cb4390809f048213fc122409f8dbe21b4092409b800214ac007832706a6026c03c804308da03fc0a884dd029a1b7c0a5409b800214ac04d86df013e4eec051c12f0fea052a04dc245003b08141aa8108801f000405681b90822003c10483550361003e00080ad030621b4394881f0e3e46d418b8353003a0a8c48986b3032e06b42c5800f019e0414062877b0c9e1904055809b0145033e05181d10bc207c40ad400f825204ac07c80f3001e193c32080a30c8e026e0e8821504661874069806a801f3ffc34d86a10386154400780a90ce6028a00ec001015a060c436871f236a0d4c318801d0a5603142418129014e1a6c0f3866f033500763188001015a060c436871f236a1ca409f83530146050c26e855308020314095843909224ebc03e802c800b04641a98001003a02b41208309000a091c295809b0492053400085cb0fea1cb43908147090e0e8c1f6810881370004056824106120c9c9dd81e10086118403c8205097a051c38f91b5078a054442c821a800b00741a981f5038a0004056832701ea0424002809b0cba033c10d810b05760784021810300f21fac102410b87fa1872067c3fd0cd20cf204dc001021202b412083090136078402182d500f2081425e840308ea051c38f8723236a1ee41e28429019e086a04dc00103ea06741fe80ad04820c24240809b0e3e46d43bd89c3015603fc40892ad029a08c43fa824881373ddc0a284af097a023c10283c923ee04540fd4005800203d426f81f5033a0ff42f880ad04820c2419385c701361cb4399872110563ddc0a286c5095e12f4047865d040a0f2403c8483000a101c24e87ae8137171c000810909be02b41208309064e270c07f809b03c2010c1e282d500f2086c10284bd080611d40a3871f0e4620843dc86c508521974067c6310a661a6a04dc5c707fa120404d865d05761b141e58825011e3a2a04dc3fd03f616dc1e383c90c22033a00ec353003a026c08581c50302130c18b886d0e3e1ca48da881f03ee098c36a82610b521674126857f03d6084a130c00107fa0982131c5c7038a06044368729103e1c7c4108317098600041fe810509be0cd4362865d049a0986467802c849b162c30886b30c621a6409a8696838719a433381c28427085c0efc3c503bd06060c186d5030107de0008353003a026c08581c507fa187c2be802c838b0ff434281c500660b540ea81ef83de177419e41d58cca07520f7c3fd00450756321850904aa1a64171857d0a3d07161fe848109c20194336861b0f5e1034011410b8d4604fc00081250a5606b40ca831710da0c9c38f87210eae1e4404f93bb08ba0194097841d0b8e073411c84e9051a1c7204fc12510da1c7c8da81ad064e000404f852a813700040fa81250a5606b443683270e3e46d404d809f83ca005426c83c505aa3fa4382841c813706b4000852b014a042c22e8235023a107417784950352473c0a9401d86a600042f886df0a56060c261831710da1c7c3928729236a1d4c40f801d013e026c0f393bb014704b43fa814281370f1410e89210cde4a2c0a1849d0fea0f3c096858b017a026c0d881ab02be082204fc5f106a6065c2c786b3013e079c1e2821d059e24842e2866f251612740fb83ce813f18c4085848100ca19b405382090d2e04a420d854b21790076047809f014a028c0cb858f272a04b49dd801d0387079c0cdc3c5043904660e18445000204340e081d7008621b438f87210f7e1e44000810d0dbe01fc0df83fb05aa084c0ed840306a60d5423a81d503ea1a140cd8119049a012c27484d50072071414b844a8387000408681ef0382075c36f81bf021a01fc22e83b3038a143c1098495038507d605285b107fa0f2a001c00303e90566001815882f3000c0bc40178006005a0dbc003036d0006001800084bb000c78042598006116a12bc00313f1094e0018bf6849b000c577424980063372123c0031cb909160018e168483000c5604237800637ea115c0031c7908a60018a788447000c6ae42218006354a10ec0031a8d086e0018d7a842f000c6be421380062d12108c0031ad508260018db0840b000c7234201800639220fcc0031bcd07be0018b4a83db000c55b41e9800638320f3c0031b7107960018e5083c3000c72941df800639520edc0031651075e0018a1c83ab000c59b41c580062c320e1c00315fd07060018b1c837f000c5a941bb800625da0dcc0031b3506c60018d8c835b000c6e041ab800633da0d4c0031a61068e0018d32833f000c69a419d8006318a0cdc00315c1065e0018c22832b000c6304193800631420c8c0031701063e0018b68830f000c5ef4185800629020c1c003151506060018ac282ff000c549416f80062a720b5c00314d1) (ReplayFast.packedGroup 6 0x17c401c86df038200ec10e832d002e065c000852b01e604b402a80650036079a02ac5c700721b7c00b8197025a073407985f1038200ec10e832d0b1e01f409f86a3000214ac0a181cf016e089c27787850eba079c399866d03c60a64005403b803a00e400b807d0dbe065c2f881c1027e1a8c000852b067217140bd866f0286171c079812d0662073405b878511fe036a00ec5f10141006e2778142802f17c405085f1000214ac01c86df002e04b40e093bb08c2079c01481ab0286074419d817b043a092c0818183010e05d402a85c70bc60a9403b86bf093601d4067810f015608b40cc801b0392007401d820901da11d45e8815e803b1a3c090825b0246007200dc0870bc60cec0ba80770d7e12840bd93bb03ce00a40d58173036600c434c848300ba059c8de81b9003602944114055865a074419d91d704663f740c580ab0cba1f4c0aa4017841a17c401c86df000214ac0a185cb00aa01643078017010e06d4074817106ee15540a3874505721694104807507fe14dc3d981b880ab000401980650cda13840538481004e0154034854f2406082a02cc0390dbe17c40a185cb041a028404381b501d205c41bb8555028e0ae42d2807507fe03748a140398be200042958083007200a407c8073030d00e601c80b9000202ec08640398be2000429580830676142401c821b0b8a19bc09382a5022a168a01cc5f1000214ac05693bb00b2020c0408205029a043408183c50e5e1bdc01c807480e70004124810d0be2053403988d7014a072c8e740838be200040d1810d027e14ac0568043277611740328235014e009c12480f90436020c2a782e30c623e0c01e837d017205a429a40bb829a05b412440b38002057204ec09d00e9028e000802c80e301c403a405f80be01d204ac35500eb01d40d8408f8b3e176430e407580ea0004046810880eb000405d82d500ea0884084808f041a012c051408f81c21b549c880ea80eb02ec000810900ea07e428780a280eb076c09f80bb0002042435180e701661cb439987210ea202f4070814f06924e3c06f8169012a01d418380e30156023c1fe80d6817b000408480a30d0a087c07180df055205fa05dc14f0002042405182d70afa009c02140b3878a076a04dd35b00d501e616a8078811b1b7c01a40298b2a1aa419d862b0c8e074411680bf017a0c64458808d013606648f780c1011e171c01a8145030e00a436f81c0805300d420880290dbe06e2014c4dd006a16341f48391031a00a43d1409b8282026a051c159036101f61858315032d01b6000803500c6061c10d808706a24e3c0bb810d0afa0424956806d00fa017c32991bc80db11c4240848303c204641024063800200d403181e10436068c0568083090201b40c3409f83a20334069850700d608b2036c24b05ae0d449c7857d00fa062c0b4869f0c621974059813a80c7000405684450085008e2848022808f4c7407e4035806a0b5c0a9403580c6046c0d68323008e06a401a8133037e020408e93bb03ca040c1e0872f0dee052c01c80ee806f0cec15281dc806b06b4092803502a606fc02381a9013e064c031811b025e04f4085830b0d4621b405d80e5011e00dc0ca81cd0296028c05b806c813f06b40858035037e0c2c031811b06460d0c0be878e806b054c09980fb0676027c0df80470352018c08d81ad0646021c2d083bb0a124eec152829b03ca3f7411781030782197401a40fb837e049402381a9021600040d6812f002e08e40438195077603a418c817106ee028c0a385750e5a169439085691019027e1a081ac808f011c092406f86161a8c11c8f10808f06b4031811b057e092c12f810b06161a8c099813d008e06fc080811d08da03fc9dd812f026e083c0514063800214ac22e8063035a011c085406381f60944000810b035a14ac2e289210d520ce409380630cde052c0df85c70ab61284265806f0a1203fc193819502a206bc396812f0e420a942758acf01ca027a0c9c71f02fb46d40514133800214aa07dc2cd02a5027604e813301f641fa063c0c7032d05760c0824082b31b540754147863209543218280822f045c2a64133813a03ec1c3908081f70e2c1c4918e813b41f48c4838d231501ce000810d013a042a038c13300e201cc07d414582861b7c0a6413380e245cc1bf9080825309640968331038104662018572813b053412285bf049102360e9809d011a0e5c41c410b8002091a080c495083903ce0798197047a094a07cc0ad047a0922079c23b047e04b206ec3ed07e608da062d06722760e0c89740c3a0ce44ec1c6913c817300040ce405d8906017410440a180020dba04dc31906020bac0be80a1003901e61d8865102561f2c34d405983ca1b7c0f0401d85ca1ff2007c25505aa21ba002c00102320014007809b018a02e4079801d00a7091436a80f6803b0d4c1848327027e13fc260871f0e461ca48da876d003a1a8c36a815d01d60d541ab820100f2010c0cf844508c6013c061876102a2154c0578053042e037402c85130c660aaa00ed1b5027e000412b801d01ea042402181a30d4a137c3bd89c306aa0d5c22280530ec2053410d8391015e144c080878900b2189415540f3818a13cc9d7804308c20c9c0009391020e03cc12281e90a86088a079c327003a03cc7f4810302b20d5410840c5800209040c0816f018a)))) (q (q (ReplayFast.packedGroup 6 0x7c0338048803f01540378617076e017a007c3e307fa000400680d30c26003c9948019a51e0052007c3fd01a6184c10383b7001a17c4003803d255a4c5c2ac809f001220d42f74007800600042408007028606e405681050356079c26d805c801b0ff42f8800d0c26185406980d50192081c39c83b7001e006409a81c7255a008a00cc00d01a6184c1fe8207076e035400c803c801f00142f085d90066138423f840707ae1eba006c0d50afa007c1fe800d000a01cc17182ef037a120c02f400d8afa18642cf85ab0042007c00083fd004a0034166804500c2453c320800e801b15f402f800301a217c40368029001a4e3c24181ff03fa48bc031402587fa0edc9c740218afa007c1fe85f1057a00841bb805f0047120c240811f0066001c042803e804315841db936100ae072200fc0d500334ab47644015825a04140a181b901e20702007c019001e0254029400f801e0812008c19d04720922007c6d5040100360cf86d50355001601786af0026003c008801b07fa00543f88031000a11c43ea800b0046007c010857d0019008601280270bc20764379401f88e2007a002c013005e1abc007801b07fa00c400880150fe2002c0028021007200fc065834101aa419c020913d0c2e1a3c03a403f8382079c10e80190206434a01cc013005e1abc007801b07fa00c400880150fe200e400c914e80730014009802f0d5e003c00d83fd0062004400a87f1019a035409585c12256453c8358025008215f48af4031a5263d247ec85168043047c002c011002a002c00d83fd0fe2004c0118005218e45741a0801f81aa007a002c021000a454a010c3412266001606a87fb00090036043800d00bd006e008800f003600540ea861d0c421774010401b80160054008800f03aa00c400d81ef0a6e003c011802502ae058404a9131007204e2011c01300f6008a018c57d08de187c17985310e11006e01385850a59005616a80118006004c2f8800b002a08740e0820903ce3cb40d5400f8026087c01982d500f2003c00d80d300621424008403186320bb4035804b04fe167c30b80308037023c03b803f009a1a6a007c013043e00cc03c83190256006c007808f0e121f7a00dc0d30035008e10e81c10412079c0a180690259006e009821f0066008c16a83e308e200bc00183170692055c18c801b0256003c00882ed00d60a0c2c586310d66206440d87b90f4e058404a8906802310bc17d83190ba200441218806809710bc18c82ef00d6080c2cf861704fa089201ec61501aa017a017c5f1001601b2014c0710439006610480950371002e000800b015a004c0f38003002e4e4400c8457009611c4104805b0355002e00980172722012c0214003805e002c0c280b30052000c0258016805f060c0218761000708a40eb81490002002c0c2801702ba087c009813103da02dc081802302de0e44001802e80470efc011400b816600041208183011a002c114803d0262000403e403d802e002c114803d02d60834025c2c9009500f600582290306097c059845d0085002e145800b010100ee1a88035a55a0272005c00b0d5e004c0ae400b83ae097400580350d46060c0f68181007605ac12582bf054200f432e8091026100ee00580350302075c0f6810309b20fec0b183c50e5e1bdc201803a8103002c036407da722057203dc001015a06e40c181430722087c0cb803900b31304154914d00b101a605b8068804707d428d85d107fa08640118b8a80eb4504358913e807700ec22640738d92174433286ca80e31b5410b406fa41e0b8c8f7401d8e360072028c6d500a101a626e803b0806040c2f9844e80cb094418c82fb03a21654994833702ca080a01fc6a10d3e00fc30f406384021b541044059812e164c1d7405580d647ba01fc627007d011e17782e3013501061c28074807711d403a402b89ba00aa01bd3a9022d00ae19985f6804f0cec47e401180f6004200fc075018a1d340614013a77600ac1d98013002d006e25d84c302c5004e240801b0cda186c0d08037003e019411a80270d2e0b8c17780470c7a16ac3098041002500e61f28074805700ac00b803785ae13b2015c19101321084094801b0016019403185c702f2024c0c78139027e02dc037401b85aa006a012c1b7031d00761b38070803708d417182ed00ca20cc336801b0d32005c30d850c8037153c7aa80a90bb2005e0058034802702c403a400da38a033a005c5f101420b5c2f880010a5600e436f8017032e163c00e801b2776004c005802b0c16003404381c70e3644fa006c05523b1002e00d85f1000214ac00985e30b8e00e436f81c1007608749dd81e70206050c19d801d002e065c2c781bb0af6152c152807700ea3d24284800b021e458486d80b5015e0a54006911f010e06240cc908321fe044c01280d9011500ae7a4919511f24ee2009c0390dbe17c4000852b00364eec0f38143003a104c19d803b043a07047ee86650026182c2ff80752526043c8cb80ab0af60222009c5f1000214ac00d8fdd0cca197401c86df038200ec10e93bb03ce040c00b81970b1e0074230841306760cb403e801300aa0a6c21b80370156062c227872d0e5e1d4440a87790dee0a9c16f824b049e07cc3f1802b0306130c359849f0806114202ac57b0a724ee2009cfdd0cca4ea424e9149002617e42bd91468037) (ReplayFast.packedGroup 3 0x24007800d0016069a004c0cd01a6003c00680010c2616ac2cf802d000a4e0c21180370fae06940048107008d00561fd80130065003e006809f03220ff40ab813907220f8c04987f509ba2222003c00d00020ff41f1801901a6001c2178319001e000c06a80cd001a00041fe85f103a2019404f8055068e06f403692ad0b16104418b801f0256047c09a82830c621acc40991b50906120401f807f00521b540ef4007801e035406680d307fa17c40038015013e4ab400f40158042003400083fd07c6012400a80670be20444028806c8043003400083fd07c6008404f80188043003c06a80cd01a600341fe92ad0906)) (q (ReplayFast.packedGroup 2 0x14063800f0daa0032002c00500120052007c0f700b20e44027400d828606e41c88058801700040568007000206742f8806d00160924086814d016e0ff4122839107c6004401580f508ba00c406690a880170024000828700590026066815b03b219e4002400781a6033400480070016178402a400b800e) (q (ReplayFast.packedGroup 1 0x2640098042800f028c002c087000a120400340058006021c2be8351000a4e3a003c0030afa00ea002c03509060072001c003001600041fe800707c6) (ReplayFast.packedGroup 0 0xb80070002000c1fd801a80030014000802d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35345 : (runProg 6 (evenMask 217) (s35345,get4 s35345 0) p35345).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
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
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [51] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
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
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6507 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h35 h64 h72 h76 h80 h88 h100 h103 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u78 := (R u80 (R u76 (R u72 Z814 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35345 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3843,(R Z6588 u35 35),(R u1 Z3 1)⟩,⟨Z1140,(R Z4708 u112 112),Z1140,Z1140⟩,⟨Z2083,Z5434,Z2083,Z2083⟩,⟨Z2850,(R Z5795 u103 103),Z2850,Z2850⟩⟩,⟨⟨(R u76 (R u72 Z178 72) 76),(R Z4227 u79 79),(R Z6850 u35 35),(R u76 (R u72 Z178 72) 76)⟩,⟨Z1355,(R (R (R Z5138 u78 78) u96 96) u100 100),Z1355,Z1355⟩,⟨(R u124 (R u76 Z2278 76) 124),(R Z5521 u96 96),(R u124 (R u76 Z2278 76) 124),(R u124 (R u76 Z2278 76) 124)⟩,⟨Z3051,Z5986,Z3051,Z3051⟩⟩,⟨⟨Z524,(R Z4382 u100 100),Z7539,Z524⟩,⟨(R u93 Z1499 93),(R Z5243 u79 79),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2510 113),(R (R Z5609 u100 100) u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3352,Z6194,Z3352,Z3352⟩⟩,⟨⟨Z930,(R Z4547 u96 96),Z7749,Z930⟩,⟨Z1832,(R (R Z5335 u20 20) u112 112),Z1832,Z1832⟩,⟨(R u49 Z2682 49),Z5704,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3586,(R Z6450 u88 88),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,Z6630,(R u1 Z36 1)⟩,⟨Z1167,(R (R Z5071 u78 78) u79 79),Z1167,Z1167⟩,⟨Z2154,(R Z5458 u96 96),Z2154,Z2154⟩,⟨(R (R Z2892 u88 88) u128 128),(R (R Z5818 u103 103) u112 112),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4264 u20 20),(R Z7002 u35 35),(R u72 Z285 72)⟩,⟨Z1383,(R Z5163 u78 78),Z1383,Z1383⟩,⟨(R u109 Z2321 109),(R Z5538 u96 96),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R u124 Z3104 124) u128 128),Z6020,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u76 Z599 76),Z4419,Z7613,(R u76 Z599 76)⟩,⟨Z1553,(R (R Z5266 u79 79) u96 96),Z1553,Z1553⟩,⟨(R u49 Z2527 49),(R Z5631 u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3452,Z6254,Z3452,Z3452⟩⟩,⟨⟨Z979,(R Z4587 u100 100),Z7824,Z979⟩,⟨Z1936,(R Z5362 u20 20),Z1936,Z1936⟩,⟨Z2768,(R Z5724 u96 96),Z2768,Z2768⟩,⟨Z3656,(R Z6476 u88 88),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4144 u78 78),Z6678,(R u65 Z68 65)⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z5097 u78 78) u112 112),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2187,Z5480,Z2187,Z2187⟩,⟨(R u124 Z2975 124),Z5841,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4306 u20 20),(R Z7308 u88 88),(R (R Z352 u79 79) u103 103)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R Z5185 u78 78) u112 112),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u45 Z2338 45),(R Z5560 u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3211,Z6078,Z3211,Z3211⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4464,(R (R Z7657 u35 35) u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u64 Z1624 64),(R (R Z5288 u79 79) u103 103),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2575,(R (R Z5655 u96 96) u103 103),Z2575,Z2575⟩,⟨Z3496,(R Z6354 u88 88),Z3496,Z3496⟩⟩,⟨⟨(R Z1036 u88 88),(R (R Z4631 u103 103) u112 112),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1966,(R (R Z5385 u20 20) u112 112),Z1966,Z1966⟩,⟨Z2784,(R (R Z5743 u96 96) u112 112),Z2784,Z2784⟩,⟨Z3718,Z6512,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4183 u78 78),Z6813,(R u65 Z125 65)⟩,⟨Z1309,(R Z5118 u78 78),Z1309,Z1309⟩,⟨Z2233,(R Z5499 u112 112),Z2233,Z2233⟩,⟨Z3018,(R Z5868 u112 112),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z446 65),(R Z4340 u103 103),Z7389,(R u65 Z446 65)⟩,⟨(R u29 Z1483 29),(R (R Z5217 u79 79) u112 112),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2420 109),Z5582,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u64 Z3280 64),(R Z6134 u35 35),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4512,(R Z7700 u35 35),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1755,(R (R Z5316 u20 20) u96 96),Z1755,Z1755⟩,⟨(R u113 Z2617 113),(R Z5680 u103 103),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3545,Z6412,Z3545,Z3545⟩⟩,⟨⟨Z1099,Z4672,Z1099,Z1099⟩,⟨(R Z2003 u35 35),(R (R Z5411 u20 20) u112 112),(R Z2003 u35 35),(R Z2003 u35 35)⟩,⟨Z2822,(R (R Z5769 u100 100) u112 112),Z2822,Z2822⟩,⟨Z3764,Z6554,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3855,(R Z6596 u35 35),(R u65 Z19 65)⟩,⟨(R Z1145 u88 88),Z4720,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2115 109),Z5439,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2856,Z5800,Z2856,Z2856⟩⟩,⟨⟨(R u1 Z195 1),(R Z4240 u79 79),(R Z6854 u35 35),(R u1 Z195 1)⟩,⟨Z1359,(R (R Z5142 u78 78) u96 96),Z1359,Z1359⟩,⟨(R u45 Z2300 45),Z5525,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3086 124),(R Z5996 u35 35),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u76 Z541 76),Z4387,Z7543,(R u76 Z541 76)⟩,⟨(R u29 Z1503 29),(R Z5251 u79 79),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2514 113),(R Z5617 u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3359,Z6206,Z3359,Z3359⟩⟩,⟨⟨Z934,(R Z4556 u100 100),(R Z7769 u35 35),Z934⟩,⟨Z1836,(R (R Z5341 u20 20) u96 96),Z1836,Z1836⟩,⟨Z2731,(R (R Z5710 u96 96) u100 100),Z2731,Z2731⟩,⟨Z3595,(R Z6456 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3884,Z6638,(R u1 Z40 1)⟩,⟨Z1174,(R (R (R Z5078 u20 20) u78 78) u100 100),Z1174,Z1174⟩,⟨Z2159,(R Z5463 u96 96),Z2159,Z2159⟩,⟨(R u113 Z2928 113),(R (R Z5823 u103 103) u112 112),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4273 u20 20) u100 100),(R (R Z7109 u35 35) u88 88),(R Z298 u78 78)⟩,⟨Z1394,(R (R Z5168 u78 78) u103 103),Z1394,Z1394⟩,⟨(R u109 Z2325 109),(R Z5544 u100 100),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6034,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4428 u96 96),(R Z7633 u88 88),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1557 29),(R (R (R Z5272 u79 79) u100 100) u112 112),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2531 49),(R Z5638 u112 112),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3458,Z6262,Z3458,Z3458⟩⟩,⟨⟨Z985,Z4596,Z7844,Z985⟩,⟨Z1945,(R (R Z5366 u20 20) u96 96),Z1945,Z1945⟩,⟨Z2772,(R (R Z5728 u96 96) u103 103),Z2772,Z2772⟩,⟨Z3680,(R Z6486 u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4152 u78 78) u100 100),Z6683,Z87⟩,⟨Z1254,(R Z5103 u78 78),Z1254,Z1254⟩,⟨Z2205,(R Z5484 u103 103),Z2205,Z2205⟩,⟨(R u124 Z2983 124),(R Z5846 u112 112),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4313,(R Z7338 u88 88),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u124 Z1443 124),(R Z5192 u78 78),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2363 109),Z5566,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3259 u128 128),Z6090,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4471 u96 96),(R Z7678 u88 88),(R Z695 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5296 u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2586 49),(R Z5659 u96 96),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3503,Z6370,Z3503,Z3503⟩⟩,⟨⟨(R Z1041 u88 88),(R Z4643 u103 103),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1972,(R (R Z5393 u20 20) u103 103),Z1972,Z1972⟩,⟨Z2795,(R Z5749 u96 96),Z2795,Z2795⟩,⟨Z3729,(R Z6533 u35 35),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4188 u78 78),(R Z6822 u88 88),(R u65 Z129 65)⟩,⟨Z1322,(R (R Z5122 u78 78) u112 112),Z1322,Z1322⟩,⟨Z2238,Z5505,Z2238,Z2238⟩,⟨(R u124 Z3029 124),Z5935,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z466,(R Z4351 u112 112),(R Z7502 u88 88),Z466⟩,⟨(R u93 Z1487 93),(R (R Z5224 u79 79) u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2490 49),(R Z5593 u112 112),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3317,Z6142,Z3317,Z3317⟩⟩,⟨⟨Z883,(R Z4520 u96 96),Z7715,Z883⟩,⟨(R Z1761 u100 100),(R (R Z5322 u20 20) u112 112),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2651 u20 20),(R Z5685 u103 103),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3563,Z6420,Z3563,Z3563⟩⟩,⟨⟨Z1108,Z4680,Z1108,Z1108⟩,⟨Z2033,Z5418,Z2033,Z2033⟩,⟨(R Z2836 u103 103),(R Z5777 u100 100),(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z3794,Z6562,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,Z6606,(R u65 Z23 65)⟩,⟨Z1151,(R (R Z5059 u78 78) u79 79),Z1151,Z1151⟩,⟨(R u109 Z2128 109),(R Z5446 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2867,Z5805,Z2867,Z2867⟩⟩,⟨⟨Z255,(R Z4251 u79 79),Z6864,Z255⟩,⟨Z1366,(R (R Z5147 u78 78) u96 96),Z1366,Z1366⟩,⟨(R u109 Z2313 109),Z5530,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3093 124),Z6004,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u76 Z548 76),(R Z4404 u112 112),Z7559,(R u76 Z548 76)⟩,⟨(R u29 Z1507 29),(R Z5256 u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2518 113),Z5621,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3382,Z6218,Z3382,Z3382⟩⟩,⟨⟨(R Z959 u20 20),(R Z4564 u100 100),(R Z7777 u35 35),(R Z959 u20 20)⟩,⟨(R u45 Z1873 45),(R (R Z5347 u20 20) u112 112),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2750,(R (R Z5715 u96 96) u100 100),Z2750,Z2750⟩,⟨Z3615,(R Z6462 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3888,Z6656,(R u1 Z44 1)⟩,⟨(R Z1197 u88 88),(R (R Z5087 u20 20) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2176,(R (R Z5468 u100 100) u112 112),Z2176,Z2176⟩,⟨Z2946,(R (R Z5828 u103 103) u112 112),Z2946,Z2946⟩⟩,⟨⟨Z316,(R (R Z4284 u20 20) u103 103),Z7165,Z316⟩,⟨Z1407,(R Z5174 u78 78),Z1407,Z1407⟩,⟨(R u45 Z2330 45),(R Z5550 u100 100),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3169 64),(R Z6054 u88 88),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4443,(R Z7644 u88 88),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1567 29),(R (R Z5277 u79 79) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2551 113),(R Z5643 u112 112),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3464,Z6272,Z3464,Z3464⟩⟩,⟨⟨Z1018,(R Z4604 u112 112),Z1018,Z1018⟩,⟨Z1949,(R (R Z5371 u20 20) u96 96),Z1949,Z1949⟩,⟨Z2776,(R (R Z5733 u96 96) u112 112),Z2776,Z2776⟩,⟨Z3691,(R Z6498 u35 35),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4160 u78 78) u103 103),Z6696,(R u1 Z91 1)⟩,⟨(R u93 Z1281 93),(R (R Z5107 u78 78) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2215 u35 35),(R Z5489 u112 112),(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨(R u124 Z2987 124),(R Z5853 u112 112),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u72 Z392 72),Z4319,Z7348,(R u72 Z392 72)⟩,⟨(R u76 Z1453 76),(R (R (R Z5203 u20 20) u79 79) u112 112),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u45 Z2385 45),Z5571,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u64 Z3266 64),Z6108,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4487,Z7689,(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5302 u79 79),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2603 113),(R (R Z5664 u100 100) u103 103),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3528,Z6382,Z3528,Z3528⟩⟩,⟨⟨(R u93 Z1070 93),Z4652,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1976,(R Z5399 u20 20),Z1976,Z1976⟩,⟨Z2806,(R (R Z5756 u100 100) u112 112),Z2806,Z2806⟩,⟨Z3738,Z6538,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z4199 u79 79),Z6836,(R (R Z163 u8 8) u12 12)⟩,⟨Z1329,(R Z5129 u78 78),Z1329,Z1329⟩,⟨Z2242,Z5512,Z2242,Z2242⟩,⟨(R u124 Z3033 124),Z5962,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u76 Z488 76),Z4367,Z7514,(R u76 Z488 76)⟩,⟨(R u93 Z1491 93),(R Z5231 u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2495 49),(R (R Z5600 u96 96) u103 103),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3325,Z6150,Z3325,Z3325⟩⟩,⟨⟨Z920,(R Z4528 u96 96),(R Z7734 u35 35),Z920⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5327 u20 20),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u124 Z2659 124),(R Z5693 u112 112),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3569,Z6428,Z3569,Z3569⟩⟩,⟨⟨Z1116,Z4692,Z1116,Z1116⟩,⟨Z2041,Z5422,Z2041,Z2041⟩,⟨Z2840,(R (R Z5782 u100 100) u112 112),Z2840,Z2840⟩,⟨Z3800,(R Z6574 u35 35),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3876,Z6616,(R u65 Z30 65)⟩,⟨Z1158,(R (R Z5066 u78 78) u79 79),Z1158,Z1158⟩,⟨Z2145,(R (R Z5454 u96 96) u100 100),Z2145,Z2145⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z5810 u112 112),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R Z268 u8 8),(R Z4256 u20 20),Z6951,(R Z268 u8 8)⟩,⟨Z1376,(R (R Z5157 u78 78) u103 103),Z1376,Z1376⟩,⟨(R u109 Z2317 109),(R (R Z5534 u96 96) u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6012,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u76 Z595 76),Z4408,Z7592,(R u76 Z595 76)⟩,⟨(R u93 Z1531 93),(R (R Z5261 u79 79) u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2523 49),(R Z5626 u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3422,Z6244,Z3422,Z3422⟩⟩,⟨⟨Z968,(R (R Z4572 u100 100) u112 112),(R Z7788 u35 35),Z968⟩,⟨(R Z1920 u103 103),(R Z5356 u20 20),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2760,(R Z5719 u96 96),Z2760,Z2760⟩,⟨Z3632,(R Z6468 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4128 u20 20) u78 78),Z6664,(R u65 Z64 65)⟩,⟨Z1203,(R Z5093 u78 78),Z1203,Z1203⟩,⟨Z2183,(R Z5473 u103 103),Z2183,Z2183⟩,⟨(R Z2969 u60 60),(R Z5834 u103 103),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4295 u20 20) u112 112),(R Z7248 u35 35),(R Z321 u8 8)⟩,⟨Z1411,(R Z5179 u78 78),Z1411,Z1411⟩,⟨(R u45 Z2334 45),Z5555,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3206 u128 128),(R Z6066 u35 35),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u76 Z615 76),(R Z4452 u112 112),(R (R Z7652 u35 35) u88 88),(R u76 Z615 76)⟩,⟨(R u93 Z1592 93),(R Z5281 u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2555 113),Z5649,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3489,Z6280,Z3489,Z3489⟩⟩,⟨⟨Z1025,Z4620,Z1025,Z1025⟩,⟨Z1957,(R (R (R Z5377 u20 20) u100 100) u112 112),Z1957,Z1957⟩,⟨Z2780,(R (R Z5738 u96 96) u112 112),Z2780,Z2780⟩,⟨Z3710,Z6506,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4171 u78 78) u112 112),Z6798,(R u65 Z115 65)⟩,⟨(R u93 Z1293 93),(R Z5111 u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2224,(R Z5494 u112 112),Z2224,Z2224⟩,⟨Z2991,Z5859,Z2991,Z2991⟩⟩,⟨⟨Z406,(R Z4332 u100 100),(R Z7363 u35 35),Z406⟩,⟨(R u29 Z1470 29),(R (R Z5211 u79 79) u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2395 45),Z5576,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3273 64),(R Z6122 u88 88),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4499,Z7694,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1734,(R Z5308 u79 79),Z1734,Z1734⟩,⟨(R u113 Z2613 113),(R Z5672 u103 103),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3538,(R Z6404 u88 88),Z3538,Z3538⟩⟩,⟨⟨(R u93 Z1083 93),Z4660,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1998 u35 35),(R Z5406 u20 20),(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨Z2815,(R (R (R Z5763 u100 100) u103 103) u112 112),Z2815,Z2815⟩,⟨Z3758,Z6546,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),(R (R Z4212 u79 79) u96 96),Z6842,(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1347,(R (R Z5133 u78 78) u112 112),Z1347,Z1347⟩,⟨Z2253,(R Z5516 u112 112),Z2253,Z2253⟩,⟨Z3038,Z5978,Z3038,Z3038⟩⟩,⟨⟨(R u76 Z500 76),(R Z4378 u96 96),Z7527,(R u76 Z500 76)⟩,⟨(R u93 Z1495 93),(R Z5238 u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2505 49),(R Z5604 u96 96),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3335,Z6162,Z3335,Z3335⟩⟩,⟨⟨Z924,(R (R Z4535 u96 96) u112 112),Z7741,Z924⟩,⟨(R Z1817 u103 103),(R Z5331 u20 20),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2667,(R Z5698 u112 112),Z2667,Z2667⟩,⟨Z3575,Z6436,Z3575,Z3575⟩⟩,⟨⟨Z1120,(R Z4701 u112 112),Z1120,Z1120⟩,⟨(R Z2053 u8 8),Z5427,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u64 Z2845 64),(R Z5790 u103 103),(R u64 Z2845 64),(R u64 Z2845 64)⟩,⟨Z3818,(R Z6580 u35 35),Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3847,(R Z6590 u35 35),(R u1 Z5 1)⟩,⟨(R Z1142 u88 88),Z4715,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z2084 45),Z5436,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2853,Z5796,Z2853,Z2853⟩⟩,⟨⟨(R u72 Z179 72),(R (R Z4235 u79 79) u112 112),(R Z6851 u35 35),(R u72 Z179 72)⟩,⟨Z1356,(R (R Z5139 u78 78) u96 96),Z1356,Z1356⟩,⟨(R u124 (R u76 Z2284 76) 124),(R Z5522 u100 100),(R u124 (R u76 Z2284 76) 124),(R u124 (R u76 Z2284 76) 124)⟩,⟨(R u124 Z3080 124),Z5990,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z531,(R Z4383 u100 100),Z7540,Z531⟩,⟨Z1500,(R Z5245 u79 79),Z1500,Z1500⟩,⟨(R u113 Z2511 113),(R (R Z5612 u100 100) u112 112),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3353,(R Z6198 u35 35),Z3353,Z3353⟩⟩,⟨⟨Z931,(R Z4548 u96 96),Z7760,Z931⟩,⟨Z1833,(R Z5336 u20 20),Z1833,Z1833⟩,⟨(R u113 Z2708 113),Z5707,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3589,(R Z6451 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,Z6632,(R u1 Z37 1)⟩,⟨Z1169,(R (R Z5072 u78 78) u79 79),Z1169,Z1169⟩,⟨Z2156,(R (R Z5459 u96 96) u112 112),Z2156,Z2156⟩,⟨(R u49 Z2895 49),(R Z5819 u103 103),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u72 Z286 72),(R Z4266 u20 20),Z7029,(R u72 Z286 72)⟩,⟨Z1384,(R Z5164 u78 78),Z1384,Z1384⟩,⟨(R u109 Z2322 109),(R Z5540 u96 96),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6022,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u76 Z600 76),Z4423,Z7614,(R u76 Z600 76)⟩,⟨(R u29 Z1554 29),(R (R Z5267 u79 79) u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2528 49),(R Z5633 u112 112),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3454,Z6256,Z3454,Z3454⟩⟩,⟨⟨Z980,(R Z4588 u100 100),Z7825,Z980⟩,⟨Z1937,(R (R (R Z5363 u20 20) u96 96) u100 100),Z1937,Z1937⟩,⟨Z2769,(R (R Z5725 u96 96) u103 103),Z2769,Z2769⟩,⟨Z3671,(R Z6478 u88 88),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4147 u78 78) u96 96),Z6680,(R u65 Z69 65)⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z5098 u78 78),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2188,(R Z5481 u103 103),Z2188,Z2188⟩,⟨(R u124 Z2976 124),Z5842,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4308 u20 20),Z7312,(R u72 Z380 72)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R Z5186 u78 78) u112 112),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R u45 Z2339 45),(R (R Z5561 u103 103) u112 112),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 Z3216 64),Z6080,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4467,(R Z7663 u88 88),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1627 u16 16),(R (R Z5290 u79 79) u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2576 49),(R Z5656 u96 96),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3498,Z6362,Z3498,Z3498⟩⟩,⟨⟨(R Z1037 u88 88),(R (R Z4632 u103 103) u112 112),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1967,(R Z5386 u20 20),Z1967,Z1967⟩,⟨Z2785,(R (R Z5745 u96 96) u112 112),Z2785,Z2785⟩,⟨Z3719,Z6514,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4184 u78 78),(R Z6818 u88 88),(R u65 Z126 65)⟩,⟨Z1310,(R (R Z5119 u78 78) u103 103),Z1310,Z1310⟩,⟨Z2235,(R Z5501 u112 112),Z2235,Z2235⟩,⟨(R Z3023 u60 60),Z5871,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z455,Z4343,Z7390,Z455⟩,⟨(R u93 Z1484 93),(R Z5218 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),Z5583,(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,⟨(R u64 Z3284 64),(R Z6136 u35 35),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4515 u96 96) u100 100),(R Z7702 u35 35),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1756,(R (R Z5317 u20 20) u100 100),Z1756,Z1756⟩,⟨Z2628,(R Z5681 u103 103),Z2628,Z2628⟩,⟨Z3546,(R Z6414 u35 35),Z3546,Z3546⟩⟩,⟨⟨Z1101,(R Z4675 u112 112),Z1101,Z1101⟩,⟨Z2030,(R Z5413 u20 20),Z2030,Z2030⟩,⟨Z2828,(R Z5772 u100 100),Z2828,Z2828⟩,⟨Z3773,Z6556,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3857,Z6602,(R u65 Z20 65)⟩,⟨(R Z1147 u88 88),Z4731,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2116 109),Z5441,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u64 Z2858 64),Z5801,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4245 u79 79),Z6856,(R u65 Z221 65)⟩,⟨Z1360,(R (R (R Z5143 u78 78) u96 96) u112 112),Z1360,Z1360⟩,⟨(R u45 Z2306 45),Z5526,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3087 124),Z5998,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u76 Z542 76),Z4388,Z7544,(R u76 Z542 76)⟩,⟨(R u29 Z1504 29),(R Z5252 u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2515 113),Z5618,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3373,Z6210,Z3373,Z3373⟩⟩,⟨⟨Z936,(R (R Z4559 u100 100) u103 103),(R Z7770 u35 35),Z936⟩,⟨Z1837,(R (R Z5342 u20 20) u100 100),Z1837,Z1837⟩,⟨Z2734,(R (R Z5711 u96 96) u100 100),Z2734,Z2734⟩,⟨Z3596,(R (R Z6458 u35 35) u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3885,Z6640,(R u1 Z41 1)⟩,⟨Z1193,(R (R Z5079 u20 20) u78 78),Z1193,Z1193⟩,⟨Z2161,(R Z5464 u100 100),Z2161,Z2161⟩,⟨(R u113 Z2933 113),(R Z5824 u103 103),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z300,(R (R Z4274 u20 20) u100 100),(R Z7111 u88 88),Z300⟩,⟨Z1395,(R (R Z5170 u78 78) u103 103),Z1395,Z1395⟩,⟨(R u109 Z2326 109),(R (R Z5546 u100 100) u112 112),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6038,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z604 76) 80),(R Z4432 u100 100),(R (R Z7634 u35 35) u88 88),(R u80 (R u76 Z604 76) 80)⟩,⟨(R u29 Z1564 29),(R (R Z5273 u79 79) u100 100),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2532 49),Z5639,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3460,Z6264,Z3460,Z3460⟩⟩,⟨⟨Z986,Z4600,Z7846,Z986⟩,⟨Z1946,(R (R Z5367 u20 20) u96 96),Z1946,Z1946⟩,⟨Z2773,(R (R Z5730 u96 96) u103 103),Z2773,Z2773⟩,⟨Z3682,(R Z6488 u88 88),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z88,(R Z4155 u78 78),Z6684,Z88⟩,⟨(R u29 Z1255 29),(R (R Z5104 u78 78) u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2210 u35 35),(R Z5486 u103 103),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u124 Z2984 124),Z5848,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u72 Z386 72),Z4314,(R Z7340 u88 88),(R u72 Z386 72)⟩,⟨(R u76 Z1447 76),(R (R Z5194 u20 20) u79 79),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨Z2382,(R Z5567 u112 112),Z2382,Z2382⟩,⟨(R Z3260 u128 128),Z6094,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z696,(R Z4472 u96 96),(R Z7679 u88 88),Z696⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5298 u79 79) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2588 49),(R Z5661 u96 96),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3505,Z6372,Z3505,Z3505⟩⟩,⟨⟨Z1042,(R Z4644 u103 103),Z1042,Z1042⟩,⟨Z1973,(R (R Z5395 u20 20) u103 103),Z1973,Z1973⟩,⟨Z2797,(R Z5752 u96 96),Z2797,Z2797⟩,⟨Z3733,(R Z6534 u35 35),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4190 u20 20) u79 79),(R Z6830 u35 35),(R u65 Z130 65)⟩,⟨Z1323,(R Z5123 u78 78),Z1323,Z1323⟩,⟨Z2239,Z5508,Z2239,Z2239⟩,⟨(R u124 Z3030 124),Z5954,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z476,(R Z4352 u112 112),(R (R Z7503 u35 35) u88 88),Z476⟩,⟨(R u93 Z1488 93),(R Z5228 u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2491 49),Z5594,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3319,Z6144,Z3319,Z3319⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4523 u96 96) u103 103),Z7723,(R Z904 u20 20)⟩,⟨(R Z1762 u100 100),(R Z5323 u20 20),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z5688 u112 112),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3564,Z6422,Z3564,Z3564⟩⟩,⟨⟨Z1109,Z4687,Z1109,Z1109⟩,⟨Z2035,Z5419,Z2035,Z2035⟩,⟨(R Z2837 u103 103),(R Z5778 u100 100),(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨Z3795,Z6564,Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3873,Z6608,(R u65 Z26 65)⟩,⟨Z1152,(R (R Z5060 u78 78) u79 79),Z1152,Z1152⟩,⟨Z2136,Z5447,Z2136,Z2136⟩,⟨Z2869,Z5806,Z2869,Z2869⟩⟩,⟨⟨Z256,(R Z4252 u79 79),Z6875,Z256⟩,⟨Z1368,(R (R (R Z5152 u78 78) u100 100) u112 112),Z1368,Z1368⟩,⟨(R u109 Z2314 109),Z5531,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3094 124),Z6006,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z564 u79 79),Z4405,(R Z7571 u88 88),(R Z564 u79 79)⟩,⟨(R u29 Z1508 29),(R (R (R Z5258 u79 79) u96 96) u100 100),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2519 113),Z5623,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3385,Z6222,Z3385,Z3385⟩⟩,⟨⟨(R Z960 u20 20),(R Z4567 u100 100),(R Z7778 u35 35),(R Z960 u20 20)⟩,⟨(R u109 Z1905 109),(R Z5348 u20 20),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2754,(R (R Z5716 u96 96) u100 100),Z2754,Z2754⟩,⟨Z3618,(R Z6463 u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3911 u20 20),Z6658,(R u1 Z45 1)⟩,⟨(R Z1198 u88 88),(R Z5088 u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2177,(R Z5469 u100 100),Z2177,Z2177⟩,⟨Z2953,(R (R Z5830 u103 103) u112 112),Z2953,Z2953⟩⟩,⟨⟨Z317,(R Z4288 u20 20),Z7207,Z317⟩,⟨Z1408,(R Z5176 u78 78),Z1408,Z1408⟩,⟨(R u45 Z2331 45),Z5552,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3183,Z6058,Z3183,Z3183⟩⟩,⟨⟨(R u80 (R u76 Z609 76) 80),Z4447,(R Z7645 u88 88),(R u80 (R u76 Z609 76) 80)⟩,⟨(R u29 Z1568 29),(R Z5278 u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2552 113),(R Z5645 u112 112),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3465,Z6274,Z3465,Z3465⟩⟩,⟨⟨Z1019,Z4607,Z1019,Z1019⟩,⟨Z1950,(R (R Z5372 u20 20) u96 96),Z1950,Z1950⟩,⟨Z2777,(R Z5734 u96 96),Z2777,Z2777⟩,⟨Z3706,(R Z6500 u35 35),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4164 u78 78),(R Z6770 u35 35),(R u1 Z99 1)⟩,⟨(R u93 Z1286 93),(R Z5108 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2217,Z5490,Z2217,Z2217⟩,⟨(R u124 Z2988 124),(R Z5855 u112 112),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z4327 u96 96),(R Z7353 u35 35),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u124 Z1454 124),(R (R Z5206 u20 20) u79 79),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2386 45),(R Z5572 u112 112),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3267 64),Z6114,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4488,Z7690,(R Z748 u16 16)⟩,⟨Z1712,(R (R Z5303 u79 79) u112 112),Z1712,Z1712⟩,⟨(R u113 Z2604 113),(R (R Z5667 u100 100) u112 112),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3531,Z6386,Z3531,Z3531⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4655 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1980,(R Z5402 u20 20),Z1980,Z1980⟩,⟨Z2807,(R Z5757 u100 100),Z2807,Z2807⟩,⟨Z3739,Z6540,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4203 u79 79),(R Z6839 u35 35),(R (R Z164 u8 8) u20 20)⟩,⟨Z1330,(R (R Z5130 u78 78) u103 103),Z1330,Z1330⟩,⟨Z2243,(R Z5513 u103 103),Z2243,Z2243⟩,⟨(R u124 Z3034 124),Z5966,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u76 Z489 76),Z4371,(R Z7522 u35 35),(R u76 Z489 76)⟩,⟨(R u93 Z1492 93),(R Z5233 u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2497 49),(R Z5601 u96 96),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3327,Z6154,Z3327,Z3327⟩⟩,⟨⟨Z921,(R Z4531 u96 96),(R Z7735 u35 35),Z921⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5328 u20 20),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2661,Z5694,Z2661,Z2661⟩,⟨Z3570,Z6430,Z3570,Z3570⟩⟩,⟨⟨Z1117,(R Z4694 u112 112),Z1117,Z1117⟩,⟨Z2042,Z5424,Z2042,Z2042⟩,⟨Z2841,(R Z5784 u100 100),Z2841,Z2841⟩,⟨Z3811,(R Z6575 u35 35),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3877,Z6620,(R u65 Z32 65)⟩,⟨Z1160,(R (R Z5067 u78 78) u79 79),Z1160,Z1160⟩,⟨Z2150,(R Z5455 u96 96),Z2150,Z2150⟩,⟨(R Z2889 u88 88),Z5812,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4258 u20 20),(R Z6972 u88 88),(R Z270 u8 8)⟩,⟨Z1380,(R Z5158 u78 78),Z1380,Z1380⟩,⟨(R u109 Z2318 109),(R Z5535 u96 96),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R u124 Z3101 124) u128 128),Z6014,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4415,Z7593,(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1533 93),(R (R Z5262 u79 79) u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2524 49),(R (R Z5627 u103 103) u112 112),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3427,(R Z6246 u88 88),Z3427,Z3427⟩⟩,⟨⟨Z969,(R Z4576 u100 100),(R Z7789 u35 35),Z969⟩,⟨Z1924,(R (R Z5358 u20 20) u112 112),Z1924,Z1924⟩,⟨Z2762,(R (R Z5720 u96 96) u112 112),Z2762,Z2762⟩,⟨Z3633,(R Z6470 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4131 u78 78),Z6668,(R u65 Z65 65)⟩,⟨Z1205,(R (R Z5094 u78 78) u103 103),Z1205,Z1205⟩,⟨Z2184,Z5474,Z2184,Z2184⟩,⟨(R Z2970 u60 60),(R Z5837 u103 103),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4296 u20 20) u112 112),Z7250,(R Z323 u8 8)⟩,⟨Z1412,(R Z5181 u78 78),Z1412,Z1412⟩,⟨(R u45 Z2335 45),Z5557,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3207 u128 128),Z6070,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z618,Z4455,(R (R Z7653 u35 35) u88 88),Z618⟩,⟨(R u93 Z1594 93),(R Z5283 u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2556 113),Z5652,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3491,Z6286,Z3491,Z3491⟩⟩,⟨⟨Z1029,(R Z4623 u103 103),Z1029,Z1029⟩,⟨Z1961,(R (R Z5378 u20 20) u100 100),Z1961,Z1961⟩,⟨Z2781,(R Z5739 u96 96),Z2781,Z2781⟩,⟨Z3713,Z6507,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4172 u78 78) u112 112),Z6801,(R u65 Z116 65)⟩,⟨(R u93 Z1299 93),(R Z5113 u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2229,Z5495,Z2229,Z2229⟩,⟨Z2997,Z5862,Z2997,Z2997⟩⟩,⟨⟨(R u1 Z408 1),Z4334,(R Z7365 u35 35),(R u1 Z408 1)⟩,⟨(R u29 Z1473 29),(R Z5213 u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2396 45),(R Z5577 u112 112),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u64 Z3274 64),(R Z6124 u88 88),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4500,(R Z7697 u35 35),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1735,(R Z5309 u79 79),Z1735,Z1735⟩,⟨(R u113 Z2614 113),Z5673,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3540,Z6406,Z3540,Z3540⟩⟩,⟨⟨Z1095,Z4667,Z1095,Z1095⟩,⟨(R Z1999 u35 35),(R Z5407 u20 20),(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨Z2817,(R (R Z5764 u100 100) u103 103),Z2817,Z2817⟩,⟨Z3759,Z6548,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),(R (R Z4215 u79 79) u100 100),Z6843,(R u76 (R u72 Z172 72) 76)⟩,⟨Z1348,(R Z5134 u78 78),Z1348,Z1348⟩,⟨(R (R Z2266 u12 12) u60 60),Z5517,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3042,Z5980,Z3042,Z3042⟩⟩,⟨⟨(R u76 Z501 76),(R Z4379 u96 96),(R Z7531 u35 35),(R u76 Z501 76)⟩,⟨(R u93 Z1496 93),(R Z5240 u79 79),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2506 113),(R Z5606 u96 96),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3337,Z6178,Z3337,Z3337⟩⟩,⟨⟨Z925,(R (R Z4536 u96 96) u112 112),Z7742,Z925⟩,⟨Z1829,(R (R Z5332 u20 20) u103 103),Z1829,Z1829⟩,⟨(R u124 Z2669 124),(R Z5700 u112 112),(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3581,Z6440,Z3581,Z3581⟩⟩,⟨⟨Z1121,(R Z4703 u112 112),Z1121,Z1121⟩,⟨(R Z2056 u8 8),Z5429,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2846,(R (R Z5791 u103 103) u112 112),Z2846,Z2846⟩,⟨Z3823,(R Z6582 u35 35),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3850,(R Z6592 u35 35),(R u1 Z8 1)⟩,⟨(R Z1143 u88 88),Z4716,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2107,Z5437,Z2107,Z2107⟩,⟨(R u64 Z2854 64),(R Z5797 u112 112),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z4236 u79 79) u112 112),(R Z6852 u35 35),(R u76 Z181 76)⟩,⟨Z1357,(R (R (R Z5140 u78 78) u96 96) u103 103),Z1357,Z1357⟩,⟨(R u45 Z2298 45),Z5523,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3081 124),Z5992,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R Z533 u12 12),(R Z4384 u100 100),Z7541,(R Z533 u12 12)⟩,⟨(R u29 Z1501 29),(R (R Z5247 u79 79) u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2512 113),(R Z5615 u100 100),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3355,(R Z6200 u35 35),Z3355,Z3355⟩⟩,⟨⟨Z932,(R Z4551 u96 96),Z7761,Z932⟩,⟨Z1834,(R Z5338 u20 20),Z1834,Z1834⟩,⟨(R u113 Z2714 113),(R (R Z5708 u96 96) u100 100),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3591,(R Z6452 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,Z6634,(R u1 Z38 1)⟩,⟨Z1170,(R (R Z5074 u20 20) u78 78),Z1170,Z1170⟩,⟨Z2157,(R Z5460 u96 96),Z2157,Z2157⟩,⟨(R u49 Z2901 49),(R Z5821 u103 103),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4270 u20 20) u96 96),Z7087,(R u72 Z289 72)⟩,⟨Z1385,(R (R Z5166 u78 78) u103 103),Z1385,Z1385⟩,⟨(R u109 Z2323 109),(R Z5541 u96 96),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6024,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u76 Z601 76),Z4424,Z7624,(R u76 Z601 76)⟩,⟨(R u29 Z1555 29),(R (R Z5268 u79 79) u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2529 49),Z5634,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3455,(R Z6258 u35 35),Z3455,Z3455⟩⟩,⟨⟨Z983,(R Z4592 u103 103),Z7827,Z983⟩,⟨Z1940,(R (R Z5364 u20 20) u96 96),Z1940,Z1940⟩,⟨Z2770,(R (R Z5726 u96 96) u103 103),Z2770,Z2770⟩,⟨Z3672,(R Z6480 u88 88),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4148 u78 78) u96 96),Z6681,(R u65 Z70 65)⟩,⟨(R Z1225 u8 8),(R Z5100 u78 78),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2189,(R Z5482 u103 103),Z2189,Z2189⟩,⟨Z2978,(R Z5843 u112 112),Z2978,Z2978⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4310 u20 20),Z7315,(R u80 (R u72 Z381 72) 80)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R Z5188 u78 78),(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2360 109),(R Z5562 u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3237,Z6082,Z3237,Z3237⟩⟩,⟨⟨(R Z692 u16 16),Z4468,(R Z7669 u88 88),(R Z692 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5293 u79 79) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2577 49),(R Z5657 u96 96),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3500,(R Z6366 u35 35),Z3500,Z3500⟩⟩,⟨⟨(R Z1038 u88 88),(R Z4635 u103 103),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1969,(R Z5389 u20 20),Z1969,Z1969⟩,⟨Z2786,(R (R Z5746 u96 96) u112 112),Z2786,Z2786⟩,⟨Z3721,Z6520,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4185 u78 78),(R Z6819 u88 88),(R u65 Z127 65)⟩,⟨Z1316,(R Z5120 u78 78),Z1316,Z1316⟩,⟨Z2236,(R Z5502 u112 112),Z2236,Z2236⟩,⟨(R u124 Z3026 124),Z5915,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z459,Z4344,Z7493,Z459⟩,⟨(R u93 Z1485 93),(R Z5220 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u64 Z2452 64),Z5586,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨(R u64 (R Z3286 u60 60) 64),Z6138,(R u64 (R Z3286 u60 60) 64),(R u64 (R Z3286 u60 60) 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4516 u96 96) u100 100),Z7713,(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1759 u100 100),(R Z5318 u20 20),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2649 u60 60),(R (R Z5682 u103 103) u112 112),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3547,(R Z6416 u35 35),Z3547,Z3547⟩⟩,⟨⟨Z1102,(R Z4676 u112 112),Z1102,Z1102⟩,⟨Z2031,(R Z5414 u20 20),Z2031,Z2031⟩,⟨Z2831,(R Z5773 u100 100),Z2831,Z2831⟩,⟨Z3774,Z6558,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,Z6603,(R u65 Z21 65)⟩,⟨Z1148,Z4732,Z1148,Z1148⟩,⟨(R u109 Z2121 109),Z5442,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2859,(R Z5802 u112 112),Z2859,Z2859⟩⟩,⟨⟨Z244,(R Z4247 u79 79),Z6857,Z244⟩,⟨Z1362,(R (R Z5144 u78 78) u96 96),Z1362,Z1362⟩,⟨(R u45 Z2307 45),(R Z5527 u112 112),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u124 Z3088 124),Z6000,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u76 Z546 76),Z4395,Z7547,(R u76 Z546 76)⟩,⟨(R u29 Z1505 29),(R (R Z5253 u79 79) u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2516 113),Z5619,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3375,Z6212,Z3375,Z3375⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4560 u100 100) u103 103),(R Z7773 u35 35),(R Z957 u20 20)⟩,⟨Z1838,(R Z5345 u20 20),Z1838,Z1838⟩,⟨Z2748,(R (R (R Z5712 u96 96) u100 100) u112 112),Z2748,Z2748⟩,⟨Z3613,(R (R Z6459 u35 35) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3886,Z6648,(R u1 Z42 1)⟩,⟨(R Z1195 u88 88),(R (R (R Z5083 u20 20) u78 78) u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2171,(R (R Z5465 u100 100) u103 103),Z2171,Z2171⟩,⟨(R u113 Z2934 113),(R Z5826 u103 103),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z314,(R (R Z4275 u20 20) u100 100),(R Z7138 u35 35),Z314⟩,⟨Z1402,(R (R Z5171 u78 78) u103 103),Z1402,Z1402⟩,⟨(R u109 Z2328 109),(R Z5547 u100 100),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6046,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z606 76),Z4435,(R Z7636 u88 88),(R u76 Z606 76)⟩,⟨(R u29 Z1565 29),(R (R Z5275 u79 79) u100 100),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2549 113),Z5641,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3462,Z6266,Z3462,Z3462⟩⟩,⟨⟨Z988,(R Z4602 u112 112),Z988,Z988⟩,⟨Z1947,(R (R (R Z5368 u20 20) u96 96) u112 112),Z1947,Z1947⟩,⟨Z2774,(R (R Z5731 u96 96) u103 103),Z2774,Z2774⟩,⟨Z3684,Z6494,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4156 u78 78),Z6692,(R u1 Z89 1)⟩,⟨(R u29 Z1266 29),(R (R Z5105 u78 78) u100 100),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2211 u35 35),(R Z5487 u103 103),(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R u124 Z2985 124),Z5849,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4315,Z7343,(R u80 (R u72 Z388 72) 80)⟩,⟨(R u124 Z1448 124),(R (R (R Z5197 u20 20) u79 79) u96 96),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 Z2383 45),Z5568,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3261 u128 128),Z6102,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4474 u100 100),(R Z7680 u88 88),(R Z745 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5299 u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2590 49),(R Z5662 u96 96),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3506,Z6374,Z3506,Z3506⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4648 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1974,(R (R Z5396 u20 20) u103 103),Z1974,Z1974⟩,⟨Z2801,(R (R Z5753 u100 100) u103 103),Z2801,Z2801⟩,⟨Z3735,(R Z6535 u35 35),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z141,(R Z4194 u79 79),Z6834,Z141⟩,⟨Z1327,(R Z5126 u78 78),Z1327,Z1327⟩,⟨Z2240,Z5509,Z2240,Z2240⟩,⟨(R u124 Z3031 124),Z5958,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z478,Z4355,(R Z7504 u88 88),Z478⟩,⟨(R u93 Z1489 93),(R Z5229 u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2492 49),(R (R Z5598 u96 96) u100 100),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3320,Z6146,Z3320,Z3320⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4524 u96 96) u103 103),Z7725,(R Z906 u20 20)⟩,⟨Z1763,(R Z5325 u20 20),Z1763,Z1763⟩,⟨(R (R Z2653 u20 20) u60 60),Z5689,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,⟨Z3566,Z6424,Z3566,Z3566⟩⟩,⟨⟨Z1111,Z4688,Z1111,Z1111⟩,⟨Z2036,(R Z5420 u96 96),Z2036,Z2036⟩,⟨(R Z2838 u103 103),(R (R Z5779 u100 100) u112 112),(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨Z3797,(R Z6570 u35 35),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3874,Z6610,(R u65 Z27 65)⟩,⟨Z1154,(R (R Z5061 u78 78) u79 79),Z1154,Z1154⟩,⟨Z2138,(R Z5449 u112 112),Z2138,Z2138⟩,⟨Z2872,(R Z5807 u112 112),Z2872,Z2872⟩⟩,⟨⟨Z266,(R Z4254 u20 20),Z6876,Z266⟩,⟨Z1369,(R (R Z5155 u78 78) u100 100),Z1369,Z1369⟩,⟨(R u109 Z2315 109),(R (R Z5532 u96 96) u100 100),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3098 124),Z6008,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4406,(R Z7573 u88 88),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1509 29),(R (R Z5259 u79 79) u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2521 113),Z5624,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3413,Z6238,Z3413,Z3413⟩⟩,⟨⟨Z962,(R Z4568 u100 100),(R Z7782 u35 35),Z962⟩,⟨(R u109 Z1906 109),(R Z5351 u20 20),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2756,(R (R Z5717 u96 96) u103 103),Z2756,Z2756⟩,⟨Z3619,(R Z6464 u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4123 u78 78) u79 79),Z6660,(R u65 Z62 65)⟩,⟨(R Z1199 u88 88),(R (R Z5091 u78 78) u96 96),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2180,(R Z5471 u100 100),Z2180,Z2180⟩,⟨Z2956,(R (R Z5831 u103 103) u112 112),Z2956,Z2956⟩⟩,⟨⟨Z318,(R Z4292 u20 20),(R Z7239 u35 35),Z318⟩,⟨Z1409,(R Z5177 u78 78),Z1409,Z1409⟩,⟨(R u45 Z2332 45),Z5553,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3201,Z6062,Z3201,Z3201⟩⟩,⟨⟨(R u80 (R u76 Z610 76) 80),Z4448,(R Z7648 u88 88),(R u80 (R u76 Z610 76) 80)⟩,⟨(R u29 Z1569 29),(R Z5279 u79 79),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2553 113),(R Z5646 u112 112),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3467,Z6276,Z3467,Z3467⟩⟩,⟨⟨Z1023,Z4608,Z1023,Z1023⟩,⟨Z1951,(R (R Z5373 u20 20) u100 100),Z1951,Z1951⟩,⟨Z2778,(R Z5736 u96 96),Z2778,Z2778⟩,⟨Z3707,Z6502,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4167 u78 78),Z6774,(R u1 Z100 1)⟩,⟨(R u93 Z1287 93),(R Z5109 u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2220,Z5492,Z2220,Z2220⟩,⟨Z2989,(R Z5856 u112 112),Z2989,Z2989⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z4328 u96 96),Z7357,(R u80 (R u72 Z397 72) 80)⟩,⟨(R u124 (R u76 Z1455 76) 124),(R Z5208 u79 79),(R u124 (R u76 Z1455 76) 124),(R u124 (R u76 Z1455 76) 124)⟩,⟨(R u45 Z2393 45),Z5573,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u64 Z3268 64),Z6118,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z750,(R Z4495 u112 112),Z7692,Z750⟩,⟨Z1723,(R (R Z5305 u79 79) u112 112),Z1723,Z1723⟩,⟨(R u113 Z2605 113),(R Z5670 u100 100),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3533,Z6394,Z3533,Z3533⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4656 u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1985,(R (R Z5403 u20 20) u112 112),Z1985,Z1985⟩,⟨Z2809,(R Z5759 u100 100),Z2809,Z2809⟩,⟨Z3741,Z6542,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4207 u79 79),Z6840,(R (R Z165 u12 12) u20 20)⟩,⟨Z1332,(R Z5131 u78 78),Z1332,Z1332⟩,⟨Z2244,Z5514,Z2244,Z2244⟩,⟨(R u124 Z3035 124),Z5968,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z495,Z4376,Z7523,Z495⟩,⟨(R u93 Z1493 93),(R Z5234 u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2500 49),(R Z5602 u96 96),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3328,Z6156,Z3328,Z3328⟩⟩,⟨⟨Z922,(R Z4532 u96 96),(R Z7736 u35 35),Z922⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5329 u20 20) u96 96),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u124 Z2663 124),Z5696,(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3572,Z6432,Z3572,Z3572⟩⟩,⟨⟨Z1118,(R Z4695 u112 112),Z1118,Z1118⟩,⟨Z2044,Z5425,Z2044,Z2044⟩,⟨(R u64 Z2842 64),(R Z5785 u100 100),(R u64 Z2842 64),(R u64 Z2842 64)⟩,⟨Z3813,(R Z6576 u35 35),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3878,Z6622,(R u65 Z34 65)⟩,⟨Z1164,(R (R (R Z5068 u78 78) u79 79) u112 112),Z1164,Z1164⟩,⟨Z2151,(R (R Z5456 u96 96) u103 103),Z2151,Z2151⟩,⟨(R (R Z2890 u88 88) u128 128),Z5813,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u72 Z276 72),(R Z4260 u20 20),(R Z6992 u35 35),(R u72 Z276 72)⟩,⟨Z1381,(R (R Z5160 u78 78) u112 112),Z1381,Z1381⟩,⟨(R u109 Z2319 109),(R Z5536 u96 96),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3102 124),Z6016,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4416,(R Z7598 u35 35),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1535 93),(R (R (R Z5263 u79 79) u96 96) u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2525 49),(R Z5628 u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3430,(R Z6248 u88 88),Z3430,Z3430⟩⟩,⟨⟨Z970,(R Z4583 u100 100),Z7797,Z970⟩,⟨Z1925,(R Z5359 u20 20),Z1925,Z1925⟩,⟨Z2763,(R Z5721 u96 96),Z2763,Z2763⟩,⟨Z3639,(R Z6472 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4135 u78 78),Z6674,(R u65 Z66 65)⟩,⟨Z1210,(R Z5095 u78 78),Z1210,Z1210⟩,⟨Z2185,(R Z5476 u112 112),Z2185,Z2185⟩,⟨(R Z2972 u60 60),(R Z5838 u112 112),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u72 Z329 72),(R Z4298 u20 20),Z7273,(R u72 Z329 72)⟩,⟨Z1413,(R Z5182 u78 78),Z1413,Z1413⟩,⟨(R u45 Z2336 45),Z5558,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3208 u128 128),Z6072,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4456,(R (R Z7654 u35 35) u88 88),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R Z5286 u79 79) u103 103),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u113 Z2557 113),(R (R Z5653 u96 96) u100 100),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3493,Z6288,Z3493,Z3493⟩⟩,⟨⟨Z1030,(R Z4624 u103 103),Z1030,Z1030⟩,⟨Z1962,(R (R Z5380 u20 20) u100 100),Z1962,Z1962⟩,⟨Z2782,(R Z5741 u96 96),Z2782,Z2782⟩,⟨Z3715,Z6508,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4175 u78 78),Z6802,(R u65 Z117 65)⟩,⟨Z1304,(R Z5114 u78 78),Z1304,Z1304⟩,⟨Z2230,Z5497,Z2230,Z2230⟩,⟨Z2999,(R Z5864 u112 112),Z2999,Z2999⟩⟩,⟨⟨(R u1 Z421 1),Z4336,Z7378,(R u1 Z421 1)⟩,⟨(R u29 Z1476 29),(R Z5215 u79 79),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2397 45),(R Z5579 u112 112),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u64 Z3278 64),Z6130,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4507,(R Z7698 u35 35),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1736,(R Z5312 u79 79),Z1736,Z1736⟩,⟨(R u113 Z2615 113),(R Z5675 u112 112),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3542,Z6408,Z3542,Z3542⟩⟩,⟨⟨Z1096,Z4668,Z1096,Z1096⟩,⟨Z2001,(R (R Z5408 u20 20) u112 112),Z2001,Z2001⟩,⟨Z2818,(R (R Z5766 u100 100) u103 103),Z2818,Z2818⟩,⟨Z3761,Z6550,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4220 u79 79),(R Z6848 u35 35),(R u72 Z173 72)⟩,⟨Z1353,(R Z5136 u78 78),Z1353,Z1353⟩,⟨(R u124 Z2271 124),Z5519,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3043,(R Z5982 u88 88),Z3043,Z3043⟩⟩,⟨⟨(R Z510 u78 78),(R Z4380 u96 96),(R Z7532 u35 35),(R Z510 u78 78)⟩,⟨(R u93 Z1497 93),(R Z5241 u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2507 113),(R Z5607 u96 96),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3339,Z6182,Z3339,Z3339⟩⟩,⟨⟨Z926,(R Z4539 u96 96),Z7744,Z926⟩,⟨Z1830,(R Z5333 u20 20),Z1830,Z1830⟩,⟨(R u124 Z2672 124),(R Z5701 u112 112),(R u124 Z2672 124),(R u124 Z2672 124)⟩,⟨Z3582,Z6442,Z3582,Z3582⟩⟩,⟨⟨Z1128,(R Z4704 u112 112),Z1128,Z1128⟩,⟨(R u72 Z2072 72),Z5430,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2847,(R Z5792 u103 103),Z2847,Z2847⟩,⟨Z3830,(R Z6584 u35 35),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R Z6594 u35 35),(R u1 Z18 1)⟩,⟨(R Z1144 u88 88),Z4719,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2110 109),(R Z5438 u112 112),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u64 Z2855 64),Z5798,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u76 (R u72 Z184 72) 76),(R Z4239 u79 79),(R Z6853 u35 35),(R u76 (R u72 Z184 72) 76)⟩,⟨Z1358,(R (R Z5141 u78 78) u96 96),Z1358,Z1358⟩,⟨(R u45 Z2299 45),(R Z5524 u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3082 124),(R Z5994 u35 35),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z536 u12 12),Z4385,Z7542,(R Z536 u12 12)⟩,⟨(R u29 Z1502 29),(R Z5249 u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2513 113),(R Z5616 u100 100),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3357,Z6204,Z3357,Z3357⟩⟩,⟨⟨Z933,(R Z4552 u96 96),Z7763,Z933⟩,⟨Z1835,(R Z5339 u20 20),Z1835,Z1835⟩,⟨(R u113 Z2719 113),(R (R (R Z5709 u96 96) u100 100) u103 103),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3594,(R Z6454 u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,Z6636,(R u1 Z39 1)⟩,⟨Z1172,(R (R (R Z5077 u20 20) u78 78) u96 96),Z1172,Z1172⟩,⟨Z2158,(R Z5462 u96 96),Z2158,Z2158⟩,⟨(R u113 Z2921 113),(R Z5822 u103 103),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z292,(R (R Z4272 u20 20) u96 96),Z7100,Z292⟩,⟨Z1386,(R (R (R Z5167 u78 78) u103 103) u112 112),Z1386,Z1386⟩,⟨(R u109 Z2324 109),(R (R Z5543 u100 100) u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6030,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4427 u96 96),Z7625,(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1556 29),(R (R (R Z5269 u79 79) u100 100) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2530 49),Z5637,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3456,(R Z6260 u35 35),Z3456,Z3456⟩⟩,⟨⟨Z984,Z4595,Z7835,Z984⟩,⟨Z1943,(R (R (R Z5365 u20 20) u96 96) u103 103),Z1943,Z1943⟩,⟨Z2771,(R (R (R Z5727 u96 96) u103 103) u112 112),Z2771,Z2771⟩,⟨Z3675,(R Z6482 u88 88),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4151 u78 78) u100 100),Z6682,(R u65 Z71 65)⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z5102 u78 78),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2199,(R (R Z5483 u103 103) u112 112),Z2199,Z2199⟩,⟨Z2979,(R Z5845 u112 112),Z2979,Z2979⟩⟩,⟨⟨(R u72 Z383 72),(R Z4312 u20 20),(R Z7323 u35 35),(R u72 Z383 72)⟩,⟨(R u76 Z1442 76),(R Z5189 u78 78),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2361 109),(R Z5564 u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3258 u128 128),Z6086,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4469 u96 96),(R Z7673 u88 88),(R Z694 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5294 u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2579 49),(R (R Z5658 u96 96) u112 112),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3501,(R Z6368 u35 35),Z3501,Z3501⟩⟩,⟨⟨(R Z1040 u88 88),(R Z4636 u103 103),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1971,(R (R (R Z5392 u20 20) u103 103) u112 112),Z1971,Z1971⟩,⟨Z2787,(R Z5748 u96 96),Z2787,Z2787⟩,⟨Z3724,Z6528,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4187 u78 78),(R (R Z6820 u35 35) u88 88),(R u65 Z128 65)⟩,⟨Z1321,(R Z5121 u78 78),Z1321,Z1321⟩,⟨Z2237,Z5504,Z2237,Z2237⟩,⟨(R u124 Z3028 124),Z5931,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z465,Z4348,Z7496,Z465⟩,⟨(R u93 Z1486 93),(R Z5222 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2457 u16 16),(R Z5590 u103 103),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u64 (R Z3290 u60 60) 64),Z6140,(R u64 (R Z3290 u60 60) 64),(R u64 (R Z3290 u60 60) 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4519 u96 96),Z7714,(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1760 u100 100),(R Z5320 u20 20),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2650 u20 20) u60 60),(R Z5683 u103 103),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,⟨Z3550,Z6418,Z3550,Z3550⟩⟩,⟨⟨Z1107,Z4679,Z1107,Z1107⟩,⟨Z2032,(R Z5417 u20 20),Z2032,Z2032⟩,⟨(R Z2834 u103 103),(R (R Z5774 u100 100) u112 112),(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z3793,Z6560,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,Z6604,(R u65 Z22 65)⟩,⟨Z1149,(R (R Z5058 u78 78) u79 79),Z1149,Z1149⟩,⟨(R u109 Z2122 109),(R Z5443 u96 96),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u64 Z2860 64),Z5803,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z247,(R Z4248 u79 79),Z6863,Z247⟩,⟨Z1363,(R (R Z5146 u78 78) u96 96),Z1363,Z1363⟩,⟨(R u45 Z2312 45),Z5528,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3092 124),Z6002,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u76 Z547 76),(R Z4403 u112 112),Z7548,(R u76 Z547 76)⟩,⟨(R u29 Z1506 29),(R Z5254 u79 79),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2517 113),(R Z5620 u112 112),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3378,Z6214,Z3378,Z3378⟩⟩,⟨⟨(R Z958 u20 20),(R Z4563 u100 100),(R Z7776 u35 35),(R Z958 u20 20)⟩,⟨(R Z1840 u35 35),(R Z5346 u20 20),(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨Z2749,(R (R Z5713 u96 96) u100 100),Z2749,Z2749⟩,⟨Z3614,(R (R Z6460 u35 35) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3887,Z6654,(R u1 Z43 1)⟩,⟨(R Z1196 u88 88),(R (R Z5084 u20 20) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2173,(R Z5466 u100 100),Z2173,Z2173⟩,⟨Z2942,(R Z5827 u103 103),Z2942,Z2942⟩⟩,⟨⟨Z315,(R (R Z4282 u20 20) u103 103),Z7154,Z315⟩,⟨Z1406,(R (R Z5173 u78 78) u112 112),Z1406,Z1406⟩,⟨Z2329,(R Z5549 u100 100),Z2329,Z2329⟩,⟨Z3158,Z6050,Z3158,Z3158⟩⟩,⟨⟨(R u76 Z607 76),(R Z4439 u103 103),(R (R Z7643 u35 35) u88 88),(R u76 Z607 76)⟩,⟨(R u29 Z1566 29),(R (R Z5276 u79 79) u100 100),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2550 113),Z5642,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3463,Z6270,Z3463,Z3463⟩⟩,⟨⟨Z1017,(R Z4603 u112 112),Z1017,Z1017⟩,⟨Z1948,(R (R Z5369 u20 20) u96 96),Z1948,Z1948⟩,⟨Z2775,(R Z5732 u96 96),Z2775,Z2775⟩,⟨Z3688,Z6496,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4159 u78 78) u103 103),Z6694,(R u1 Z90 1)⟩,⟨(R u29 Z1267 29),(R Z5106 u78 78),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2212,Z5488,Z2212,Z2212⟩,⟨(R u124 Z2986 124),Z5852,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4316,(R Z7344 u35 35),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u124 (R u76 Z1449 76) 124),(R (R (R Z5198 u20 20) u79 79) u100 100),(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,⟨(R u45 Z2384 45),Z5570,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3263,Z6106,Z3263,Z3263⟩⟩,⟨⟨(R Z746 u16 16),(R Z4484 u103 103),(R Z7688 u35 35),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5301 u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2602 113),(R Z5663 u100 100),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3527,Z6378,Z3527,Z3527⟩⟩,⟨⟨(R u29 Z1057 29),Z4651,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1975,(R (R Z5398 u20 20) u112 112),Z1975,Z1975⟩,⟨Z2803,(R Z5754 u100 100),Z2803,Z2803⟩,⟨Z3737,(R Z6536 u35 35),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R Z4196 u79 79),Z6835,(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1328,(R (R Z5127 u78 78) u96 96),Z1328,Z1328⟩,⟨Z2241,(R Z5510 u96 96),Z2241,Z2241⟩,⟨(R u124 Z3032 124),Z5960,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z483 u12 12),Z4356,(R Z7507 u88 88),(R Z483 u12 12)⟩,⟨(R u93 Z1490 93),(R (R Z5230 u79 79) u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2494 49),(R Z5599 u96 96),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3323,Z6148,Z3323,Z3323⟩⟩,⟨⟨(R Z907 u20 20),(R Z4527 u96 96),(R Z7733 u35 35),(R Z907 u20 20)⟩,⟨Z1811,(R Z5326 u20 20),Z1811,Z1811⟩,⟨(R (R Z2654 u20 20) u60 60),Z5691,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,⟨Z3568,Z6426,Z3568,Z3568⟩⟩,⟨⟨Z1114,Z4691,Z1114,Z1114⟩,⟨Z2038,(R Z5421 u100 100),Z2038,Z2038⟩,⟨(R Z2839 u103 103),(R (R Z5781 u100 100) u112 112),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3799,(R Z6572 u35 35),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3875,Z6614,(R u65 Z28 65)⟩,⟨Z1155,(R (R (R Z5062 u78 78) u79 79) u96 96),Z1155,Z1155⟩,⟨Z2140,Z5450,Z2140,Z2140⟩,⟨Z2878,(R Z5809 u112 112),Z2878,Z2878⟩⟩,⟨⟨Z267,(R Z4255 u20 20),Z6878,Z267⟩,⟨Z1370,(R (R Z5156 u78 78) u100 100),Z1370,Z1370⟩,⟨(R u109 Z2316 109),(R Z5533 u96 96),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u124 Z3099 124) u128 128),Z6010,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u76 Z593 76),Z4407,(R Z7574 u88 88),(R u76 Z593 76)⟩,⟨(R u29 Z1510 29),(R (R (R Z5260 u79 79) u96 96) u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2522,(R Z5625 u103 103),Z2522,Z2522⟩,⟨Z3417,Z6242,Z3417,Z3417⟩⟩,⟨⟨Z967,(R (R Z4569 u100 100) u112 112),(R Z7783 u35 35),Z967⟩,⟨(R u109 Z1917 109),(R (R Z5352 u20 20) u96 96),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2757,(R Z5718 u96 96),Z2757,Z2757⟩,⟨Z3620,(R Z6466 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4126 u20 20) u78 78),Z6662,(R u65 Z63 65)⟩,⟨Z1200,(R (R Z5092 u78 78) u100 100),Z1200,Z1200⟩,⟨Z2182,(R Z5472 u100 100),Z2182,Z2182⟩,⟨Z2965,(R Z5833 u103 103),Z2965,Z2965⟩⟩,⟨⟨Z320,(R (R Z4294 u20 20) u112 112),Z7242,Z320⟩,⟨Z1410,(R (R Z5178 u78 78) u112 112),Z1410,Z1410⟩,⟨(R u45 Z2333 45),(R Z5554 u112 112),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3205 u128 128),Z6064,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u76 Z611 76),(R Z4451 u112 112),(R Z7649 u88 88),(R u76 Z611 76)⟩,⟨(R u93 Z1590 93),(R (R Z5280 u79 79) u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2554 113),Z5648,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3488,Z6278,Z3488,Z3488⟩⟩,⟨⟨Z1024,Z4619,Z1024,Z1024⟩,⟨Z1956,(R (R (R Z5374 u20 20) u100 100) u103 103),Z1956,Z1956⟩,⟨Z2779,(R Z5737 u96 96),Z2779,Z2779⟩,⟨Z3708,Z6504,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4168 u78 78),(R Z6797 u35 35),(R u1 Z102 1)⟩,⟨(R u93 Z1292 93),(R (R Z5110 u78 78) u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2223,Z5493,Z2223,Z2223⟩,⟨Z2990,Z5858,Z2990,Z2990⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z4330 u100 100),(R Z7362 u35 35),(R (R u72 Z402 72) u88 88)⟩,⟨(R u124 (R u76 Z1459 76) 124),(R Z5209 u79 79),(R u124 (R u76 Z1459 76) 124),(R u124 (R u76 Z1459 76) 124)⟩,⟨(R u45 Z2394 45),Z5575,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u64 Z3272 64),Z6120,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z830,(R Z4496 u112 112),Z7693,Z830⟩,⟨Z1725,(R (R Z5306 u79 79) u112 112),Z1725,Z1725⟩,⟨(R u113 Z2612 113),(R Z5671 u100 100),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3536,(R Z6402 u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u93 Z1082 93),Z4659,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1987,(R Z5404 u20 20),Z1987,Z1987⟩,⟨Z2810,(R Z5760 u100 100),Z2810,Z2810⟩,⟨Z3756,Z6544,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R (R Z4211 u79 79) u96 96),Z6841,(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1342,(R Z5132 u78 78),Z1342,Z1342⟩,⟨Z2247,Z5515,Z2247,Z2247⟩,⟨Z3037,Z5974,Z3037,Z3037⟩⟩,⟨⟨(R u76 Z499 76),(R Z4377 u96 96),Z7526,(R u76 Z499 76)⟩,⟨(R u93 Z1494 93),(R (R Z5236 u79 79) u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2503 49),(R (R Z5603 u96 96) u112 112),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3333,Z6158,Z3333,Z3333⟩⟩,⟨⟨Z923,(R (R Z4533 u96 96) u112 112),(R Z7738 u35 35),Z923⟩,⟨(R Z1815 u100 100),(R (R Z5330 u20 20) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u124 Z2665 124),Z5697,(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3574,Z6434,Z3574,Z3574⟩⟩,⟨⟨Z1119,(R Z4696 u112 112),Z1119,Z1119⟩,⟨Z2047,(R Z5426 u112 112),Z2047,Z2047⟩,⟨Z2844,(R Z5788 u100 100),Z2844,Z2844⟩,⟨Z3816,(R Z6578 u35 35),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3879,Z6624,Z35⟩,⟨Z1165,(R (R Z5069 u78 78) u79 79),Z1165,Z1165⟩,⟨Z2152,(R Z5457 u96 96),Z2152,Z2152⟩,⟨(R (R Z2891 u88 88) u128 128),Z5816,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u72 Z277 72),(R Z4262 u20 20),Z6994,(R u72 Z277 72)⟩,⟨Z1382,(R Z5161 u78 78),Z1382,Z1382⟩,⟨(R u109 Z2320 109),(R (R Z5537 u96 96) u112 112),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R u124 Z3103 124) u128 128),Z6018,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z598 76) 80),Z4417,(R Z7600 u35 35),(R u80 (R u76 Z598 76) 80)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5264 u79 79) u96 96),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u49 Z2526 49),(R Z5630 u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3451,Z6252,Z3451,Z3451⟩⟩,⟨⟨Z971,(R Z4584 u100 100),Z7810,Z971⟩,⟨Z1934,(R Z5361 u20 20),Z1934,Z1934⟩,⟨Z2764,(R Z5723 u96 96),Z2764,Z2764⟩,⟨Z3641,(R Z6474 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4143 u78 78),Z6676,(R u65 Z67 65)⟩,⟨Z1216,(R Z5096 u78 78),Z1216,Z1216⟩,⟨Z2186,Z5479,Z2186,Z2186⟩,⟨(R u124 Z2973 124),Z5839,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u72 Z332 72),(R Z4299 u20 20),Z7285,(R u72 Z332 72)⟩,⟨Z1414,(R (R Z5183 u78 78) u112 112),Z1414,Z1414⟩,⟨(R u45 Z2337 45),(R Z5559 u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3209,Z6074,Z3209,Z3209⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4463,(R (R Z7655 u35 35) u88 88),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u64 Z1613 64),(R (R (R Z5287 u79 79) u103 103) u112 112),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u113 Z2558 113),(R Z5654 u96 96),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3495,Z6350,Z3495,Z3495⟩⟩,⟨⟨Z1031,(R Z4628 u103 103),Z1031,Z1031⟩,⟨Z1963,(R (R Z5381 u20 20) u100 100),Z1963,Z1963⟩,⟨Z2783,(R Z5742 u96 96),Z2783,Z2783⟩,⟨Z3716,Z6510,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4176 u78 78),(R Z6809 u35 35),(R u65 Z118 65)⟩,⟨Z1307,(R (R Z5116 u78 78) u96 96),Z1307,Z1307⟩,⟨Z2232,Z5498,Z2232,Z2232⟩,⟨Z3011,(R Z5865 u112 112),Z3011,Z3011⟩⟩,⟨⟨(R u65 Z440 65),(R Z4338 u103 103),Z7379,(R u65 Z440 65)⟩,⟨(R u29 Z1477 29),(R Z5216 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2398 45),(R Z5580 u112 112),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u64 Z3279 64),Z6132,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4508,(R Z7699 u35 35),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1737,(R Z5313 u20 20),Z1737,Z1737⟩,⟨(R u113 Z2616 113),Z5676,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3543,Z6410,Z3543,Z3543⟩⟩,⟨⟨Z1098,Z4671,Z1098,Z1098⟩,⟨(R Z2002 u35 35),(R (R Z5410 u20 20) u112 112),(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨Z2820,(R (R Z5767 u100 100) u103 103),Z2820,Z2820⟩,⟨Z3763,Z6552,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z4224 u79 79) u103 103),(R Z6849 u35 35),(R u76 Z175 76)⟩,⟨Z1354,(R Z5137 u78 78),Z1354,Z1354⟩,⟨(R u76 Z2272 76),Z5520,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3044,(R Z5984 u88 88),Z3044,Z3044⟩⟩,⟨⟨Z512,(R Z4381 u100 100),(R Z7534 u35 35),Z512⟩,⟨(R u93 Z1498 93),(R (R Z5242 u79 79) u112 112),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2509 113),(R Z5608 u100 100),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3351,(R Z6186 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z927,(R Z4540 u96 96),Z7748,Z927⟩,⟨Z1831,(R Z5334 u20 20),Z1831,Z1831⟩,⟨(R Z2677 u100 100),Z5703,(R Z2677 u100 100),(R Z2677 u100 100)⟩,⟨Z3585,Z6444,Z3585,Z3585⟩⟩,⟨⟨Z1139,(R Z4707 u112 112),Z1139,Z1139⟩,⟨(R (R (R Z2077 u100 100) u103 103) u112 112),(R Z5432 u96 96),(R (R (R Z2077 u100 100) u103 103) u112 112),(R (R (R Z2077 u100 100) u103 103) u112 112)⟩,⟨(R u64 Z2849 64),(R Z5794 u103 103),(R u64 Z2849 64),(R u64 Z2849 64)⟩,⟨Z3842,(R Z6586 u35 35),Z3842,Z3842⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35345 ok35345)
