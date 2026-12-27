import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s36210 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2072827) (lf 828739301813977100) (lf 57349)) (node (lf 35736342749209) (lf 1080971123422527516) (lf 1044949469739221060) (lf 35736342749209)) (node (lf 12953559221) (lf 918817895323631640) (lf 12953559221) (lf 12953559221)) (node (lf 8389369885) (lf 137998776172566) (lf 8389369885) (lf 8389369885))) (node (node (lf 10268778629) (lf 3424537) (lf 6789077440436839301140) (lf 10268778629)) (node (lf 1044936279761125512) (lf 963880284506996808) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 7047028745) (lf 819750798149206062) (lf 7047028745) (lf 7047028745)) (node (lf 7315693605) (lf 972874286937866288) (lf 7315693605) (lf 7315693605))) (node (node (lf 83418980840614172431630340) (lf 3293511) (lf 747687700647411744) (lf 83418980840614172431630340)) (node (lf 8781505959233624260750) (lf 116558836432926) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843418185) (lf 9298122893429356281928) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057627309) (lf 1130538762373087342) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 31338296188949) (lf 3383707) (lf 9076734923155465437220) (lf 31338296188949)) (node (lf 101717107859607) (lf 117661166649416) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 972854491231772684) (lf 1777753) (lf 1777753)) (node (lf 111830139851395719213236274) (lf 8707800026287440527368) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 1335443) (lf 8523849825) (lf 9076861010750892507148) (lf 1335443)) (node (lf 1351717) (lf 878297596391964716) (lf 9076843033735778336848) (lf 1351717)) (node (lf 4228243487) (lf 9298023790048298139676) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 96767425511456) (lf 6376054815) (lf 6376054815))) (node (node (lf 9887652997285959254020) (lf 3195173) (lf 7969786154746709934100) (lf 9887652997285959254020)) (node (lf 26941055082509) (lf 1135024766928781398) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 7379517383576880857140) (lf 1663051) (lf 1663051)) (node (lf 7449927719) (lf 1130531062167699512) (lf 7449927719) (lf 7449927719))) (node (node (lf 7822122132367603810436) (lf 3424597) (lf 1107982273275625504) (lf 7822122132367603810436)) (node (lf 132504104607919) (lf 131952938975276) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430150867) (lf 85221547401228) (lf 14430150867) (lf 14430150867)) (node (lf 61030076637231) (lf 7969633025762309292040) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 119307280507017) (lf 13087653934) (lf 8781623047872106397734) (lf 119307280507017)) (node (lf 3825655861) (lf 16912449614) (lf 3825655861) (lf 3825655861)) (node (lf 5973385241) (lf 738675560569667598) (lf 5973385241) (lf 5973385241)) (node (lf 134706483601589) (lf 8559928838321111941132) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 1062927584633028622) (lf 11074084997)) (node (lf 12282355879) (lf 918841538044854318) (lf 9003083094431732973676) (lf 12282355879)) (node (lf 869299194305118384) (lf 1080950780444147742) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1013431976714764496) (lf 828752501791981604) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 43433863536651) (lf 3211569) (lf 9003074038853966594068) (lf 43433863536651)) (node (lf 8707709976289488486564) (lf 109961363914776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928551661581) (lf 864791192469504054) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175145189) (lf 134150821412932) (lf 16175145189) (lf 16175145189))) (node (node (lf 87421443301523) (lf 3408225) (lf 1044953867785797664) (lf 87421443301523)) (node (lf 1482805) (lf 105565196386356) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 1130500272620437512) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856946225) (lf 9076473698983914684424) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1302683) (lf 16107724912) (lf 8707836077074692112432) (lf 1302683)) (node (lf 864792845495992472) (lf 5829873772398985314328) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 977398781112287384) (lf 1130534357884059662) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 69826975031351) (lf 747674506507845644) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 9597689991) (lf 3326217) (lf 8781442890692871716878) (lf 9597689991)) (node (lf 12416508041) (lf 1080971125167358006) (lf 12416508041) (lf 12416508041)) (node (lf 5302198279) (lf 900814488709169196) (lf 5302198279) (lf 5302198279)) (node (lf 1925351) (lf 936839992360697894) (lf 1925351) (lf 1925351))) (node (node (lf 1543675923) (lf 3473723) (lf 9076590800270807924758) (lf 1543675923)) (node (lf 91277957943849737030778894) (lf 112160655638556) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5436465227) (lf 1135012667535769664) (lf 5436465227) (lf 5436465227)) (node (lf 62129722466349) (lf 1130533264412213352) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7896026205551489900690) (lf 3244399) (lf 8560081973902582349860) (lf 7896026205551489900690)) (node (lf 9002857885867424759956) (lf 123157516910646) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7986683991) (lf 1130538755527983112) (lf 7986683991) (lf 7986683991)) (node (lf 7583965233) (lf 8707655911099364409352) (lf 7583965233) (lf 7583965233))) (node (node (lf 990895282651873420) (lf 1135014318682636312) (lf 8707800052675719594040) (lf 990895282651873420)) (node (lf 1466539) (lf 7084360455804573614104) (lf 1466539) (lf 1466539)) (node (lf 1827027) (lf 936833944576983060) (lf 1827027) (lf 1827027)) (node (lf 7986815065) (lf 8560027917512914272268) (lf 7986815065) (lf 7986815065))))) (node (node (node (node (lf 1106053) (lf 8389566573) (lf 9076626823570268815372) (lf 1106053)) (node (lf 53328528777241) (lf 774708756708950046) (lf 1044953867785797700) (lf 53328528777241)) (node (lf 12685058221) (lf 83571340066840) (lf 12685058221) (lf 12685058221)) (node (lf 15101304989) (lf 1044920335768289302) (lf 15101304989) (lf 15101304989))) (node (node (lf 1138699) (lf 3473693) (lf 828743699054985236) (lf 1138699)) (node (lf 3154468875) (lf 1008918477656555596) (lf 3154468875) (lf 3154468875)) (node (lf 48933166948361) (lf 8855301942174068244526) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906709733) (lf 1062946279485440048) (lf 15906709733) (lf 15906709733))) (node (node (lf 99516339626131) (lf 3440973) (lf 936838887815544864) (lf 99516339626131)) (node (lf 62126769446959) (lf 138549069316126) (lf 62126769446959) (lf 62126769446959)) (node (lf 123709085556937) (lf 1135017065716875336) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104127393965) (lf 5460866824533992112136) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 48932092846101) (lf 3506559) (lf 9002983975657512042532) (lf 48932092846101)) (node (lf 105015642742935) (lf 13422805064) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106603545) (lf 1062926485121359884) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577880275) (lf 8781623031379431981064) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 872488965) (lf 1040449) (lf 7674521152677973508110) (lf 872488965)) (node (lf 10773348923200854310916) (lf 918841537910636588) (lf 9076897076931306881104) (lf 10773348923200854310916)) (node (lf 12953575599) (lf 7822338307344378200092) (lf 12953575599) (lf 12953575599)) (node (lf 15101321431) (lf 114359611818016) (lf 15101321431) (lf 15101321431))) (node (node (lf 95118293049477) (lf 3162407) (lf 8707691946493453205524) (lf 95118293049477)) (node (lf 59926403915789) (lf 123156242088032) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 7527172400960118521908) (lf 13758980235) (lf 13758980235)) (node (lf 16040927463) (lf 1130534360702631992) (lf 16040927463) (lf 16040927463))) (node (node (lf 7822230220957885309060) (lf 3424599) (lf 1062950674377408544) (lf 7822230220957885309060)) (node (lf 16174817457) (lf 100067235512366) (lf 16174817457) (lf 16174817457)) (node (lf 14430134419) (lf 135250333098102) (lf 14430134419) (lf 14430134419)) (node (lf 110620845065368920025317422) (lf 5534689829625983565832) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 119309428007061) (lf 12886237248) (lf 9076870032243798425638) (lf 119309428007061)) (node (lf 3825639449) (lf 138552693194836) (lf 3825639449) (lf 3825639449)) (node (lf 5973286937) (lf 792718756098211854) (lf 5973286937) (lf 5973286937)) (node (lf 1135041812513980628) (lf 5534689831825006821388) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 738671712145571973) (lf 3293443) (lf 6125057700878335901710) (lf 738671712145571973)) (node (lf 15503646887) (lf 107214061682734) (lf 15503646887) (lf 15503646887)) (node (lf 106115624272048) (lf 7379508371979579588652) (lf 106115624272048) (lf 106115624272048)) (node (lf 123709958062288) (lf 936838890701586468) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 9961593097067773902854) (lf 3375413) (lf 972859988789952534) (lf 9961593097067773902854)) (node (lf 1433647) (lf 117657945423896) (lf 1433647) (lf 1433647)) (node (lf 130306155323595) (lf 963870381587415094) (lf 130306155323595) (lf 130306155323595)) (node (lf 1925227) (lf 1044949473161969744) (lf 1925227) (lf 1925227))) (node (node (lf 100615985504407) (lf 3309923) (lf 1108016358136594464) (lf 100615985504407)) (node (lf 31339638464533) (lf 116560312827956) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307530389) (lf 137997836648456) (lf 119311307530389) (lf 119311307530389)) (node (lf 7584211025) (lf 972852292208558088) (lf 7584211025) (lf 7584211025))) (node (node (lf 18143888187405) (lf 1597566) (lf 9076843016143592292400) (lf 18143888187405)) (node (lf 516147) (lf 6420178589958019465240) (lf 516147) (lf 516147)) (node (lf 761939) (lf 698140415546802196) (lf 761939) (lf 761939)) (node (lf 135805928259766) (lf 972854491231813644) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 11208351879) (lf 3522827) (lf 1107963581578117134) (lf 11208351879)) (node (lf 11879620745) (lf 900827140743299136) (lf 11879620745) (lf 11879620745)) (node (lf 1468229559387750406) (lf 918828887218683948) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 1990891) (lf 1130531060959739942) (lf 1990891) (lf 1990891))) (node (node (lf 14161191059) (lf 3375425) (lf 972859988790247446) (lf 14161191059)) (node (lf 96218744414351) (lf 123155772080156) (lf 96218744414351) (lf 96218744414351)) (node (lf 7449731147) (lf 963875881829974080) (lf 7449731147) (lf 7449731147)) (node (lf 110016382146554406048989228) (lf 1130537662458789992) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1253401) (lf 3482023) (lf 7969822192339821985828) (lf 1253401)) (node (lf 34638441930791) (lf 109964048269376) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511432038939215151126) (lf 85221546655756) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192107185) (lf 8707691939896383438856) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 86441664234464075638292494) (lf 878288799225069596) (lf 8781623057767711047736) (lf 86441664234464075638292494)) (node (lf 2056363) (lf 819738703521300504) (lf 2056363) (lf 2056363)) (node (lf 1728715) (lf 1062934734143586324) (lf 1728715) (lf 1728715)) (node (lf 958521) (lf 6789149493632830849036) (lf 958521) (lf 958521))))) (node (node (node (node (lf 1597573) (lf 1139548161054703804) (lf 1071933684510654476) (lf 1597573)) (node (lf 10625756967207516225560) (lf 819744752982736926) (lf 1108004263508508740) (lf 10625756967207516225560)) (node (lf 16980091053) (lf 7084261378811794538524) (lf 16980091053) (lf 16980091053)) (node (lf 14832738461) (lf 1130534358420930582) (lf 14832738461) (lf 14832738461))) (node (node (lf 11476770955) (lf 3408159) (lf 1098959680723746836) (lf 11476770955)) (node (lf 11745452171) (lf 131954482479182) (lf 11745452171) (lf 11745452171)) (node (lf 128107668971721) (lf 9298059828740921819182) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906676901) (lf 1107982273275625499) (lf 15906676901) (lf 15906676901))) (node (node (lf 117108525703317) (lf 3457359) (lf 1107975676205760544) (lf 117108525703317)) (node (lf 1369155862660497452) (lf 100067101294636) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 131955422757064) (lf 116556688949326) (lf 131955422757064) (lf 131955422757064)) (node (lf 9298240007368015970476) (lf 6124949611188743929864) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 48932092846089) (lf 13087473688) (lf 7969786164642314584102) (lf 48932092846089)) (node (lf 9076653869361651925158) (lf 123158993305676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973401673) (lf 1098963530625744908) (lf 5973401673) (lf 5973401673)) (node (lf 7852679253) (lf 9076842994153359736840) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 1409392645) (lf 1024065) (lf 9076473702282449567758) (lf 1409392645)) (node (lf 15369347237) (lf 1080971124496269356) (lf 9076843038133824847960) (lf 15369347237)) (node (lf 12819226783) (lf 819742002056183838) (lf 12819226783) (lf 12819226783)) (node (lf 53332555735073) (lf 129752774836256) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 918820095354028164) (lf 3309863) (lf 1044916484390289428) (lf 918820095354028164)) (node (lf 103915728511141) (lf 138551552360572) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388921925) (lf 7822338320538517733428) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911015) (lf 118757658394692) (lf 16040911015) (lf 16040911015))) (node (node (lf 47832447000599) (lf 3359067) (lf 127550328700960) (lf 47832447000599)) (node (lf 3691405331) (lf 11677581358) (lf 3691405331) (lf 3691405331)) (node (lf 64327135158341) (lf 698140414741495816) (lf 64327135158341) (lf 64327135158341)) (node (lf 1080995317913796782) (lf 7674512142180183867400) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 972878684850667668) (lf 13691805772) (lf 7969822198936891752496) (lf 972878684850667668)) (node (lf 12416639157) (lf 138552827412566) (lf 12416639157) (lf 12416639157)) (node (lf 123709622509769) (lf 78073580519438) (lf 123709622509769) (lf 123709622509769)) (node (lf 9298262528114529304756) (lf 8559955859918876213260) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 2617319431) (lf 3514795) (lf 7674584203072756809742) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 1008905283517022260) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734412161093) (lf 9297969755648862617644) (lf 46734412161093) (lf 46734412161093)) (node (lf 827427) (lf 1071946881670430756) (lf 827427) (lf 827427))) (node (node (lf 96217938911367) (lf 3359031) (lf 6493992586751244533782) (lf 96217938911367)) (node (lf 61026184060967) (lf 10201579544) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323533) (lf 1135007170112225334) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726059) (lf 1130538760359821392) (lf 15906726059) (lf 15906726059))) (node (node (lf 118209782161559) (lf 3309929) (lf 747687702660694052) (lf 118209782161559)) (node (lf 93091568025198314593337364) (lf 138550545711156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134705007206549) (lf 1044920334828765192) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129722695761) (lf 7674584199774221926408) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 85837127663781805736280084) (lf 878288798956634136) (lf 936849882932084792) (lf 85837127663781805736280084)) (node (lf 1548467) (lf 711652312464211992) (lf 1548467) (lf 1548467)) (node (lf 778267) (lf 747682760227078164) (lf 778267) (lf 778267)) (node (lf 1112522164304265398) (lf 1098955282677235724) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1188963496369373188) (lf 3244303) (lf 8781695092272004923406) (lf 1188963496369373188)) (node (lf 15637717129) (lf 963877535526600768) (lf 15637717129) (lf 15637717129)) (node (lf 5973286981) (lf 9298077842039919706156) (lf 5973286981) (lf 5973286981)) (node (lf 1990819) (lf 1098969578946330662) (lf 1990819) (lf 1990819))) (node (node (lf 1220629) (lf 3195205) (lf 8781587010278994346006) (lf 1220629)) (node (lf 131404458746023) (lf 94568603549726) (lf 131404458746023) (lf 131404458746023)) (node (lf 6375989263) (lf 1135012667670364224) (lf 6375989263) (lf 6375989263)) (node (lf 132507057873069) (lf 1130534364192292972) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 48929945346069) (lf 3449251) (lf 972867685371641892) (lf 48929945346069)) (node (lf 30239992635415) (lf 117660629778496) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610110881943) (lf 792710503452598284) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507057856721) (lf 936823494653018120) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 105014031999119) (lf 810737553593761820) (lf 9003056044246666379320) (lf 105014031999119)) (node (lf 4362575925) (lf 7527172385566955733016) (lf 4362575925) (lf 4362575925)) (node (lf 9224371956932425629850) (lf 1130538756333289492) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 860249) (lf 8707610877302113878028) (lf 860249) (lf 860249))))) (node (node (node (node (lf 1597575) (lf 8523800687) (lf 8781623033578455236620) (lf 1597575)) (node (lf 1351843) (lf 1134996726899245086) (lf 1099008059235991620) (lf 1351843)) (node (lf 4362592287) (lf 783712102304301084) (lf 4362592287) (lf 4362592287)) (node (lf 8523620447) (lf 1130538756467507222) (lf 8523620447) (lf 8523620447))) (node (node (lf 7453250302387237781643) (lf 3522847) (lf 6789140490831622602772) (lf 7453250302387237781643)) (node (lf 1417261) (lf 1135023665269669972) (lf 1417261) (lf 1417261)) (node (lf 118761216090248) (lf 954858786970566702) (lf 118761216090248) (lf 118761216090248)) (node (lf 7449944167) (lf 138001057873976) (lf 7449944167) (lf 7449944167))) (node (node (lf 117108525670533) (lf 3244369) (lf 96761587040288) (lf 117108525670533)) (node (lf 106114751783085) (lf 11543363628) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728595) (lf 1135023662786642004) (lf 1728595) (lf 1728595)) (node (lf 69826572574799) (lf 7969624018563054534664) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 84122774184073) (lf 13087522846) (lf 972868784883269670) (lf 84122774184073)) (node (lf 9076653868811560468630) (lf 14227767374) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288981) (lf 698139315632504846) (lf 6510288981) (lf 6510288981)) (node (lf 7852433461) (lf 639588115048153100) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 4630683653) (lf 925761) (lf 828740400520101902) (lf 4630683653)) (node (lf 10846928735012479320070) (lf 878307492130979886) (lf 9076870059731589120088) (lf 10846928735012479320070)) (node (lf 4362543153) (lf 9298059819944828796958) (lf 4362543153) (lf 4362543153)) (node (lf 6510223393) (lf 135248185573408) (lf 6510223393) (lf 6510223393))) (node (node (lf 918828892453707908) (lf 3457325) (lf 8560226080294565445652) (lf 918828892453707908)) (node (lf 103915460010125) (lf 95667712540696) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928820162629) (lf 7379562420672666271798) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584161865) (lf 129752774836292) (lf 7584161865) (lf 7584161865))) (node (node (lf 47832447049751) (lf 3490139) (lf 1044949469739221024) (lf 47832447049751)) (node (lf 12282388627) (lf 131953073193006) (lf 12282388627) (lf 12282388627)) (node (lf 51132995510293) (lf 738675560167014408) (lf 51132995510293) (lf 51132995510293)) (node (lf 131407344877742) (lf 675614713043927048) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 237595) (lf 14362894422) (lf 1062946276330995760) (lf 237595)) (node (lf 12953526453) (lf 15033417824) (lf 12953526453) (lf 12953526453)) (node (lf 123709622493337) (lf 1044920335231418382) (lf 123709622493337) (lf 123709622493337)) (node (lf 8523800663) (lf 675616914483101708) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 122887) (lf 3211529) (lf 9002749776382260445198) (lf 122887)) (node (lf 15637733541) (lf 878307492667850806) (lf 15637733541) (lf 15637733541)) (node (lf 11953940561512800755716) (lf 7527136367765052981292) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1925349) (lf 828753601303609382) (lf 1925349) (lf 1925349))) (node (node (lf 95668115988618) (lf 3277113) (lf 8560027923010472411158) (lf 95668115988618)) (node (lf 34637770711055) (lf 98966515908636) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062963875027697804) (lf 900825487046672448) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9224444023324234301610) (lf 1071975468972752984) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 118208171532423) (lf 3244397) (lf 6789194542823244169252) (lf 118208171532423)) (node (lf 134702591025301) (lf 112162400469046) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098999269653364884) (lf 1130534357481406472) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 62129722499121) (lf 6789194527430081380360) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 121506572181645) (lf 954852741401444376) (lf 1098979471933341752) (lf 121506572181645)) (node (lf 1564851) (lf 7527055291976643887128) (lf 1564851) (lf 1564851)) (node (lf 1810643) (lf 828747553519894548) (lf 1810643) (lf 1810643)) (node (lf 7986913337) (lf 6789140486433576091660) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 1188989885655097350) (lf 3162391) (lf 9003083042754686468110) (lf 1188989885655097350)) (node (lf 15637880969) (lf 918844280247222307) (lf 15637880969) (lf 15637880969)) (node (lf 7047094345) (lf 819750794927980590) (lf 7047094345) (lf 7047094345)) (node (lf 7852597349) (lf 1130504673351368752) (lf 7852597349) (lf 7852597349))) (node (node (lf 46732801155093) (lf 3162439) (lf 9076843001849941131286) (lf 46732801155093)) (node (lf 8781505959783715651750) (lf 105563719991326) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535523156041) (lf 8855392028460266979400) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104396091621) (lf 1108015261108060268) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 31337759301641) (lf 3473789) (lf 8560226089090658467876) (lf 31337759301641)) (node (lf 93696104730989123407855654) (lf 12885934144) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571222) (lf 1130504670935449612) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1085498367919587504) (lf 1098953083654275080) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 999903581552459918) (lf 954852741669879836) (lf 9003083065844430651448) (lf 999903581552459918)) (node (lf 4094074909) (lf 8855337958876459368472) (lf 4094074909) (lf 4094074909)) (node (lf 8389369941) (lf 792718756635082774) (lf 8389369941) (lf 8389369941)) (node (lf 1024123) (lf 8560081960708442816524) (lf 1024123) (lf 1024123)))))) (node (node (node (node (node (lf 155653) (lf 2056435) (lf 7674674273965792755724) (lf 155653)) (node (lf 53328528793625) (lf 1135014318951071772) (lf 1062963868517138500) (lf 53328528793625)) (node (lf 12953559213) (lf 963853888912998424) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 936833944711200790) (lf 15101305045) (lf 15101305045))) (node (node (lf 13490004101) (lf 3375389) (lf 7969669061156398088212) (lf 13490004101)) (node (lf 1044936280432230536) (lf 1135017070347386952) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 57729796874309) (lf 7527136368864564609070) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564549) (lf 1130522265537675312) (lf 7852564549) (lf 7852564549))) (node (node (lf 86321931657363) (lf 3342663) (lf 792723697592205344) (lf 86321931657363)) (node (lf 1450033) (lf 117658348077086) (lf 1450033) (lf 1450033)) (node (lf 12396716465226540220488) (lf 963880279876485192) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 139104127590605) (lf 1108019656671526939) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 48930482233365) (lf 3408255) (lf 8560262117887677497380) (lf 48930482233365)) (node (lf 135802102669479) (lf 123158724870216) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348821) (lf 972854493581082636) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577896691) (lf 9076734907762302648328) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1597587) (lf 8523849793) (lf 9076870017950147264524) (lf 1597587)) (node (lf 55528894341157) (lf 878307491996762156) (lf 8781713142954398154832) (lf 55528894341157)) (node (lf 8523341871) (lf 864776898818342940) (lf 8523341871) (lf 8523341871)) (node (lf 8523604047) (lf 101165472088096) (lf 8523604047) (lf 8523604047))) (node (node (lf 9887797121270128132100) (lf 3227941) (lf 9002803822876323872788) (lf 9887797121270128132100)) (node (lf 59926672416805) (lf 117660831432790) (lf 59926672416805) (lf 59926672416805)) (node (lf 5302231115) (lf 7822284277342989189172) (lf 5302231115) (lf 5302231115)) (node (lf 974951) (lf 1062950677531951160) (lf 974951) (lf 974951))) (node (node (lf 7822230220957885309074) (lf 3539285) (lf 101159633616928) (lf 7822230220957885309074)) (node (lf 12953460909) (lf 138550008840236) (lf 12953460909) (lf 12953460909)) (node (lf 16309199059) (lf 90170356359204) (lf 16309199059) (lf 16309199059)) (node (lf 69826438291503) (lf 8559928836122088685576) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 119309428007063) (lf 12080930868) (lf 9002983976757023670310) (lf 119309428007063)) (node (lf 4362543159) (lf 1032270) (lf 4362543159) (lf 4362543159)) (node (lf 6510288969) (lf 738668412469018638) (lf 6510288969) (lf 6510288969)) (node (lf 139104664461525) (lf 8707502790911056789516) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 10000375941) (lf 3195139) (lf 1071934784021987342) (lf 10000375941)) (node (lf 11745419399) (lf 107214061289518) (lf 9076870070726705397868) (lf 11745419399)) (node (lf 869299194305118384) (lf 1134993975972691998) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1013431976714764496) (lf 90170355908644) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 25840603750407) (lf 3244337) (lf 9076861015148939018260) (lf 25840603750407)) (node (lf 8707655931444491223180) (lf 112160387203096) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947140) (lf 7896107283534492270646) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638241481) (lf 138005084799044) (lf 15638241481) (lf 15638241481))) (node (node (lf 100615582834835) (lf 3514795) (lf 1108004263508508704) (lf 100615582834835)) (node (lf 31339638579237) (lf 109963242962996) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974708232082422267924) (lf 828747552714588168) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7584211049) (lf 828737101985218568) (lf 7584211049) (lf 7584211049))) (node (node (lf 1269907) (lf 16912769148) (lf 8781623053369664536624) (lf 1269907)) (node (lf 516157) (lf 7084252369413516525592) (lf 516157) (lf 516157)) (node (lf 1008925627905540248) (lf 1098963530759962638) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 135805995245751) (lf 792710503452639244) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 10134560903) (lf 3440907) (lf 9076590795872761413646) (lf 10134560903)) (node (lf 15637880999) (lf 1135007172595253302) (lf 15637880999) (lf 15637880999)) (node (lf 5839118343) (lf 7822320301741961707564) (lf 5839118343) (lf 5839118343)) (node (lf 1990887) (lf 1130517866820010022) (lf 1990887) (lf 1990887))) (node (node (lf 82814444134824463330082835) (lf 3506491) (lf 7969822184643240591382) (lf 82814444134824463330082835)) (node (lf 97318524510351) (lf 10469621788) (lf 97318524510351) (lf 97318524510351)) (node (lf 7449747535) (lf 105561572622400) (lf 7449747535) (lf 7449747535)) (node (lf 68726792233005) (lf 1071984265065775208) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7896026202252887867526) (lf 3285391) (lf 9002803831672416895012) (lf 7896026202252887867526)) (node (lf 9002857884217955877012) (lf 131953610063926) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973401623) (lf 698136016963354636) (lf 5973401623) (lf 5973401623)) (node (lf 111225344864161882050265136) (lf 828737102790721544) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 8117414155484147122316) (lf 89620399243288) (lf 9002947957855609290808) (lf 8117414155484147122316)) (node (lf 1466523) (lf 7379508360984463310872) (lf 1466523) (lf 1466523)) (node (lf 1827019) (lf 1130522263658627092) (lf 1827019) (lf 1827019)) (node (lf 7986815033) (lf 8707601870102859120652) (lf 7986815033) (lf 7986815033))))) (node (node (node (node (lf 1138821) (lf 114852565098911132447113276) (lf 972854491232108556) (lf 1138821)) (node (lf 53330676293661) (lf 878296495940796446) (lf 1062968266563715140) (lf 53330676293661)) (node (lf 12685058205) (lf 7896161310237346398232) (lf 12685058205) (lf 12685058205)) (node (lf 16980353237) (lf 1130531059885998102) (lf 16980353237) (lf 16980353237))) (node (node (lf 1006739467) (lf 3490077) (lf 972858889278324756) (lf 1006739467)) (node (lf 11745468587) (lf 1080976073842098252) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 864786794422992942) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 1071953478740197424) (lf 16443580645) (lf 16443580645))) (node (node (lf 117108525670547) (lf 3457357) (lf 972867685371379744) (lf 117108525670547)) (node (lf 62126769446957) (lf 10604232734) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353741) (lf 112158642389068) (lf 132506252353741) (lf 132506252353741)) (node (lf 9298240007368016167116) (lf 5534653800828964536328) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 31338296188937) (lf 3539327) (lf 9076843009546522525732) (lf 31338296188937)) (node (lf 135802505322663) (lf 13690847308) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348809) (lf 1062934733606715404) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577880243) (lf 9002983960264349253640) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1409359877) (lf 8523751521) (lf 7969669057857863204878) (lf 1409359877)) (node (lf 10773348927598900822020) (lf 94568939372588) (lf 8707908156658962727000) (lf 10773348927598900822020)) (node (lf 12953575583) (lf 1134992876461064220) (lf 12953575583) (lf 12953575583)) (node (lf 15101321375) (lf 118757658394656) (lf 15101321375) (lf 15101321375))) (node (node (lf 112710479093893) (lf 3211559) (lf 9002839851673342902292) (lf 112710479093893)) (node (lf 90673421238059478307651596) (lf 123158389571680) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15772246155) (lf 7822320306140008218676) (lf 15772246155) (lf 15772246155)) (node (lf 16577798375) (lf 1130537659237564472) (lf 16577798375) (lf 16577798375))) (node (node (lf 1237015) (lf 3490135) (lf 1107986671322202144) (lf 1237015)) (node (lf 1080969475564880044) (lf 105564793733166) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16309182611) (lf 698134917183275016) (lf 16309182611) (lf 16309182611)) (node (lf 132507192090799) (lf 666607513789169672) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 119309428007049) (lf 13087801408) (lf 9076897053841562697766) (lf 119309428007049)) (node (lf 4362543129) (lf 14228111444) (lf 4362543129) (lf 4362543129)) (node (lf 103971162662587912732344344) (lf 828747553117241358) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1135041812513980596) (lf 666609712812425228) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 1105927) (lf 3350935) (lf 6493992582353198022670) (lf 1105927)) (node (lf 15503515783) (lf 819754099167117364) (lf 15503515783) (lf 15503515783)) (node (lf 106115490054320) (lf 7527082324569524437036) (lf 106115490054320) (lf 106115490054320)) (node (lf 123709823844560) (lf 972867689868099620) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 9961593105863866925062) (lf 3391797) (lf 1098960780235374614) (lf 9961593105863866925062)) (node (lf 26941189349415) (lf 123155503644696) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912724082829) (lf 8855401025763917086774) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449976939) (lf 1062963871671484496) (lf 7449976939) (lf 7449976939))) (node (node (lf 118208171548823) (lf 3178857) (lf 1108019656671526944) (lf 118208171548823)) (node (lf 64325255864357) (lf 117659824472116) (lf 64325255864357) (lf 64325255864357)) (node (lf 134705007239381) (lf 936833943771676680) (lf 134705007239381) (lf 134705007239381)) (node (lf 7584210993) (lf 1044909887320227848) (lf 7584210993) (lf 7584210993))) (node (node (lf 33537319477261) (lf 734172511369134104) (lf 9076861030542101807152) (lf 33537319477261)) (node (lf 417835) (lf 7084261376612771282968) (lf 417835) (lf 417835)) (node (lf 761931) (lf 1130485979774369812) (lf 761931) (lf 761931)) (node (lf 135805928128694) (lf 1044912086343483404) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 11208417415) (lf 3195149) (lf 8781587005880947834894) (lf 11208417415)) (node (lf 15637815461) (lf 918841539252813888) (lf 15637815461) (lf 15637815461)) (node (lf 1468229559387799558) (lf 7822338316140471222316) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 1925315) (lf 1062940781927301158) (lf 1925315) (lf 1925315))) (node (node (lf 12013723795) (lf 3408193) (lf 1044917583901917206) (lf 12013723795)) (node (lf 131403384971431) (lf 131951865233436) (lf 131403384971431) (lf 131403384971431)) (node (lf 5302214671) (lf 9298167925027583557696) (lf 5302214671) (lf 5302214671)) (node (lf 110016824868412175078228012) (lf 1108013062084804712) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 18143619768341) (lf 3424627) (lf 8560118002699601379364) (lf 18143619768341)) (node (lf 31339772698647) (lf 112163071557696) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415315) (lf 137998104789004) (lf 135804250415315) (lf 135804250415315)) (node (lf 132507192074449) (lf 8781478916191355863048) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 86441664369572614550798358) (lf 878296495806578716) (lf 9002983986652628320312) (lf 86441664369572614550798358)) (node (lf 2056347) (lf 7379562404179991855128) (lf 2056347) (lf 2056347)) (node (lf 2056403) (lf 1071941933398343700) (lf 2056403) (lf 2056403)) (node (lf 7852597337) (lf 747674508521160716) (lf 7852597337) (lf 7852597337))))) (node (node (node (node (lf 1138823) (lf 1139548161054572732) (lf 1107962482066489356) (lf 1138823)) (node (lf 10625756967207516209176) (lf 878307491057238046) (lf 1062977062656868420) (lf 10625756967207516209176)) (node (lf 16980091037) (lf 711654511487467548) (lf 16980091037) (lf 16980091037)) (node (lf 16980353181) (lf 1130537656955863062) (lf 16980353181) (lf 16980353181))) (node (node (lf 13624254603) (lf 3440927) (lf 1107966880112705556) (lf 13624254603)) (node (lf 15772016811) (lf 138551552344142) (lf 15772016811) (lf 15772016811)) (node (lf 119311039013001) (lf 900815591442022446) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443547813) (lf 1107982275759226928) (lf 16443547813) (lf 16443547813))) (node (node (lf 117108257235077) (lf 3539279) (lf 792724797103849504) (lf 117108257235077)) (node (lf 1369155863667154990) (lf 105564659515436) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 131956429430988) (lf 1080981565829988430) (lf 131956429430988) (lf 131956429430988)) (node (lf 9298226494919463764140) (lf 6493884492663606050824) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 84628054252200188107210772) (lf 10940022812) (lf 9002803832771928522790) (lf 84628054252200188107210772)) (node (lf 9076653869361651925142) (lf 131955086458956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106505241) (lf 1130537656284774412) (lf 48934106505241) (lf 48934106505241)) (node (lf 64329148440629) (lf 8781713103371979554824) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 2483134469) (lf 8389533793) (lf 738668406630514702) (lf 2483134469)) (node (lf 12148056197) (lf 1135014320024813612) (lf 8781713147352444665944) (lf 12148056197)) (node (lf 1581121) (lf 8855301933377975222302) (lf 1581121) (lf 1581121)) (node (lf 6510288977) (lf 130852286480416) (lf 6510288977) (lf 6510288977))) (node (node (lf 918828891447050372) (lf 3326247) (lf 1062930883168206868) (lf 918828891447050372)) (node (lf 97318390243469) (lf 85772107743256) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 9298239976024551850036) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781927) (lf 138003205521476) (lf 16577781927) (lf 16577781927))) (node (node (lf 47830836371475) (lf 3391835) (lf 129749620391968) (lf 47830836371475)) (node (lf 7717969971) (lf 116559910174766) (lf 7717969971) (lf 7717969971)) (node (lf 46734814781461) (lf 1130485978969063432) (lf 46734814781461) (lf 46734814781461)) (node (lf 1080995317913796782) (lf 7969660047360073564168) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 972878684850667656) (lf 1335374) (lf 9002839867066505691184) (lf 972878684850667656)) (node (lf 12953526455) (lf 14362329174) (lf 12953526455) (lf 12953526455)) (node (lf 123709622509721) (lf 137998239301646) (lf 123709622509721) (lf 123709622509721)) (node (lf 1135041811574325428) (lf 9002677717688710758412) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 73735) (lf 3547567) (lf 7969732108252646506510) (lf 73735)) (node (lf 11879637157) (lf 1080971125033140276) (lf 11879637157) (lf 11879637157)) (node (lf 55531042086981) (lf 810742499382820908) (lf 55531042086981) (lf 55531042086981)) (node (lf 843811) (lf 1098968479434702884) (lf 843811) (lf 843811))) (node (node (lf 783713206178758790) (lf 3408183) (lf 738672806824542230) (lf 783713206178758790)) (node (lf 34637904994319) (lf 86871887822876) (lf 34637904994319) (lf 34637904994319)) (node (lf 130306960629901) (lf 900825483825446976) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040943819) (lf 1044953871208480856) (lf 16040943819) (lf 16040943819))) (node (node (lf 100615985488019) (lf 3342697) (lf 7674593222366639472676) (lf 100615985488019)) (node (lf 134702322573461) (lf 12080627764) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098999269854716114) (lf 1130531058946473992) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 62129722695729) (lf 7969732104954111623176) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 85837127663781805736280076) (lf 783709901133471768) (lf 972878680487919672) (lf 85837127663781805736280076)) (node (lf 1548459) (lf 7527046284777389129752) (lf 1548459) (lf 1548459)) (node (lf 680011) (lf 1130494775867523092) (lf 680011) (lf 680011)) (node (lf 974965) (lf 1107962482066194444) (lf 974965) (lf 974965)))) (node (node (node (lf 9740205143286557491204) (lf 3490067) (lf 9076842997451894620174) (lf 9740205143286557491204)) (node (lf 12416589961) (lf 1008913531800387648) (lf 12416589961) (lf 12416589961)) (node (lf 7047028805) (lf 954857687458938924) (lf 7047028805) (lf 7047028805)) (node (lf 8929278100447367282850) (lf 1130537658029604902) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 46731190509587) (lf 3227973) (lf 9076734915458884042774) (lf 46731190509587)) (node (lf 131403384938639) (lf 95668115193886) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449731087) (lf 7822338331533634011208) (lf 7449731087) (lf 7449731087)) (node (lf 139104127639757) (lf 1099008061853302892) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 18143619768329) (lf 3187075) (lf 1044925280483311652) (lf 18143619768329)) (node (lf 65424633258023) (lf 123158187999296) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415255) (lf 792718755963994124) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507057856689) (lf 972852292208853000) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 855771350710796430) (lf 878307490923020316) (lf 9076843020541638803512) (lf 855771350710796430)) (node (lf 4362575917) (lf 900803493592891416) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 85222217744406) (lf 6510321749) (lf 6510321749)) (node (lf 860217) (lf 6789194529629104635916) (lf 860217) (lf 860217))))) (node (node (node (node (lf 1204363) (lf 115457101795695841518534718) (lf 8707908114877520871436) (lf 1204363)) (node (lf 1368227) (lf 89620801896478) (lf 1108015258624950340) (lf 1368227)) (node (lf 4228309039) (lf 7379508363183486566428) (lf 4228309039) (lf 4228309039)) (node (lf 6510338079) (lf 90170355646496) (lf 6510338079) (lf 6510338079))) (node (node (lf 1155085) (lf 3244321) (lf 7674584206371291693076) (lf 1155085)) (node (lf 26941055131685) (lf 116559172321364) (lf 26941055131685) (lf 26941055131685)) (node (lf 127557309112456) (lf 8855401021365870575662) (lf 127557309112456) (lf 127557309112456)) (node (lf 860263) (lf 936849887965347896) (lf 860263) (lf 860263))) (node (node (lf 117110136348821) (lf 3342673) (lf 1044931877552914464) (lf 117110136348821)) (node (lf 132503030849709) (lf 116559775957036) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839167571) (lf 1080981566769725526) (lf 5839167571) (lf 5839167571)) (node (lf 69826572574767) (lf 8559919828922833928200) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 101715094462613) (lf 11544059948) (lf 1107976775717650470) (lf 101715094462613)) (node (lf 1515577) (lf 14362001486) (lf 1515577) (lf 1515577)) (node (lf 53332287332377) (lf 698140415144149006) (lf 53332287332377) (lf 53332287332377)) (node (lf 68727329169461) (lf 6051171644292049518604) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 4630814725) (lf 794689) (lf 78069889237006) (lf 4630814725)) (node (lf 10847144907794593103878) (lf 900815593925050414) (lf 9076897081329353392216) (lf 10847144907794593103878)) (node (lf 4362543137) (lf 900806795349000222) (lf 4362543137) (lf 4362543137)) (node (lf 106389051217826615441096736) (lf 138005219033120) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 1171471) (lf 3457327) (lf 9002983966861419020308) (lf 1171471)) (node (lf 130304812884133) (lf 98966247473176) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388872717) (lf 864791189248278582) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282160193960349040712) (lf 138004547862596) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 84022336846697872777953286) (lf 3539291) (lf 1062963868517138464) (lf 84022336846697872777953286)) (node (lf 16308953267) (lf 138550143057966) (lf 16308953267) (lf 16308953267)) (node (lf 64327135043605) (lf 747682759421771784) (lf 64327135043605) (lf 64327135043605)) (node (lf 1974385) (lf 6124994647185017716744) (lf 1974385) (lf 1974385))) (node (node (lf 253979) (lf 15033983072) (lf 1107982273275789360) (lf 253979)) (node (lf 106115288703129) (lf 138554572243056) (lf 106115288703129) (lf 106115288703129)) (node (lf 119311307448473) (lf 1130531059349127182) (lf 119311307448473) (lf 119311307448473)) (node (lf 8523800631) (lf 8559964867118130970636) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 2617434119) (lf 3227913) (lf 9076536752677232869390) (lf 2617434119)) (node (lf 12416589991) (lf 900827140072210486) (lf 12416589991) (lf 12416589991)) (node (lf 11953940565910847266820) (lf 864785691690139692) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1990885) (lf 1130504672680280102) (lf 1990885) (lf 1990885))) (node (node (lf 95668115988614) (lf 3309881) (lf 9002758787979561713686) (lf 95668115988614)) (node (lf 61026049777679) (lf 100066027552796) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132620) (lf 918839882334961728) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 1130537661385048152) (lf 1941613) (lf 1941613))) (node (node (lf 118209782210711) (lf 3309933) (lf 792723698934480932) (lf 118209782210711)) (node (lf 134702322458773) (lf 12214452278) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269854716052) (lf 1098963530357309448) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 7584161873) (lf 792708305771692040) (lf 7584161873) (lf 7584161873))) (node (node (lf 846763051944411276) (lf 1008913529116033048) (lf 1107986671322300472) (lf 846763051944411276)) (node (lf 1564843) (lf 783709903281045528) (lf 1564843) (lf 1564843)) (node (lf 1810635) (lf 1130504671472320532) (lf 1810635) (lf 1810635)) (node (lf 974953) (lf 738667309266403340) (lf 974953) (lf 974953)))) (node (node (node (lf 1188989885655097348) (lf 3277079) (lf 9076870019049658892302) (lf 1188989885655097348)) (node (lf 828759099600830600) (lf 918844288233209928) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5436416009) (lf 7896026214343152943150) (lf 5436416009) (lf 5436416009)) (node (lf 7047258181) (lf 96767425675312) (lf 7047258181) (lf 7047258181))) (node (node (lf 46731190509573) (lf 3211591) (lf 9076861016248450646038) (lf 46731190509573)) (node (lf 8781442908838841073806) (lf 109961766567966) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53331750412365) (lf 9298113886230101524552) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057823917) (lf 1108015258960576620) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 48929945346057) (lf 3506557) (lf 8707800041680603316260) (lf 48929945346057)) (node (lf 93696104730989123407855638) (lf 112163608428616) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108004270019068054) (lf 85221546950668) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1085498367650955440) (lf 1107960283043233800) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 18144022470681) (lf 963877533110681628) (lf 9076870042139403075640) (lf 18144022470681)) (node (lf 4094009373) (lf 9298059816646293913624) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 1130500273559961622) (lf 6241820701) (lf 6241820701)) (node (lf 1040507) (lf 8707655913298387664908) (lf 1040507) (lf 1040507)))))) (node (node (node (node (node (lf 90119) (lf 2056427) (lf 8560117989505461846028) (lf 90119)) (node (lf 53330676293663) (lf 89620667678748) (lf 1098992666072973380) (lf 53330676293663)) (node (lf 12953559197) (lf 1080947480969461784) (lf 12953559197) (lf 12953559197)) (node (lf 15101305037) (lf 972862741730230294) (lf 15101305037) (lf 15101305037))) (node (node (lf 13490135177) (lf 3391773) (lf 738671705165398036) (lf 13490135177)) (node (lf 1044936280432214152) (lf 109964250038344) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 44535120437257) (lf 7822284274044454305838) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564517) (lf 1044931880975925296) (lf 7852564517) (lf 7852564517))) (node (node (lf 99516071190675) (lf 3244363) (lf 828752495148040224) (lf 99516071190675)) (node (lf 35737416622125) (lf 123155906297886) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396716473473078771784) (lf 9298167929425630068808) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 139104127590573) (lf 1130538762775740532) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 31337759285257) (lf 3441023) (lf 8707836070477622345764) (lf 31337759285257)) (node (lf 135802102669463) (lf 131954818023496) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106603593) (lf 1044920335097200652) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443662547) (lf 8560262102494514708488) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 7158066364012550996100) (lf 1040497) (lf 6051198666989325418510) (lf 7158066364012550996100)) (node (lf 10773132750418740527108) (lf 900827139401121836) (lf 9076861048134287851600) (lf 10773132750418740527108)) (node (lf 8523341855) (lf 7527172387765978988572) (lf 8523341855) (lf 8523341855)) (node (lf 6375989279) (lf 10402431008) (lf 6375989279) (lf 6375989279))) (node (node (lf 95118293049483) (lf 3309861) (lf 828743699860488212) (lf 95118293049483)) (node (lf 59926672416781) (lf 1135030262339436640) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302214667) (lf 9298023803242437673012) (lf 5302214667) (lf 5302214667)) (node (lf 7986798631) (lf 1130533261190987832) (lf 7986798631) (lf 7986798631))) (node (node (lf 7822230218758660702340) (lf 3359063) (lf 972878680487821344) (lf 7822230218758660702340)) (node (lf 16174686381) (lf 11543756844) (lf 16174686381) (lf 16174686381)) (node (lf 14295916691) (lf 129752774959212) (lf 14295916691) (lf 14295916691)) (node (lf 69826438094895) (lf 8781289765007005958152) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 101715094446217) (lf 12215148598) (lf 9076843010646034153510) (lf 101715094446217)) (node (lf 3825655833) (lf 123159530176596) (lf 3825655833) (lf 3825655833)) (node (lf 53332287234073) (lf 747682759824424974) (lf 53332287234073) (lf 53332287234073)) (node (lf 139104664461493) (lf 8781289767206029213708) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 11074117765) (lf 3219847) (lf 1098956382188863502) (lf 11074117765)) (node (lf 15503581351) (lf 1080971124630487086) (lf 9076897092324469669996) (lf 15503581351)) (node (lf 106115624304824) (lf 7527055302971760164908) (lf 106115624304824) (lf 106115624304824)) (node (lf 123709958095064) (lf 936838887815544859) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 43433863667727) (lf 3309873) (lf 828744798566613014) (lf 43433863667727)) (node (lf 8707709976289488486540) (lf 10201186328) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344237589254090412032012) (lf 8855337975369133785142) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175145161) (lf 135250333057092) (lf 16175145161) (lf 16175145161))) (node (node (lf 118207768879251) (lf 3162467) (lf 1108013059601661984) (lf 118207768879251)) (node (lf 29140480991253) (lf 112162266251316) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400518164) (lf 1130504670667014152) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129856913489) (lf 74771354353672) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1269899) (lf 16913031292) (lf 9002983982254581809200) (lf 1269899)) (node (lf 499763) (lf 7379400274593406222360) (lf 499763) (lf 499763)) (node (lf 1008925627771322520) (lf 1107970730014720014) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 135805189939383) (lf 76970377609228) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 11208302727) (lf 3457291) (lf 972855590743736334) (lf 11208302727)) (node (lf 15637733513) (lf 100066497904694) (lf 15637733513) (lf 15637733513)) (node (lf 1468220762757857286) (lf 7896107278036934131756) (lf 1468220762757857286) (lf 1468220762757857286)) (node (lf 1892547) (lf 1130522264866586662) (lf 1892547) (lf 1892547))) (node (node (lf 10134659219) (lf 3522875) (lf 9076626829067826954262) (lf 10134659219)) (node (lf 97318524477583) (lf 116558702215196) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436465167) (lf 9298113881832055013440) (lf 5436465167) (lf 5436465167)) (node (lf 110016824881924623630630988) (lf 1130534363923857512) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 7896026205551489900678) (lf 3342703) (lf 828752495953510436) (lf 7896026205551489900678)) (node (lf 1499191) (lf 138550679928886) (lf 1499191) (lf 1499191)) (node (lf 5839151127) (lf 698139315498287116) (lf 5839151127) (lf 5839151127)) (node (lf 132507192107241) (lf 7969822176946659196936) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1302559) (lf 107212585287704) (lf 8560262128882793775160) (lf 1302559)) (node (lf 2056371) (lf 7084369463003828371480) (lf 2056371) (lf 2056371)) (node (lf 2056415) (lf 1044920335634071572) (lf 2056415) (lf 2056415)) (node (lf 958569) (lf 9002749775282748817420) (lf 958569) (lf 958569))))) (node (node (node (node (lf 1204357) (lf 139104664527037) (lf 1044912086343778316) (lf 1204357)) (node (lf 53330676293657) (lf 783715955963707422) (lf 1071975465952673860) (lf 53330676293657)) (node (lf 16980091061) (lf 954846692342661144) (lf 16980091061) (lf 16980091061)) (node (lf 14832803997) (lf 1062934734277804054) (lf 14832803997) (lf 14832803997))) (node (node (lf 80396297311661228071944203) (lf 3522845) (lf 1044916484389994516) (lf 80396297311661228071944203)) (node (lf 11611234443) (lf 112161125810252) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874249) (lf 900815588220796974) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241445) (lf 1098975076504469552) (lf 15638241445) (lf 15638241445))) (node (node (lf 86321931657349) (lf 3539277) (lf 1044925280483049504) (lf 86321931657349)) (node (lf 1369129474381430828) (lf 95669054717996) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 132506252353737) (lf 1008918475173527628) (lf 132506252353737) (lf 132506252353737)) (node (lf 9298240007368016167084) (lf 630578716770140168) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 48930482233353) (lf 3342721) (lf 8781713118765142343716) (lf 48930482233353)) (node (lf 135801968320663) (lf 116561923440716) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288983) (lf 1071941932861472780) (lf 6510288983) (lf 6510288983)) (node (lf 9224480056519836713138) (lf 9076770936559321677832) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 2483101701) (lf 1024113) (lf 8781325797102559870990) (lf 2483101701)) (node (lf 12148121765) (lf 107213927071788) (lf 8781695132953935151192) (lf 12148121765)) (node (lf 12819292335) (lf 7527046288075924013086) (lf 12819292335) (lf 12819292335)) (node (lf 14967038111) (lf 127553751547936) (lf 14967038111) (lf 14967038111))) (node (node (lf 112711552966797) (lf 3227943) (lf 936830091722784788) (lf 112711552966797)) (node (lf 97318390292645) (lf 131954482593904) (lf 97318390292645) (lf 97318390292645)) (node (lf 1053954476615417994) (lf 9298059832039456702516) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638257831) (lf 1130538758749208632) (lf 15638257831) (lf 15638257831))) (node (node (lf 30238650343447) (lf 3539287) (lf 114354578554912) (lf 30238650343447)) (node (lf 1466419) (lf 109962840309806) (lf 1466419) (lf 1466419)) (node (lf 8929188018558074372242) (lf 698136016694919176) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192058031) (lf 6789068426640514777096) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 828746454143238280) (lf 13423108168) (lf 828759093023277104) (lf 828746454143238280)) (node (lf 11511056563710617616408) (lf 123159664394326) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 123709622509781) (lf 1130504671069667342) (lf 123709622509781) (lf 123709622509781)) (node (lf 1135041812513849524) (lf 6493920523659648335884) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 1006706695) (lf 3449251) (lf 6789140487533087719438) (lf 1006706695)) (node (lf 100617059360903) (lf 918841538447507508) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663171) (lf 7822230229749414133804) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 1044925283906158628) (lf 843877) (lf 843877))) (node (node (lf 9961593105864873598982) (lf 3424565) (lf 1107967979624333334) (lf 9961593105864873598982)) (node (lf 34637904994343) (lf 131951596797976) (lf 34637904994343) (lf 34637904994343)) (node (lf 130305886871693) (lf 963870384271835190) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040960235) (lf 1071971070926241872) (lf 16040960235) (lf 16040960235))) (node (node (lf 100615582834823) (lf 3211625) (lf 6494001601647080685604) (lf 100615582834823)) (node (lf 64325255864341) (lf 123157382692916) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510599237781) (lf 972862740790706184) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129856716849) (lf 1062924286098145288) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 51129505521677) (lf 878287699444989976) (lf 9076870037741356564528) (lf 51129505521677)) (node (lf 94905178124558540946620442) (lf 7379409281792660979736) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778323) (lf 85222083526676) (lf 778323) (lf 778323)) (node (lf 1112522164304265398) (lf 1062926485121400844) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 747680011046158471) (lf 3244301) (lf 8560262105793049591822) (lf 747680011046158471)) (node (lf 12416491657) (lf 107215269249088) (lf 12416491657) (lf 12416491657)) (node (lf 1646665) (lf 8265060173910305767468) (lf 1646665) (lf 1646665)) (node (lf 1925283) (lf 1071947981182058534) (lf 1925283) (lf 1925283))) (node (node (lf 14161207443) (lf 3547567) (lf 1107967979624628246) (lf 14161207443)) (node (lf 131403384971407) (lf 138548935098396) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028197556239) (lf 1008911878103760960) (lf 61028197556239) (lf 61028197556239)) (node (lf 110016824881924623227781164) (lf 1130538761970434152) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 13745439023113) (lf 3506547) (lf 8707691955289546227748) (lf 13745439023113)) (node (lf 65424767508519) (lf 12885540928) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441748119) (lf 738675560435449868) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507192074417) (lf 9002839845076273135624) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 86441664369572614550798350) (lf 783715955829489692) (lf 9076770962947600744504) (lf 86441664369572614550798350)) (node (lf 9224227824150015983770) (lf 9298023787849274884120) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728667) (lf 1098963531162615828) (lf 1728667) (lf 1728667)) (node (lf 7852597305) (lf 7969741114352389636108) (lf 7852597305) (lf 7852597305))))) (node (node (node (node (lf 1204359) (lf 1139548160517701820) (lf 8560262104693537964044) (lf 1204359)) (node (lf 303139) (lf 918841536971112478) (lf 1099005860212703300) (lf 303139)) (node (lf 1564735) (lf 7379472334386467536924) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 1107970730551590934) (lf 1826911) (lf 1826911))) (node (node (lf 11476787339) (lf 3473695) (lf 6125057704176870785044) (lf 11476787339)) (node (lf 15771984011) (lf 13087260750) (lf 15771984011) (lf 15771984011)) (node (lf 128107132035209) (lf 963865983540903982) (lf 128107132035209) (lf 128107132035209)) (node (lf 1099008067021611172) (lf 1130538758212337712) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 117110136316053) (lf 3178833) (lf 1071947978161569824) (lf 117110136316053)) (node (lf 1369155863667154988) (lf 109962706092076) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 131956429430984) (lf 117656200593486) (lf 131956429430984) (lf 131956429430984)) (node (lf 9298240007367613317292) (lf 6789032397843495747592) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 84628054252200188107210760) (lf 13087506460) (lf 9076590809066900946982) (lf 84628054252200188107210760)) (node (lf 9076626847213796245654) (lf 138552156323916) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401625) (lf 1107970729880502284) (lf 5973401625) (lf 5973401625)) (node (lf 8389566549) (lf 9076861008551869251592) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 4630618117) (lf 8389533761) (lf 747675606019473422) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 107213927465004) (lf 9003074076237361938520) (lf 8412526040113556504708)) (node (lf 35738221944865) (lf 9298023791147809767454) (lf 35738221944865) (lf 35738221944865)) (node (lf 53332287299617) (lf 138005084799008) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 918828892453707914) (lf 3375405) (lf 1098959680724041748) (lf 918828892453707914)) (node (lf 130304007577765) (lf 86871619387416) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551710733) (lf 1080962875072053300) (lf 59928551710733) (lf 59928551710733)) (node (lf 1108016365787996326) (lf 127553751547972) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 47832446984211) (lf 3440987) (lf 130849266237472) (lf 47832446984211)) (node (lf 12282405043) (lf 117659421818926) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610181) (lf 85221278220296) (lf 64327403610181) (lf 64327403610181)) (node (lf 131957436268718) (lf 8559955857719852957704) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 972878684850651272) (lf 1597518) (lf 972874282441408560) (lf 972878684850651272)) (node (lf 106115288719513) (lf 131956428636256) (lf 106115288719513) (lf 106115288719513)) (node (lf 119311441666201) (lf 936833944174329870) (lf 119311441666201) (lf 119311441666201)) (node (lf 2023543) (lf 9076464693983683182604) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1543626759) (lf 3383707) (lf 8560027918612425900046) (lf 1543626759)) (node (lf 12416508069) (lf 1135006073083625524) (lf 12416508069) (lf 12416508069)) (node (lf 46734412128261) (lf 7527091331768779194412) (lf 46734412128261) (lf 46734412128261)) (node (lf 13060808272824844976162) (lf 792724804284579878) (lf 13060808272824844976162) (lf 13060808272824844976162))) (node (node (lf 86871016292486) (lf 3424567) (lf 7674584207470803320854) (lf 86871016292486)) (node (lf 61026184060943) (lf 94568469331996) (lf 61026184060943) (lf 61026184060943)) (node (lf 1062970472298815690) (lf 8855337980866691924032) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16040943787) (lf 1130531064315183192) (lf 16040943787) (lf 16040943787))) (node (node (lf 118208171532435) (lf 3178861) (lf 7969741127546529169444) (lf 118208171532435)) (node (lf 101716973625493) (lf 105565330604086) (lf 101716973625493) (lf 101716973625493)) (node (lf 990910679573217428) (lf 1062934733338279944) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 7584194641) (lf 7969741112153366380552) (lf 7584194641) (lf 7584194641))) (node (node (lf 85837127663780156267462668) (lf 810737553325326360) (lf 1044936275599589432) (lf 85837127663780156267462668)) (node (lf 1548443) (lf 774702707247513624) (lf 1548443) (lf 1548443)) (node (lf 104576584825608356753915930) (lf 792718756500865044) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 7986913385) (lf 6125057699778824273932) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 1188989884648439812) (lf 3522835) (lf 8781713106670514438158) (lf 1188989884648439812)) (node (lf 15637881009) (lf 1080971125838446656) (lf 15637881009) (lf 15637881009)) (node (lf 4899512329) (lf 9298239971626505338924) (lf 4899512329) (lf 4899512329)) (node (lf 1876069) (lf 1130538757541249062) (lf 1876069) (lf 1876069))) (node (node (lf 29139004497941) (lf 3293509) (lf 8560262110191096102934) (lf 29139004497941)) (node (lf 131404458745999) (lf 98966650126366) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364644900102929465358) (lf 9298077857433082495048) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127639725) (lf 1130537662727225452) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 31338296188951) (lf 3219847) (lf 1107975676206022692) (lf 31338296188951)) (node (lf 34638307581975) (lf 131954281152576) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108007568621101266) (lf 792710508485935116) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 132507057660081) (lf 1044909887320522760) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 999886538786652302) (lf 900827138327379996) (lf 8781713129760258621496) (lf 999886538786652302)) (node (lf 4362575901) (lf 7822320290746845429784) (lf 4362575901) (lf 4362575901)) (node (lf 6510321741) (lf 747682760361295894) (lf 6510321741) (lf 6510321741)) (node (lf 729145) (lf 792710504794947596) (lf 729145) (lf 729145))))) (node (node (node (node (lf 1335435) (lf 1040509) (lf 8781695091172493295628) (lf 1335435)) (node (lf 1400995) (lf 107212987940894) (lf 8560262142076933308496) (lf 1400995)) (node (lf 4228309023) (lf 7527082315773431414812) (lf 4228309023) (lf 4228309023)) (node (lf 6376054863) (lf 91269867290656) (lf 6376054863) (lf 6376054863))) (node (node (lf 24740957888523) (lf 3326241) (lf 8560027921910960783380) (lf 24740957888523)) (node (lf 24741897609229) (lf 116561319805012) (lf 24741897609229) (lf 24741897609229)) (node (lf 127557845983368) (lf 963865986225324078) (lf 127557845983368) (lf 127557845983368)) (node (lf 7047274535) (lf 1130522266074546232) (lf 7047274535) (lf 7047274535))) (node (node (lf 117110136283269) (lf 3375445) (lf 1062946276330831904) (lf 117110136283269)) (node (lf 12953460911) (lf 117659287601196) (lf 12953460911) (lf 12953460911)) (node (lf 7718215763) (lf 1135030259856408672) (lf 7718215763) (lf 7718215763)) (node (lf 62129856700463) (lf 8707493781512778776584) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 119307280507029) (lf 13087637548) (lf 8560262118987189125158) (lf 119307280507029)) (node (lf 35737953558581) (lf 15033172046) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973385289) (lf 85221680873486) (lf 5973385289) (lf 5973385289)) (node (lf 139104664576213) (lf 6493893502061884063756) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 9463472261) (lf 14167666970339222224960) (lf 936826793187606542) (lf 9463472261)) (node (lf 10847144912192639614982) (lf 900827139535339566) (lf 9076861061328427384936) (lf 10847144912192639614982)) (node (lf 4362477601) (lf 963857190132301854) (lf 4362477601) (lf 4362477601)) (node (lf 123710025179345) (lf 747687708499165220) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 25840603750411) (lf 3506479) (lf 8707908119275567382548) (lf 25840603750411)) (node (lf 130303739076749) (lf 100065759117336) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 7822284278442500816950) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175145191) (lf 130852286480452) (lf 16175145191) (lf 16175145191))) (node (node (lf 84023517438318590189256710) (lf 3318163) (lf 1071971067906097184) (lf 84023517438318590189256710)) (node (lf 16308920467) (lf 11677974574) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726248130400632900) (lf 1130494775062216712) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946281) (lf 6789077433839769534472) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 221203) (lf 16107044899) (lf 7969930285327948841008) (lf 221203)) (node (lf 12416622745) (lf 16107159664) (lf 12416622745) (lf 12416622745)) (node (lf 123709622395033) (lf 1062934733740933134) (lf 123709622395033) (lf 123709622395033)) (node (lf 7986667575) (lf 9076473701182937939980) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 188423) (lf 3260681) (lf 7969741115451901263886) (lf 188423)) (node (lf 11879637129) (lf 963877534855512118) (lf 11879637129) (lf 11879637129)) (node (lf 11953940565911115702276) (lf 7822284272944942678060) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1876163) (lf 91269867536422) (lf 1876163) (lf 1876163))) (node (node (lf 783713206178758790) (lf 3359035) (lf 9076545764274534137878) (lf 783713206178758790)) (node (lf 91277957943850287122169894) (lf 105563585773596) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062970472097464460) (lf 8265060184905422045248) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68727060930637) (lf 1130538760896692312) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 6715326495144419672198) (lf 3162479) (lf 7674638258362913259556) (lf 6715326495144419672198)) (node (lf 6936804533563976614036) (lf 116560447045686) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 1130537656016338952) (lf 1761367) (lf 1761367)) (node (lf 7584161841) (lf 7969786148149640167432) (lf 7584161841) (lf 7584161841))) (node (node (lf 990878240020267148) (lf 1080971123154092056) (lf 7969930289725995352120) (lf 990878240020267148)) (node (lf 1564827) (lf 783709906502271000) (lf 1564827) (lf 1564827)) (node (lf 2056413) (lf 85222083821588) (lf 2056413) (lf 2056413)) (node (lf 974937) (lf 7674584201973245181964) (lf 974937) (lf 974937)))) (node (node (node (lf 10268778631) (lf 3375385) (lf 9076897040647423164430) (lf 10268778631)) (node (lf 1044936280432230564) (lf 109962102161480) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 7047159881) (lf 8855256906177794457646) (lf 7047159881) (lf 7047159881)) (node (lf 7047258149) (lf 138000521003056) (lf 7047258149) (lf 7047258149))) (node (node (lf 46732801187861) (lf 3227975) (lf 9076870023447705403414) (lf 46732801187861)) (node (lf 8781505959783715651726) (lf 112160789856286) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843434573) (lf 954873080621727816) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091597) (lf 1130538762238869612) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 48932092846103) (lf 3539325) (lf 8781587017975575740452) (lf 48932092846103)) (node (lf 93696104730988573316399126) (lf 13422411848) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108007568621101206) (lf 137998105083916) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 1085497268139327664) (lf 7969930263337716285448) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 35736342749213) (lf 1008895937198424092) (lf 9076897063737167347768) (lf 35736342749213)) (node (lf 8389107757) (lf 900803496814116888) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 1130504671606538262) (lf 8389369933) (lf 8389369933)) (node (lf 1007731) (lf 9002803818478277361676) (lf 1007731) (lf 1007731)))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 2072701) (lf 8707691942095406694412) (lf 9518673074317735018500)) (node (lf 35736342732825) (lf 107212853723164) (lf 1107999865461932100) (lf 35736342732825)) (node (lf 16980123837) (lf 1134990677303214104) (lf 16980123837) (lf 16980123837)) (node (lf 16980386013) (lf 1130522263792844822) (lf 16980386013) (lf 16980386013))) (node (node (lf 900803497552822404) (lf 3440925) (lf 792714901499150356) (lf 900803497552822404)) (node (lf 3154485291) (lf 112161125417036) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745221) (lf 7896071250339426730030) (lf 57730333745221) (lf 57730333745221)) (node (lf 6778560549) (lf 1130531061630828592) (lf 6778560549) (lf 6778560549))) (node (node (lf 117108257235091) (lf 3391821) (lf 90164517175328) (lf 117108257235091)) (node (lf 62125695688749) (lf 131951999451166) (lf 62125695688749) (lf 62125695688749)) (node (lf 12396716473473078755400) (lf 9298239987019668127816) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 130307497500845) (lf 5239505895649074839560) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 48929945329673) (lf 3473791) (lf 8781623046772594769956) (lf 48929945329673)) (node (lf 100617327796375) (lf 138551887888456) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973401685) (lf 1130531059214909452) (lf 5973401685) (lf 5973401685)) (node (lf 16443662515) (lf 8707836055084459556872) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1089541) (lf 1040481) (lf 6051207674188580175886) (lf 1089541)) (node (lf 10773348927599370608674) (lf 918828892922937388) (lf 9076870055333542608976) (lf 10773348927599370608674)) (node (lf 12953575607) (lf 7822320292945868685340) (lf 12953575607) (lf 12953575607)) (node (lf 8523603999) (lf 16844881952) (lf 8523603999) (lf 8523603999))) (node (node (lf 112710479093899) (lf 3326245) (lf 7969822183543728963604) (lf 112710479093899)) (node (lf 33538124849165) (lf 1135030264486920288) (lf 33538124849165) (lf 33538124849165)) (node (lf 12175328513094859710474) (lf 864790092957876276) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 843815) (lf 1071957876786708536) (lf 843815) (lf 843815))) (node (node (lf 7822230220957683957892) (lf 3408215) (lf 1044936275599491104) (lf 7822230220957683957892)) (node (lf 132504104607917) (lf 98967723868206) (lf 132504104607917) (lf 132504104607917)) (node (lf 16309215443) (lf 130852286586990) (lf 16309215443) (lf 16309215443)) (node (lf 110621361578709332567834670) (lf 9002650693891923230728) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 119307280490633) (lf 13087719478) (lf 9076861025044543668262) (lf 119307280490633)) (node (lf 4362543157) (lf 131955623329876) (lf 4362543157) (lf 4362543157)) (node (lf 6510288921) (lf 1130494775464869902) (lf 6510288921) (lf 6510288921)) (node (lf 139104664330421) (lf 9076437672385918910476) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 11074183301) (lf 3227907) (lf 1107963581577822222) (lf 11074183301)) (node (lf 12282290311) (lf 1135014320159031342) (lf 12282290311) (lf 12282290311)) (node (lf 106115624304816) (lf 783720898397323308) (lf 106115624304816) (lf 106115624304816)) (node (lf 123709958095056) (lf 936838892849070116) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 9961448981879698046982) (lf 3326257) (lf 82467935748118) (lf 9961448981879698046982)) (node (lf 8707709976289488437388) (lf 116558433779736) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114947084) (lf 900819989488533558) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080992019110461640) (lf 138005219033156) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 87421443301511) (lf 3195235) (lf 1108015258624950304) (lf 87421443301511)) (node (lf 33538930286629) (lf 12080234548) (lf 33538930286629) (lf 33538930286629)) (node (lf 134704738771155) (lf 85221278515208) (lf 134704738771155) (lf 134704738771155)) (node (lf 62129856913457) (lf 936823494652723208) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1286173) (lf 1335422) (lf 9076770958549554233392) (lf 1286173)) (node (lf 499755) (lf 702645113209454616) (lf 499755) (lf 499755)) (node (lf 778333) (lf 1130538755930636302) (lf 778333) (lf 778333)) (node (lf 135805928259798) (lf 936825693675978764) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 10134610055) (lf 3490059) (lf 1071934784022282254) (lf 10134610055)) (node (lf 12416589989) (lf 107214598553654) (lf 12416589989) (lf 12416589989)) (node (lf 1468229558850879494) (lf 9298059827641410191404) (lf 1468229558850879494) (lf 1468229558850879494)) (node (lf 1892515) (lf 1044926383417786406) (lf 1892515) (lf 1892515))) (node (node (lf 12013707411) (lf 3350935) (lf 936831191234412566) (lf 12013707411)) (node (lf 131403519221903) (lf 117658213859356) (lf 131403519221903) (lf 131403519221903)) (node (lf 61028331806735) (lf 954868682575216704) (lf 61028331806735) (lf 61028331806735)) (node (lf 110016824881924623630630956) (lf 1099005862830047336) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 7896026205551422750854) (lf 3375473) (lf 7674674287159932289060) (lf 7896026205551422750854)) (node (lf 31339772796967) (lf 12214845494) (lf 31339772796967) (lf 31339772796967)) (node (lf 7986667543) (lf 698140415009931276) (lf 7986667543) (lf 7986667543)) (node (lf 132507192107217) (lf 8560117987306438590472) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 18144022421519) (lf 734173611149213724) (lf 8707836081472738623544) (lf 18144022421519)) (node (lf 1400987) (lf 7379517368183718068248) (lf 1400987) (lf 1400987)) (node (lf 1826971) (lf 1130531059751780372) (lf 1826971) (lf 1826971)) (node (lf 958553) (lf 6494001588452941152268) (lf 958553) (lf 958553))))) (node (node (node (node (lf 1335429) (lf 1139548161054703836) (lf 1062926485121695756) (lf 1335429)) (node (lf 10625612834976808796184) (lf 810737553727979550) (lf 1098997064119550020) (lf 10625612834976808796184)) (node (lf 12684992669) (lf 1134990677437808664) (lf 12684992669) (lf 12684992669)) (node (lf 16980353229) (lf 1071941933532561430) (lf 16980353229) (lf 16980353229))) (node (node (lf 9597722763) (lf 3359007) (lf 1062930883167911956) (lf 9597722763)) (node (lf 15772000427) (lf 112163273293900) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745161) (lf 8855337970971087274030) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443613413) (lf 1130537658700693552) (lf 16443613413) (lf 16443613413))) (node (node (lf 99516339658901) (lf 3408207) (lf 1062939679260966944) (lf 99516339658901)) (node (lf 11216124835161333678124) (lf 98967589650476) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 123159329734856) (lf 1135019264740130892) (lf 123159329734856) (lf 123159329734856)) (node (lf 8855504637150434525356) (lf 6051162634893771505672) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 48932092911641) (lf 10939990040) (lf 9076861023945032040484) (lf 48932092911641)) (node (lf 7010591510958326464662) (lf 117661435084876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348761) (lf 1130534357749841932) (lf 53332287348761) (lf 53332287348761)) (node (lf 2007157) (lf 8707908112678497615880) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630585349) (lf 1024097) (lf 9002686725987477143566) (lf 4630585349)) (node (lf 11611185285) (lf 1008900885470511148) (lf 9003056061838852423768) (lf 11611185285)) (node (lf 12819292319) (lf 783713201815928862) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 138004279394336) (lf 1843297) (lf 1843297))) (node (node (lf 774704907278172292) (lf 3260711) (lf 972858889278619668) (lf 774704907278172292)) (node (lf 130304007577771) (lf 138549404876924) (lf 130304007577771) (lf 130304007577771)) (node (lf 1679437) (lf 900818889976905780) (lf 1679437) (lf 1679437)) (node (lf 16577847527) (lf 114359611818052) (lf 16577847527) (lf 16577847527))) (node (node (lf 47830836387863) (lf 3211609) (lf 118753161936928) (lf 47830836387863)) (node (lf 3691421747) (lf 112161863598126) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 698139315229851656) (lf 1744981) (lf 1744981)) (node (lf 131957436268774) (lf 666607516205088776) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 972861642219094152) (lf 13423370312) (lf 7674674293757002055728) (lf 972861642219094152)) (node (lf 106115288719541) (lf 131955757547606) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441764553) (lf 85221681168398) (lf 119311441764553) (lf 119311441764553)) (node (lf 1103514964915290292) (lf 7969660049559096819724) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1543577607) (lf 3482023) (lf 738668408778031118) (lf 1543577607)) (node (lf 127005875364007) (lf 954862087988478004) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728707) (lf 8855247897879028072492) (lf 1728707) (lf 1728707)) (node (lf 876645) (lf 1062939682415673380) (lf 876645) (lf 876645))) (node (node (lf 96217938911371) (lf 3522869) (lf 6125057705276382412822) (lf 96217938911371)) (node (lf 26941189316623) (lf 138548666662936) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306960662733) (lf 1080963974583681078) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906726091) (lf 1107999867945271376) (lf 15906726091) (lf 15906726091))) (node (node (lf 118207768879239) (lf 3228009) (lf 6789149506826970382372) (lf 118207768879239)) (node (lf 64324987297813) (lf 131953475846196) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771093) (lf 1130522262853320712) (lf 134704738771093) (lf 134704738771093)) (node (lf 7584194665) (lf 1107960283042938888) (lf 7584194665) (lf 7584194665))) (node (node (lf 85837127537679366701088780) (lf 734173610880778264) (lf 9076897059339120836656) (lf 85837127537679366701088780)) (node (lf 1564861) (lf 7526983234382605828120) (lf 1564861) (lf 1564861)) (node (lf 778315) (lf 738675560972320788) (lf 778315) (lf 778315)) (node (lf 135805122822326) (lf 1071933684510359564) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 1122313) (lf 3293453) (lf 8781623034677966864398) (lf 1122313)) (node (lf 15637880997) (lf 954870336271843392) (lf 15637880997) (lf 15637880997)) (node (lf 5436416069) (lf 8855355984270085161004) (lf 5436416069) (lf 5436416069)) (node (lf 1990851) (lf 1130534359494672422) (lf 1990851) (lf 1990851))) (node (node (lf 7748434236364146507923) (lf 3178821) (lf 8560226081394077073430) (lf 7748434236364146507923)) (node (lf 105015105872015) (lf 10470015004) (lf 105015105872015) (lf 105015105872015)) (node (lf 7449862223) (lf 9298239982621621616704) (lf 7449862223) (lf 7449862223)) (node (lf 139104396091627) (lf 1071986464089030764) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 31337759301653) (lf 3252619) (lf 936838887815807012) (lf 31337759301653)) (node (lf 65424767508503) (lf 116561118134336) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804653084887) (lf 747682759690207244) (lf 135804653084887) (lf 135804653084887)) (node (lf 132507191877809) (lf 9076626821371245559816) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 86441664369572064459407374) (lf 878297595318222876) (lf 8781695115361749106744) (lf 86441664369572064459407374)) (node (lf 1548349) (lf 864774699795087384) (lf 1548349) (lf 1548349)) (node (lf 1663131) (lf 1130537656821645332) (lf 1663131) (lf 1663131)) (node (lf 7852466233) (lf 8560036924712169029644) (lf 7852466233) (lf 7852466233))))) (node (node (node (node (lf 1335431) (lf 9335178535360133824700) (lf 8707836057283482812428) (lf 1335431)) (node (lf 319523) (lf 1080971123556745246) (lf 1108013059601662020) (lf 319523)) (node (lf 4362592303) (lf 7527046286976412385308) (lf 4362592303) (lf 4362592303)) (node (lf 6510338135) (lf 1107967979960582166) (lf 6510338135) (lf 6510338135))) (node (node (lf 13624270987) (lf 3490079) (lf 6493992585651732906004) (lf 13624270987)) (node (lf 8633859947400709554314) (lf 1008922875703066708) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668906121) (lf 95665967972398) (lf 128107668906121) (lf 128107668906121)) (node (lf 1892455) (lf 101165472186424) (lf 1892455) (lf 1892455))) (node (node (lf 99516339626117) (lf 3211601) (lf 1107976775717404704) (lf 99516339626117)) (node (lf 11879702701) (lf 112161729380396) (lf 11879702701) (lf 11879702701)) (node (lf 1080987069898653896) (lf 1135039055815114830) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1957999) (lf 630578719186059272) (lf 1957999) (lf 1957999))) (node (node (lf 84628054252200188107194376) (lf 10940039198) (lf 7969822193439333613606) (lf 84628054252200188107194376)) (node (lf 9076653869361651826838) (lf 13691240524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332425) (lf 1130538755796418572) (lf 53332287332425) (lf 53332287332425)) (node (lf 8389566517) (lf 9076870015751124008968) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 2483200005) (lf 925793) (lf 792711602964267022) (lf 2483200005)) (node (lf 1368103) (lf 864786796906020910) (lf 9076861052532334362712) (lf 1368103)) (node (lf 35737953509409) (lf 864777998329970718) (lf 35737953509409) (lf 35737953509409)) (node (lf 6510288929) (lf 135247849324571) (lf 6510288929) (lf 6510288929))) (node (node (lf 7527046286980775231620) (lf 3440941) (lf 1107966880113000468) (lf 7527046286980775231620)) (node (lf 130304007577741) (lf 94568200896536) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132727140421) (lf 1135006070600597556) (lf 51132727140421) (lf 51132727140421)) (node (lf 1908841) (lf 138004279394372) (lf 1908841) (lf 1908841))) (node (node (lf 30238650327047) (lf 3473755) (lf 135247849619488) (lf 30238650327047)) (node (lf 16308936883) (lf 123156980039726) (lf 16308936883) (lf 16308936883)) (node (lf 48933972254741) (lf 137997836353544) (lf 48933972254741) (lf 48933972254741)) (node (lf 131957436235950) (lf 8707529810309797806088) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1269787) (lf 14228676692) (lf 1044931877553078320) (lf 1269787)) (node (lf 12416639129) (lf 138553498501216) (lf 12416639129) (lf 12416639129)) (node (lf 123709622493385) (lf 972862741193359374) (lf 123709622493385) (lf 123709622493385)) (node (lf 7986896951) (lf 6493929530858903093260) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 2617368583) (lf 3178761) (lf 8781388847497343172622) (lf 2617368583)) (node (lf 11208532105) (lf 98966986276916) (lf 11208532105) (lf 11208532105)) (node (lf 11953868503918762827780) (lf 7379562415175108132908) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1892581) (lf 1130500274633703462) (lf 1892581) (lf 1892581))) (node (node (lf 95667109314694) (lf 3506487) (lf 7969732112650693017622) (lf 95667109314694)) (node (lf 25841409253391) (lf 95667980976156) (lf 25841409253391) (lf 25841409253391)) (node (lf 990906280989769868) (lf 9298059838636526469184) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 15772246187) (lf 1062968269717995608) (lf 15772246187) (lf 15772246187))) (node (node (lf 100615985488007) (lf 3195245) (lf 8560036937906308562980) (lf 100615985488007)) (node (lf 134702591025317) (lf 109963377180726) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098997070630109332) (lf 1071941932593037320) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 7584194609) (lf 8707610875103090622472) (lf 7584194609) (lf 7584194609))) (node (node (lf 103914386137229) (lf 878307490654584856) (lf 1062950674377506872) (lf 103914386137229)) (node (lf 2056381) (lf 7379481339386699038744) (lf 2056381) (lf 2056381)) (node (lf 1827037) (lf 1130500273425743892) (lf 1827037) (lf 1827037)) (node (lf 7986913369) (lf 6493992581253686394892) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 9740205143286557491204) (lf 3195157) (lf 9076861011850404134926) (lf 9740205143286557491204)) (node (lf 15637815433) (lf 107215269642304) (lf 15637815433) (lf 15637815433)) (node (lf 5973352521) (lf 1135001672554086444) (lf 5973352521) (lf 5973352521)) (node (lf 7315726437) (lf 828759098861748272) (lf 7315726437) (lf 7315726437))) (node (node (lf 46731190542357) (lf 3342661) (lf 9076770944255903072278) (lf 46731190542357)) (node (lf 7010555477762724118670) (lf 100066161770526) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1712209) (lf 1135017065582280776) (lf 1712209) (lf 1712209)) (node (lf 130307900154029) (lf 1108015258624950299) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 48930482233367) (lf 3416479) (lf 7969930278730879074340) (lf 48930482233367)) (node (lf 65424633159703) (lf 138551351017536) (lf 65424633159703) (lf 65424633159703)) (node (lf 999917878962176150) (lf 828747552983023628) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 132506789224625) (lf 1062924286098440200) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 999903581552459926) (lf 918841536836894748) (lf 9076861034940148318264) (lf 999903581552459926)) (node (lf 4094074925) (lf 7896107267041817853976) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 1130494776001740822) (lf 6241820749) (lf 6241820749)) (node (lf 7047159865) (lf 7969786150348663422988) (lf 7047159865) (lf 7047159865))))) (node (node (node (node (lf 1597579) (lf 8523849841) (lf 9076842996352382992396) (lf 1597579)) (node (lf 1466531) (lf 783720904101576748) (lf 9003056057440805912656) (lf 1466531)) (node (lf 8523341879) (lf 7379562406379015110684) (lf 8523341879) (lf 8523341879)) (node (lf 8523604055) (lf 137999849668640) (lf 8523604055) (lf 8523604055))) (node (node (lf 42334217805837) (lf 3178789) (lf 9002749779680795328532) (lf 42334217805837)) (node (lf 33538393350181) (lf 1080981571400237142) (lf 33538393350181) (lf 33538393350181)) (node (lf 1044953874766045320) (lf 7084369478396991160372) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 909415) (lf 1044936279022436408) (lf 909415) (lf 909415))) (node (node (lf 6641530511650192507012) (lf 3391829) (lf 1071953475719790624) (lf 6641530511650192507012)) (node (lf 16174686383) (lf 123156845821996) (lf 16174686383) (lf 16174686383)) (node (lf 5704933395) (lf 1135039055949430896) (lf 5704933395) (lf 5704933395)) (node (lf 69826438324271) (lf 639585916024897544) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 101715094462601) (lf 11678277678) (lf 8707836071577133973542) (lf 101715094462601)) (node (lf 31339772813337) (lf 16107044942) (lf 31339772813337) (lf 31339772813337)) (node (lf 48933972287513) (lf 738668406630473742) (lf 48933972287513) (lf 48933972287513)) (node (lf 139104664576181) (lf 639588117464072204) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 10000343173) (lf 3162371) (lf 1044913185855111182) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 918829992434565166) (lf 9076870068527682142312) (lf 88859811120685952352403462)) (node (lf 96716463925156082222497824) (lf 9298239963929923944478) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 123709890961617) (lf 792723704772952100) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 43432789794827) (lf 3178801) (lf 9076843000750429503508) (lf 43432789794827)) (node (lf 6936768500368374268044) (lf 105563317338136) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51132458639373) (lf 9298023804341949300790) (lf 51132458639373) (lf 51132458639373)) (node (lf 15638257865) (lf 138004682096708) (lf 15638257865) (lf 15638257865))) (node (node (lf 84023517546404981246148614) (lf 3375457) (lf 1107999865461932064) (lf 84023517546404981246148614)) (node (lf 8929043885775664726162) (lf 100067638165556) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762089264516544363790356) (lf 792718755695558664) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584211053) (lf 7969669054559328321544) (lf 7584211053) (lf 7584211053))) (node (node (lf 1286299) (lf 16107462768) (lf 8560262124484747264048) (lf 1286299)) (node (lf 12953526425) (lf 16912466044) (lf 12953526425) (lf 12953526425)) (node (lf 1008925627905638552) (lf 1071941932995690510) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 65428660084791) (lf 738667307118886924) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 319495) (lf 3293449) (lf 7969786151448175050766) (lf 319495)) (node (lf 15637815463) (lf 1008906383028650038) (lf 15637815463) (lf 15637815463)) (node (lf 5839118409) (lf 7527172396562072010796) (lf 5839118409) (lf 5839118409)) (node (lf 1876131) (lf 137999849914406) (lf 1876131) (lf 1876131))) (node (node (lf 1204243) (lf 3391803) (lf 9002803823975835500566) (lf 1204243)) (node (lf 91277957943850287122169870) (lf 109961632350236) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062970472298815628) (lf 954868679756595264) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 68727060930605) (lf 1062977065811017832) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7895918115861830975622) (lf 3211631) (lf 7969786163542802956324) (lf 7895918115861830975622)) (node (lf 9002857885867424759972) (lf 117659958689846) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973401683) (lf 1107970729612066824) (lf 5973401683) (lf 5973401683)) (node (lf 62129454063665) (lf 8560081958509419560968) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 990895282651873428) (lf 1134996726496591896) (lf 8560226100085774745656) (lf 990895282651873428)) (node (lf 2056383) (lf 6715425574329711493144) (lf 2056383) (lf 2056383)) (node (lf 1810587) (lf 137998641954836) (lf 1810587) (lf 1810587)) (node (lf 974905) (lf 7969732107153134878732) (lf 974905) (lf 974905)))) (node (node (node (lf 13490004103) (lf 3408153) (lf 675621310113693716) (lf 13490004103)) (node (lf 1044931881714614408) (lf 109964249645128) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 5973286921) (lf 9297978763947629002798) (lf 5973286921) (lf 5973286921)) (node (lf 7315693637) (lf 936845489918836784) (lf 7315693637) (lf 7315693637))) (node (node (lf 83418980732527781374738436) (lf 3260743) (lf 9076897045045469675542) (lf 83418980732527781374738436)) (node (lf 8781505959783715618958) (lf 10603839518) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843434569) (lf 8265105225299742343240) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104396091565) (lf 1130537662861443182) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 18143619751945) (lf 3359103) (lf 9002947946860493013028) (lf 18143619751945)) (node (lf 101717107957911) (lf 116561655005256) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553951382) (lf 936833944040112140) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1990771) (lf 8560226073697495678984) (lf 1990771) (lf 1990771))) (node (node (lf 53328528793629) (lf 1008913529384468508) (lf 972891874627551300) (lf 53328528793629)) (node (lf 8389107741) (lf 918817892102406168) (lf 8389107741) (lf 8389107741)) (node (lf 6241755165) (lf 85222218039318) (lf 6241755165) (lf 6241755165)) (node (lf 1007723) (lf 9076590794773249785868) (lf 1007723) (lf 1007723)))))))
set_option maxRecDepth 524288 in
private def p36210 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x240c458917d274a1b2c3bf8654a6ff1aac029937f00f2218442f88e7127a240c45893a50f064ea63f3917ea74f0b3c11d53a5842e1a9c11e846906ca15743e653a3859203729cfc6a7042e2164430885f12ea239c49e8947120622c4234823b0aba0b249cf5381a2ee014c8c0939d11f225cc42b9380a74324049c5823aa73f1f34334877f0e661954365917ca73b1a8c2b08468a73723e40bc939992e6215c03b5397924a23ea9cac7e522fd4e4e00480152723153c9c7c35902494e363ed9180a71724f445853898bc61352398c6690e614e1e35787d1270b19a439c45718ae215b42f85383a5ea252a9c0c07926ff0634884537d85a208ea9bdc6690f5114d6341853508b515f61a087ae8af715ec2f0857ca6f314dc22d413f82ea4422001c04f027e000c03b537782e644229bac37726c523fe234813d10f623fa9b9c6a30ace11a29b8c95126df01dc1cbc93d10bd0e561ca83d9072d4db601e87cea5c308549705363842e4d8a063c217059e08ec063936b915a21c64b78870a6d30034004815ca6cf00240af5365842e08ec98d8076a6c71a7402d823ca6c3085c070816f06d608f44b1c13f115e21ee4b1887aa6bf180c9aec6290c851ece0b29089030e44920b2c1850322422a0b0c165002a05823d6c0e5023d1c563d9865b0f591c4638a86590e2122e64b488b899cb1e5c3cc8ce4a6b707740729264a6b30a1c16f53578d9a1cc29aac08f015d4d4e3c187aa83f30f541e7862b03f14d46217843104a14d3e216838ea69b19c4012534b81ca057a483c72509ea241c4bb890ea69310ac222534791ce254a114c21500660aa4114534581ca04929a1c08f01ad1f3e04780b28f971f2c33187cea68310ac2235277838249dc2f84bed97da20745f7464b87a60f6c19184468c93192c2eb86489317262c472c3cd11da239299fc37b267b261446ac97111a92fa63de87b917d14cee3e487c7071a15da0f0c1bf03c14ce604780b0a66f07140df80b0a66b148c3c65333811e0352146c21d051a0092982c05326094cc692783bf023d4cbe1b6823ca65b10a4220532b85921cca994c0170ce54c9e3538466a64b017c2345323866a0fb2990c1a902414c7e10d86b10ce54c7611e931b8e6a215a98cc0ed0ada14b298bc47b25fd4c561678b30a6274c4c5a8879516914c4e3cb879917514c4603a88a191424c3e4ba8858918725bc461530d8d7608ec985c73512954c264b988bea5ff4bdc97f8074a60f4bd448a530588ce4c0e03a930191f24bfe4b98856a5fb005400d80d4a5f713945be492192e2248297ccb7515d607f458352f7842e22a447c823d0f7a11a297ac97311f14bce2ef85ef09ad4bc610a8228a5df018c04352ed82fe05cc0c59080a5d72ad40fe8abea5d30bdc3994dc99b9234c40b58d2e9b9305fc0b98dc8a5cf1aa436352e390064b8a972c67b09061162971c7850be14b861a4867d006e08aa96fc7a7102502e60728120816b02d400580b8a4bf10bc92f52dd8376107409681ea8f4706ec21080c503d91e763d1879d0ce507de0e081f6a5b715a440ac84d1125112e30788148253200440988150f061a3c339412382460034094444988960f3c2244845800e211442152d98da612b296bc093099602ca941c319250522064b88880a5ab19f411452d38ede036a968c38d25894b3e3c183850f994b3619d83eca59710342088234a59303940b148d992c623624aec97312b937066e08dbf0be123d649e88f4a58f25d445052c58f061f32961c0e707d94b0607288a7808e0d6c092484b9096229a04cc1c501314afe04b80d4a56308bc012488fa562223a95ec84f11294aee366872ea573086c12852b781ca057295ac5090c85222e304888aa567103c0ef52b1930224fa089c11902160092083c10702260092957c28b05f9077e30681dea5570efc955529d837e4a72956c6050a12135a955c40308891d8e3f98762a55323cc436c96f10d94a9e2038446a53706fc94d495992de2562952c7830f51233e30284d690a7214c46752a38c0e4a86206929f90022052492c97511e124464c08924909f213c488492b928624aa426c84d1251235e495894311ad4a3e0df928ea53b184494dc40503c14a6647a893d114924be4788975125d49263089248a52f23344b88886a52b052c0d9528f8c264a3a949c8f112ea2532948c1c1038a0352947c41303c14a0618e9280a51b0a2c17c528b8d561b1a944c6570f914a1e33186690e5d25ee32b86590e5d2146428897aa50b1abc3e4528388061102940c3bf088149fe10e821f07d949f614582c4a4f7019c06a48eb91d622164bb8884a4f308b420482bea4ef03b40fb48cb92ee232a93ac44d089e17c24d6c9af135a0092939c32f06a149c63c187aca4df161c28d8540a4db146c2b4526b837218040e852698816043c923526796fa031457d485590aa24942b4526583c207742058124a4c70cbc1bd5261822a06d292fc1c1029207da92ec3bd0f55251634586c68e6f227c39ac9731151036e39a86610e6d036606c801301b5210642089450ca9496e16f8987117725a445d525981ca009292bc1c103f123a647492559302223a929c989112f250c44b497f930225fa928c3d10721493e1dc924d88021102925c409058149260df80ad1117103c0f0485190a2222a0efc1bf0222077a923c1bf03bd) (ReplayFast.packedGroup 6 0x1dc16482cf05b6218442f915d22fa239c49e876d0d52240c458846925ee4e7c2ae918106ca1ccc33487cc817f4eb48b3804b21aa391c05f91529c8f05e49ff40bfa2ce43540bc93ad0096002400a806920a244240f3807310b2216c05f897512de23c444d8e470242071c21d820ea65f1a2436687650e1d391e9e993b88ca745fc1a6853b020104f634f84f308cd02fe84d80e100d2414435691670096005c00c885910c225d447388f110ee240c9b9918122de02fc2ae94050a5e116c080834d0c9a19d433f917f08ce45ec3c184f3265e19ca05fc85712e621e443088e7120621644ba884308d204f42328653017e001a2b7c04b0ade01ac033915322ce3d4482886a7042e05a49d6936500ee0b2416782db10c2217c8ae917d11ce24f49e186a90eda240c45891810e624e922b7ce470add501684d8fdd22fe500e341853b08b53f7634587830f5e1ea43e68335081a0d72723d0d502d23d448b3804b001200540098e4700f2454c430806904be091c473890326e646049bf8f5102d201e442d896f113621644ba88f122ba414435f9167275a16d42dd916f0f9a1e0c3c5917f0d06116c22c853b095e426c88481e7086e083c0e380b1024e3f741af809f0802102458953ff80ee4c6ca004e478d4e4c722b7c1b30096459c86a81691ea24eb403b885f127a22c4a00915300d2414443088e712064dcc8c08e4722124ffc2b781e703ea2beaa00c36b273d4ffe12387caa7fb069c2adc03f010d155e2ab85d90ab54f5602f93d4a7c3100c15f425184a23d448bc827927c14fee3158646a7f315742b091810d564b129fbc6a700be0e942ca93f5a73e0b8c23453f388ce4fc6065887111f94fbe30681dca7db4d3c21683e105ed4fae11d831326134c2445453e1a2ce4f8413b915d22ce44249f4c43708922da29f3c3d305ed4f9621b8b6916ae4f8e213838f07a211029f0c49726fd4f7e4b98878a7bb0dac11e53db89e61ca29e9c54f27a54f662b9838502c14f5e1ac854f0f5d4f569ce82e325ef085c97b46e98d961ba29e8c6650cce00929c5c2c901ad19461bb9373273e0b8e9c5890084a345e43288250855f0b8c1578095052d4f0e028836d276e08f297fd30100f1236e029939c8ca3193402992ff11b6460402993d1275a01d442f893d11624f0c8a98651273e45741b6827522cd4f0e8c082630fbe459a46dc8db22ee4f0c8b746518ca2193442f893d116208ec16482d122fa4f163b29356a787014c017868300ea4f148bf48db80a619349d6930500ea2164430885f10ae25d4473893d12e6210c48188b111b621e4234855d2786454c9d2878327a745fc341916ea7874f0c9d6825f22ba4eec33a86510f061f341b28241071a43540bc93b501c2426c2a787af068210e41d652ff8d5a1aac8a99181275a4bfa9e8d17b0cfe45ba9e2c7830c9a218442f88e7127a240c4588469274a15742b193c522a54f3e2f18646928f25d44a38654a79b4c3c03953cba6fe459a9e3d09b02fe4422997c6cd22f94bde352932e80f71b34387407980f2000403d52c9805e116a3dfc19b25911dfe3b286a90e6509468bc82510f7d1c8614c870e84a309448b3826322a64eb4353821700a64f1c11d82c900ea4c1442c886110ae25d44738973128e240c97b91810d564e94334877f0caa1c848be93c98eca1cca9e3c053276f22a4462c97310ae4eb403a425180a64eb403a886110be215c473893d12e6240c458825122a61a9c97b91810d564ef49d2425180a61fd48bb93ad00ea217c49e88c511b621644ba88f10d12086c35693b706ca0e8c128825f05924574186831305321cec8b78459095e1c3c366874b22f94ede9db93b2a6f74dec38553b784be45749d693c7276e05a40bc818521aa426c2b992c8a78f4eb412f915d071a43540bc93b6a78b1f341c690d4a787098c8b353bf910a2242987d30f11e1075e0eb8126a76300bc29a537f8fea45da3dfd17b22f2014c9bf93ad00ea218442f88e7127a240c45887bf06ca4e7c8a993b122ce0e0c1c0918126e643529d8c05322f24eb403a886111ce240c9d890d526e605e442f893d11621efc1b2939f22a6236c42c897511e24efa9e0c43707594efe8c0917906ca097c8ae93b78fd210e48bf83ad0d161e0c1a093b90f5d4ec602993ad00ea217c49e88b10f7e0d949cf9153118a4ec49d9c7df23014e7e10b86a704791efe02993ad00ea217c49e88c510c2239c48187bf21aa4dcc8c093b322a61a9c9c0c4690aba1f2a3dfc85f127a231442c897511e2215c4b993b722ce068c9cf87bf27014e7e42f893d118a22c49d8857322a6058c10b86a7273e006c11d915d05920b3c06b9050a76f4efc8c086a325ee454c12f915d276e1ab410d825f22ba09441648313061a1b8422c916ea77f1aac2b987cd277b1e0c9ddc7e922fd4ee6297845b22dd4ede21b9108a76b04ec00381e5011202fc06e9050a7671ab410d825104be098c164915d275e459a9d8c6ad0436098c1c6916704a2097c164915d275f1d5c21c8312a75b00bc8b747bfa3021a9c10b885910c2217c4ba88e7127a251c48188b108d208f411d87bf0592195436486cb22fa1aa439c531d842e05e41b5931d00f14eae0c59108a6ff45dc3fa916726fe4e061319152a6ff45dc9bf9380a73f1aac353821710b2218442f939f12ea239c49e876d128e)) (q (ReplayFast.packedGroup 6 0x22ce366870a847f39141289167047e02fc34d8f5104c215cc1c2915311f222fa11fc23f22ba09448b3887984e63d4211fc0bf0a72435405f88f122a6254c05f823f0d36231447388b3273e04c443c52718c56170a8c0c94311c545de14c80a09c930394724516f8682049211fc0bf047e44263f89176847f08fc05f825122ce44248c0916f272945f647388b2a2df3d440d3803f0a9e0d643c19391024649c49eb80230042104c30986570cb204a284dc5d90ae941461b2855d02c539261c681629c8b02fc4a9c67b22dd08fe05f87f1017e08fc29cc47322dd08fe9de88f122a6426c29c90d5017e3d44139915d047e4e52462c0bf0d36254c462423f8ca2460407080bf0d361e0c8b7867b007208fc1b288f922fa1abc3e6855d10f123e610b88f8847f02fc33d869b047e210a29cd09b025614e247cc2d10e8e4c32454d30b0d7514e67a8827322ba02fc34d916f0cf614e443cc469120224f44a888438eba1aea29ccf5104e6457410b80bf0d36157429c939f04760d943de82d1117e460229cd16f017e19ec34d8e491c8a1f6c29c423f842e02fc34d8f51129a252c4ba8973108621e445488f9000e04ec11f8467017a0b249da806120a123c69de82611ea114e601c88ab116625d447388f1120614e2494c039129a252c4ba897311e223e429cc45908b611a423385390a66187425185d5125215a29e6c00b01ad4e0e9c186ba918b231435d53cb86de159c6615399a73223e27a8cf51017e120407f48bf917e45f29e3c941123f25dc48f53bb8cf64de2475c8eb087d03fe07f93bb22ed4eb6359838325894e8697185f101da14b2398c7310f8d4dde3a186ba847b085c11e5179842e1a749ee40ff817e03fc8bc8573271945e686a8f5101fe15749bb9178855f1b441575179817e1a6c7a8805325fe11a207fd17901fe4ef41c287ca90bf085c09e82db274103fe07f915d277a096c8a990d51ea24ddc86a885f1ea2014c9d6807690bf02fc42f893d11624d8c1b287ca917f02fc35788bea7871abc9ab53bd817e1fcc8b340ff81fe4eee3f880bea77300ac0c38076a767158c234537d842e4df29b0c5d5125324a44b88934a68f1a74723517f8cf61a643a386ba81ff03fc8bb517b805e01d2462c75d017d09463f980be81ff0c0c05f86b7050a03fc86a827f1ea2126c1284877887a0842128c053017e120434d838100d6094443b855d08d2231447c48778346058c07293c684a3014c05f84810d360e040d1806b10ee2f9c234855d0f7a09442e185c102c6460430180ed0d664b142ac40ff9ea24ddc07f5179a30244263ed80be81ff03fc2368f51009e0c0c05f86b7050a09fc34d887726e611a48c0855d0d660e0c45f495790c24d1c35d40ff9ea20c0c05f86b7050a09fc07f836512ad32869a3886092cb1eec5fe4957809e02fc34d848110ee4dcc23491810aba1acc45fd2c5272909460d482510b8121de05f848125fd15263a986ba84a302fc240852f27a645bc01793cd08b503fe2a4909b01c200ac02780bf0d3612041288077077a0efc1db885910c2215c8848cb9194225d4473897310ee240c43c937308d204ec8c0855d03fa1acc96280ff0f3245fa2a4c1a904a3013c05f848117ce0e0c8c092ff26e504fe2a485f08203016c9b040bfa2f209447a88279020209447a8806522a61a9c030905100c64354025917922ce500445988e7120602fc35486ab22fa4604279856708d502fe09f80bf22b904fe1288f5104ee45e205fd167276645e409f810104a23d44025806321aa01948a99401115225cc45f88b311ce25940309051059e1a9c00b8019017e11b48bc86c7277a1cec33986c927b645f43b293af22f515be4ba8956820315bc080496192de25822b7d17904f215ba9dbc2a50cfe1304374496380a605b40708962a7574c2418853a983464f629d3c01b01b9258e1bb856712c64e7a080c10127954dfe10b93ea820345e4080825104ee3d42128c251017d3f7639488b311ce2592329c8a912e6215c0384101a6fe4e9c7a880bf08da4ff49bf93a71ea204048b380bf08da45e49d981a10d5615cc2e085c30c061f1c3c187890ab104069bf915300be459c86a93a71ea21a9c05f846d020246042b3936127fa426a080d16f26fe4e9c7a880bf08da4ff48bc86ab26fe454c02f916721aa5004455897510ee1a9c84d816f26c200e4070855d02023f743294101a1aa03848b3816f0a5e04041a68bd722fd4e9e037827a91bb260446e83cca6ff45e4132856f817e3d44128c47522dd04fe34593ba817f09448bc80bf04f245e412880bf1ea204fc8a986a70ade4e9c9bf46d58daa1cca9d3c06720a2012c9db8e46a6ff09d48ae4e47842e4e9a2b7cf5121aa4ddc7a893ad009601dc430885f11ce24f448188b10add2f5e3c187c68adf012c86a937323021aac09f91530d4e15bc10b80bf04ea08ec9d2915d059219a4168917d0e661b14560456f82d204fc8a986a71ea202fc025856f034605340cd9177213600ac039886111ce240c23493f9275115be09f91531ea202fc0258169275a01cc86a886111ce240c9b991810d4e11a42ae83b70f9504fe13180bf817e459c9bf807d00ca018403190d522ce125c09f915322ce43541b5905117ce09dc8ae82cf27da2f5a05fcf510ade4f2c8b3804b017e01ac033915320a24eb49d586a726ca) (q (ReplayFast.packedGroup 6 0x2fc27293ed04f24ed44c09106a1af02fc96a8973262e435c1399307266a1a9c0f384e501994b5623c9156a1af02fc9b58973262e18d41b5936b262e4cd40ba81e7157a502455a498182ea2b12065c2cf019525c605f897108ee414a4b8c97127ee02fa4b8c0bf12e618d49e990d725aa079c86b92d502ea260455a827703e650142158437157d18d631a81ab28164134819897312e24f9412e93e920954f960d5904d2066409c824836b28224f948255411817e069c81281ab209a504413b9054a8231a9c02e9179280e22ac39a89251296413c01c940fa73e13f4972540d880a491a67fc42b03e518d6a058973204e414c2b18971017e40cc31a864919fd502e4b892faa1a3433c02b938f21a1502621781f2a80f0dac9ca53ef812602c24b8c973017e4fb49dd8971220e079c0d384e515fe07cc0fa93d9079e10ac2eb8b9d248e4fba883c46f220d501623b915e98f3325409c8c78a8031aac5eb53ff96c604e45d753f9968e0e9c5b653f784f226029f7cb6d04162b8a9f6c46f21a54e5e9cb8468a7d7246447953dd86d62d5a9edc56317014bee97d80bea7b318ac0fa53d388ee45a286bc47721ad4ef62548098a62f11e486c527187c20e628b9c4bb08b1425622c864d08cd25ce4b9931724e245cc01f80bf04ee099413c93bd09ca42548268ac1030240ca9ded27116f94c5e9388973007e00f498b80bea4e3018c4b9800d017e25c40d0815f02c610bc9389256a77711bc827531783422df498b84e5206545ce4b9803d004e003403180bf0102058c1b29173277641547cd904f0d364e4447789250e6a2534965939f20921d7c12e904aa77702fc8b992faa4cb4a4c9cf4973817e25cc932827704ca09e48ac914f209a015c272938f276b11bc8b2526580c602fc4b99265276a021a82cc7e520b14ede9cf867b00722534492845aa76b067c97d904ca74b1a6c233534780ae4d1a9d0c69d04754e7e33d86baa6d711e48b5530788f24582724c69b0ebe119c9838504819b015c167823b26d603324b9c0631c9225ca9cad15d271b0b8c9654973817e25cc9c653938d121b1a9c6d38d20664b54272910184ee0994880538d80c639249c6539189764b928b9c47908de45ca880d0332202440c02c938f8d4e0b3c4bbc97722b94e3688587f722194cd623c910ca5ab11dc885497380c602fc4b9826525aa021c0d09334a5ab25cc1329264a12f10dc96a509591e2425c812909526cb4c64353935f859e25da99dd2870f8d4b562248bea92f725ec9734973a6764b5405f8063010e06844b986350c922e0a99dd2d5267602fa9adc62b24ad4d4635492baa677018c04381a108ee25ce82984e512e54b5613b92d500c6021c0d080bf266b2df427290530fee415298bcb7d09ca414c8128f9b0c6a07245c18adf25bf18240ee52d584ee499603180bf130239260d080868197032c9b5823a930311dc23c918292ef240c8be823a92e311dc4b849758c0615624b9d15f22aa0b3c02b86a7047622c4480846712e311bc8b8496f80be4e924b6c6a5262d25ae93a93a092d31acc99d48ff80ba23fa063c057018d25260289364928706fc9ad493d837e499247cc69d11f1152633b85488e631abc398485f8d3e217a49dc5a927ed24e60358e48926f06a49c84935809a4d1a499c741276d23b60288e468ca3017c32848e780be5002405c21525a905960c5816483a3200496f41b9837207420f6c1bb03d91fe63fc880a844f08541134225842a0892115c2150455074e0dc81d283ab06e40ea41cf8372073a0f7c1bb03dd07ae0dd81ea83d306ec0f44239842e08e211dc2170475206e3fd881a847f121c11f40e391da038a433c8ed10cd22664768898911b23b444648df9286237a431c94310c521964a18864918f239c463489d91ce2272430c8e710c1212649e8848920324f4480486f927a21ba423c969108d242e4b4890a926325c449848cd92e2233243ac97710e921a64bb886891c3260447048d193022342253c96f094d24664b78918913725bc44d486b92ea21aa41fc973107d1e064b68780926325ac3c04655929219522eac93b0ba9241649a85d491c724dc2ea48e19262175246fc9390ba921d649985d4894f241425343cd91c60f32439c8e1079921a646f83cc81c721d4071486390e6038a046c8630119219e434808c90cb219c046484790ca0232003c847000d20fe41f80069093212400353278cd21c3298cc6a700be1394233530d837e4fba09ec05902794c2e0d49392a5b316b49af52cb80be4e7a46dc47f11b54a0e10d9350a303200c99a42298d0208a28b3c44f2631457602f9326a2a7113496c444b9002112a3d1c6250f4544262149282a1ab0864965488b837e222a077c1c301dd1e36401878c852f087414b44ad889a12b20edc1bf03b507760df81dc83c706fc0f14235843208d236cc8050db1204e400881290232004408480f9002203a19fc21f067d14b6227852c83eb07040fa41f3838207ca40bc801102d0abe10e82ae9ea32cc459a845f165923c602c805f209102fe05f805f11e2454a722caef0f762b6a4a9c5210ae923160a08024917f1cec39748798c9e1ca2163c0e5271d0b0e16183d3058d06c607881b08a7317541e691811271094624393ba847f00e49dd40bf817e14e405f910904a2459c11f887922b908fe05f823f2719) (ReplayFast.packedGroup 6 0x486c02f86a711fa00ec83b822b21a6227a825c06322a222ac47d921b0076416447b884b0456412c13291a700be1a9c965905108d1412e0cc819f20954546492921b20b300ec22d852f0a6e430c0cc8124a09747dc1a490c2858f463c82582c720b1412e86791cb004e00fc01e921b2186408429b82a120950b1e0cf847d0d36433c8e58261234e017c3f59245243645442978537058e430a8a8c03b0cfa412c22d88ef124a1cd44a6823b060e1aea8a7d14f246d434e97a86350aba11a2825c4872209015602b82cf0d3a4dfa018d0fb006241dc91b90d300aa433c8e586a726be158c8868468806300c481090fb246e454482590d3a34e098413290d2a09711b402d808f00c2158c3538469120645f48255151a46e43ec3fa91f704f248f42bd847d27b545362b1847708d100c691b8031229a453e136827121a5453604d90cf2396463c16182a1162a4436238921aa217010416151058d0e4bc494c845a806300c483b9237010a11b403090fb219e472c88291a7221647dc1368279231e48f401982a11016415444f510b873605f41b583951579441604d90cf2396098412b91f7231e0b0c0be863985422ada018c031010a43ec91b857b0ac62b240bb9146806300c431c4b8197022b040978afa8c7348dc2bd8639170216545604639a1f611f431c923d0b1709e48fb40a195722afc1828ab68063433c8e580bb21f648dc01890c3034a451c8fb843703ce02842248af883630f6c16240a183e607d49ec842b0c5a2da45b9858b16e100c686791cb011643ec02a80e1006206c48a381c904da463c10a82a1014221b40035101872a4f7286cc7f32479434e82c923ca19f09dc867923ca1a3153c09250cf84e642763f991f6a133043c2058611248d425e01d867d0d76253449292c708b24bc4257829926d942563a19242a0b70b9c9a150598fee47da82bc03b08b608ac297916e868b216442b92c70e6a08ac978823b047a0fdc1a28287083621a426fc8d306f5136626c85db09bd18d639a904f2596006c31a50558d4e017c10b873525ea413c9658469011204d441f50538d4e017c16884e312ed367e01c8d9ea09f1a9c02f904d8e6a412e9c5823aa0930bcc35892b88a9b49945f3413f8a9a04fa819c0e102de04ea5f5c05d27650a5e35992d081930a5c064826504c22faa5f9c3b5088102463688090930300d425d8503122e245449292f5212924e602c813d05aa4fc231cc56317e5170e1498672852f032413085c3052e441431c84970fea442a31cd1050fe6443214bc0bf09ca03242e1846d04ca097404289810c7245ac49c82970fbe462a31cc05909ca18e47244981a2c21fcc8ac49399302436214bc939213a0604562409181220a5a3d6c40508021eb2813c6af2675409635493569fb34fac5f34da38cfe022c01a82a501464aa422c4d9f8a6e115a5f9c17d159107360e581cd0a7125ce303880e86ff0dfc0b140cd80b645e2064c5c308da032424b827704f203348a787f522a90336066904d0fea414a066c0bf00ae03349b2915e819b02fc47e87f522b103262e1846d017e0324066905522ae23f48b049718c06155247ec05726c9033606485c308da02fc06688fd2092412c02d869d0ebe194482d904f0cf64e7c47c894b20ae1cd497a86af12de1e0c82c48fd817e170c06480cd08da01544b8914d0ebe139447e49718b8611b405f897117e64d1a4b8c69d08da25c2066c0c904fa170c03f846d017e03346d18d9f204e4124825869d0ebe23c43f8904f0cf64e7c4a5873525ea4b2c23483650f7a1efc4949024819b02fc2e180c908da4bec066914d0ebe139402c88fd8d36119c97a894b273e4542066c0bf09ca02fc23680850d3a23f41b2816103ca03344b8d31925ea25c48ad48fd88da4e52064c5c308da02fc13980c911fa41548ab916b09ca501a099c133108923f613988fd0b8602fc4b982730fe6453a4b9c27308da1a743f9916512e64c625f9c8b112024c62064c27301922fae82a88fd8fe64132064c5c308da02fc06490d9219e1a7498c92f5129621c486940c984e6170c03f8085010611b405f80c911fa455c8b584e5272a0e9456248fd817e23f48a884e500b21a6c2338973a5ea25c64a5887091fb02fc35387f322ca139498c867b272a23ec97a8365124a252c0b1939f003603943a8909922da00e415b8459095e02ca438c75b273d032613985c3010a11b405f88710fe6453c0648fd890e3455c7f080c980ae022c2729319272a23f41b2887102c20794064463586ca058a2e1c9730c6a25c42e192d5204e098412e904b209a40cc0ba909697cf00d49c845c392e218d44b985c317e64c1c13c9049204e41341b5904b206605d421b8be727c62faa5f9c0bf0c6a25cc4b885c3260e09e427290d1262e09e48a7910102ea2fca98bc059271e501c8ac530784ee170e96a9049260e415482580bf0ebe1a744b9902700b625c431a85c3209e4e7c4a5873525ea4d8c5fbc13108d1170e81380bf20aa412c3af869d00b62fdc2b190530b864f648278bcd273e04e44a5873504794c1e96a897312e218d48138273209a2b040ba9032a5f7139486852d592e24bea86bc67b11f125c64b893bb017d25c686b826521ae25c431a897304c2097405f930726d64c5c99a817503ce10dc2e193d908922f2a883c3cf0731435e86b863512e6)))) (q (q (ReplayFast.packedGroup 6 0x5a483b804d0286486c017807110b22494a1990c306924e62a19c0311f2a00bc0ce92370912116ca18c6872731050ea17923d00623e5483b941f2396013490d852f0682050c0188f9504c647dc0b4802f00e221649638259231e0d2434390c322de40840ebc04303ad50be90d869b00623e54240941f239641dc026942d805e50ae03a839712a214163ae939e85a700c47ca9077283e472c026850505a5239633e916e8a0b1cec0188f952436122c0178075072e254425bc69b273d0b4e39d80311f2a01342748ef71df648f43b5825904c648948c791f7005a10e49c8885910ae216c49292c725ea230c48c831506260a6c14f82d324361214343845b045611641a184b70962239427284650a0a185c28d85d4a85310f48a3542791860c42a12c69b090200b433e9416a83f507c12f923ca84700b403a5421805e01daa0fc25b2139506e1cb895109d200c47ca84810d361aec3fb873b246e1ccc2a794158cd219643d753e38cfa1a643a3915122dd4e2e0149243809a01d2274d243271648f43a184e9072e2544a0d44e980623e54029941500623e5427493e2a83b00a403a541ba82a490c9c5923d0d32501286cd0d900ed506601486990e8a505e4ab8074a82b00c47ca938b090248f2274d38b247a00c47ca848109d1504e4a89411872e01e29fbc4af08b14bee01880751f2913be01892fb1f2913a60188f9500a6490c9c5923d0d323bdc77d84e9004e010c90d90c30cf613bc35d93b712a214dc1cb892927d705b403b5095a5f601da277d38b212a48f2274c0311f2a4fb4921938b247a1a640188f9500a6451c9fb846908ce13bc27493eb01363bdc77d921b28122494a05c94d0e864e7aa04c67b27b950169cf921aa7ef00c47ca805324864e2c91e869912062404430895127e201dc0c5817302fe06348fb90fb218648dc0728937248a19e49bb53f180623e549f6c02f24354fae0188f9500a6490c9c5923d22c24a4a9f4c267270647da949c6990e8a138c94953e58d0e116497884af05321f3a9c5c0311f2a4aa49c5921aa7c701d40149020a717490c34f80311f2a014c9c591cb1dee3bec017930500ea13a427784e310b2215c49292c70e6a4bd482c8469234e09648c7868722de4f7622d845927a717dc28d84c72777242c47153b384c647da9ccc259231d4e561a59398a72300c47ca92a900e94e2e977825f234e00c47ca938b204200a49c89395244a1ddc9d953b58d0e11629d9d2430d4200c47ca807510ae1cd497a823b08ce1c743928bbca6bf1a84014935ea7331a14115539580623e549c59021262e490a8b9c68722e54c5e34f8029262d4e460188f9500a2097c8d3538f80ce413a9c5c27523ee4e0c921825f234e1a840188f9500a209ac8c7827523ee4e3c11d916505920b6c87d938b20ed4e3e0188f95005a194a9c5c06726854e0e0188f9526fb062c8a3536b859225da9b2c607253d4d8e458839700e94d7e16d933b80ea4c6c11d53358d3e4c5e2719304a60f122491b52fb82fe451a977c0311f2a4aa623a921aa19f0134867515980623e5486cc173228d433e9cc813c806343648fb80310d36433a018d0d923ee00c4867c279247900c60188473243500c686791cb22c200c403291a700c241dc9a3873522af252c4214031a2ae00f401890d923ee06ac043916122ae00c486791cb08da124c912921b22d645644a591a70e6a017c47e823b20ee0b249a15157a1b247dc86791cb2042455c87d826d04f209848c7923d234e0a84019869d00b6202c44f87351c8e41dc03092a908da4152954d0d923ee09848d390cf2396455c87d805b04f248f434e826d231e408401982a11016227c39a8e4720ee018411d82c9006206ac8bcd3cd010d455e81090d923ee433c8e5826d04f209848c7923d234e19f434e916f113e4b1c39a894d268e41dc8ab922522d71d7c23c86baa2af00c4249916aa1b300c486791cb21b2125c8ab922522f24084138918f05860a849548b14a2f300c486c8497007a4b5487d917924354b560d092eea2f34364138918f00761a1c0188265234e45e41cd812b06d645941ca88ab258e45b411590c30752069c55e52d188de23f2954c46f2435455e95491a70062436424b90cf23961fa4922868b22ae0b4492186a90ed61b1a8abd0cf2396436401884970fd2491434591572552469c02f9147086e45e49bf51578e761d2c8ab86c6a553099486c5293a706119a932c54b0ae1462e22c92930d75456e030808f209d456624190cf23961d7c2a69021273e252c97a915b08ce01648ac5179a2f21a6c91e51798d4e09948d3516f80660a84978516d80720d24115516b80be018c01881a1219e472c043800b004e010401e918f20420a84978904da09a227a8b2c05b06d608f28b0c67b2435456e86791cb0ebe1a6c2729159a0ee425c12b918ea2af1aa49215151a58e253435d4e4989ca39228a7c03b0d0e4de41a4910d91ee212c1154031a46e433c8e5914f231e00c4013803f007a486c861902108e214dc1509104806348dc8868030858f072456a4031a46e00c48a7918f058e4146343921aa09707242c5d04f011e4082163c2c7247a463c828904b2436039401d90c326f223dc425822b0692162a828c2c7247a463c1a09051033e1fd48fb50d380be4166353937ca0a3018c86791cb010e099424a91a7244a) (ReplayFast.packedGroup 6 0x1a9c153885910ae2494963873525ea239c965823b22ba11a45f591f7026a0dc416482cb0aca48dc13788450e6612448c784a50d924894343894722e6116c11587931262023209dd21b00623e54017846d0266050c09d918f0d0e072c810808f054e215c0a181ad09d10a9e23681f182664bea0e6d30308d1072e988916e835b413c06b82f3234d04ee90d80311f2a00bc06f86c508da04cc27486a90286096413792fb234e47dc42b885b0d4e1cd497a889b22ca08ec11e846921f60b2416582cd06ca157439982b10cd607948a3818b086e083c2c5855d01be09648d3826f23ee1cd409986a7047a0d9c1b2916521f6085c10c80311f2a00bc77b8efb0392072c86183cd008e03940b18025033a022491b883f0abe218a099c03100a63e5206fc0311f2a014c0188f9527da00c47ca923d09021a6c153918f028613a497d885910ae216c39a92f527be230c23484ef03e204ac5f59237039a4e848d3806905e6094c12a8289239647dc1b287ed248a1a4c06f81ad228e011c1ad8437046a0a6418640df828604cc0f290330276430c06f82508267274c06e8bc9011204ca144c069209109462a788a6839b0a9c8c7923d228e07348d382552139073691e869b00623e5424082a7231e4bec42b92f508d207c42b2873509de119c30e839712a2216c44d8143017613a438b8ef71df6085c96588e708360dc409c813523ee20fc13384a50512472c12881cd05590946252886710ca244c2ea83cd09ea18c421a821083e3050c91e869b00623e5424092fb10ae4bd4234855d21f61cd449a91a725960d94033885b113613bc0f891f70f7e430c36a81630346486c12892368dab456487d42b180ce4e9c0b342ad80623e5491e84810d36083c184940483e31cd48d392cb06ca050c0338031247a0a9c8c784e91dfa3be41cd87ed0506491482d8693204245640b381e503e2451c8b090c3008e0d6c11a82ad05621b528b0c1c90746083a8acc14300ce006c82749358286019c153918f00623e5491e848125f6215c39a869b25ea11a4277885d11b2216c44d885910d613a482482f304a609548e591f7126a430c153918f247a1fb4922869306ca050c0339147086e0eb41a09391086e072410781e501ba002c0449177046924d6153918f247a09548fb87ed248a13a40a182f30d620d6c8b0941a89df1574153918f00623e548ac93b921f613bc12a893489df0a9c8c7803127d2469c14192cb06ca1efc27753b980623e540bc813123ee4b2c12a91a6a2b3050c0348067234e43ec09892ca854f48f40a180bb09d21c5c0188f951dee3bec110802d00a612041538069234e09fc181937d22b201da9bec67d005a216442b92c70e6a202c11593a107ee0a1c9dc51598286019c8ac90fa854f00c47ca923d09021a6c0298143285e4084a18937d234e0a9c44f88a50e6a4bd41cb92cb08d201e42ae8169026218d487d537d80623e5402984812862472c0a184e90d620bcc12d91f728664df403c543380623e5433e802d10b24b1c115939525c20d04922941b218550c6016931111c950be0188221028613a4047905b04fe507e17980d6a7eb014403a42a7a47a00c47ca802d10160a74153867d045613a40a180bb0e2e3bdc77d805126c64ee634e8051274208f4197841b27670b7c45d8872a733010c0595391a6864082983c13506f5094601593b9261e094283bc55d06ca4fd249ad37d23ed13be27790c291c724940288217005e19ec422845b08b212942fb84f5116b213c471463991920d420a1d2ef00623e5483b804d243600bc03a885725ea1cd40a191a709d21a9c98c8e47047648948e582c925a50e2633487ae85af19f4016869d009a216442b92c70e6a202c1158935274208f419783f705ae0b6446e88b505550bc61a082eb8352048a112c34904490b4e3538e46828750bc91e81432765075e450822a8287050c0188f9520ee507c8e5804d05d6463c016939110b2216c49292c711364e5492282d321f605e41c4921b06820d2434390c303ae0bc409142d380623e549be942f247a00c47ca941f23960bac8c7802d20ee01349c88859258e4e54922868b124a050c16984e90d620e241a490c301ca1b1c236930720420b0c31c53078086486c82bc68720ad1e1e316925685d750bc12c923c8287486ca17923d00623e5483b804d028649149d980311f2a00bc9c88859258e4e549cc414380623e540179077009a507c8e5816909d21ac4169942f247a0bac0398859258e09648c7868722de050c81042f1838e451c0f38437041d050ea17923d286200c47ca802f20ee01340b484e90d620b4ca17923d05d601cc42d889b10b24b1c4928459095e50bc91e8259231e4bc414c814301690bae345822388da1b1a0ebc0311f2a00bc297854f260e116a0a1d41f239650bc91e814321f605a483b81c7228e079c10784372765050e0b4942f247a00c47ca9077283e472c27486b1009a3bf477c806b04c647dc0a192b904b20b2417882eb231e00b4038885910b6249496388c3272a49141c483410692430c0ce80e5228e48dc21b830d04460a84810921b0912116c29781d70dab0fb419fc787067d050ea17923d02d241dc0a19399071300c47ca804d005a01c442c92c720a208aa0a1c38707120b4c27486b11dfa3be40a183ed05d61b520a1c0311f2a50bc91e826323ee)) (q (ReplayFast.packedGroup 6 0x50e628d88e0a86f09041ca54358c12191aa19c829171150be4188d08a2ef1ee48bb54298c1249a2087c10f283f104c923541b88264a3c268844aa80b04e487f5033a0665012321c6290b66190aa02ccd7103a33622afc55f27bf4e0c9ef53f18f2e1e6467d505b865e416a9f6c8d11191496e392925b10354fa621482f8a7bf0efc224832917094a062149280a773101c14f53b3880e4a7a929c627084a1f0492953a788020eec222463787f618dc3cd888d12fa472a9c8c68f07130e243875061818a41822afc55f270720945c4533d905a3422980c38100d64ada94dc4010889157e57d855f25354bee40e8bfaa5df4cf440d52538272206c92981ee8abf2b0457d92ef170a157c8accb8720e320745c4455f880a48dc596860916fa031406c924710264a7c8ac8b890dfa1dd43b887670e4a2dec838855f0fe218f483752ef9706080c56052a9917a0b7a94dcac103f62b7a45ec897117921468e5885103a915f6301857ca4b3090417c524d880a1112922c329089148f618e8446a46f10a41908446a44b16642a0521b850e0c1c15551f789ee45828e5c6e30bfa1fe28d3c413253d463e20981dea2ef146c2c38568a2c318a432351598c8e1924314854f0b81451e126934e8de31bec378867297e7109c5f950fb903a30e286cc3b3088143461918448a1870eec2244979882225e2491c6ad0d8d214e4298922a13b181c40950958c12222c9238043014a040c012505b883a188409c87bd03de0dec828c8d51125412e2d98648a0931824923503390622e1a810ccd5105a335a7cac82519b13cee44689229dfb189406281ee8f27100c18c87929df714842bb4ef7903a2e1a661c7bb198530fe31485b30c892f2625184f493a71444324498b8f2a1e5c65549798c0e252637f929e928f35740b98e128abf2e2431384250c8e111c5be84f70852109c2518b2d16ae499c392812d0abd24d695e84f49263109c22349138c56497a16ec8bb05b91efe3fd87c1065e1efa46fc6af0f8d157e2af84f4914303d40dc4873a77e06e2433c6610d8d219622083db0581218e08d924690bb2074683484791be26223dfc98b10351e4e21484468edb10a417e46d58a8e17c2361c609281915f6314857c8c6f0fdc2fb809f0c6303f40ea458b8c061912274c4e903a915f62d686448abf4af40f744ef898e13a6485888889c324ac4c444a5987e20746204435895a17c21e6c9791216131a1d6c88510fd0dd689781c9215d0dc621383af24990d162a78714859b090417b42cb8c124a6a153c60903c10a7e21383b508890a76029805f00ba3cea108c05108fe1a9c03b930108d1083e343916e83e306649a541d9958a2ae40628ab482870134038413b830a45b44508078826703940ce804321a1037e01d9395253214d2046c043024e06fc0ec85f08063037c01886a7234e097c13191cb011a0a72018c21125de083c9f881430266037c05d80311f2a3bdc77d81f121f604ec8e581cb053a098c8d390d90537085442c8857258e1cd497a92f12596119c234829f05360dd41b8813510e621142528846853b050c0188f9502664bbc9f88211041e43ec09d91cb03964084047822109d209ec034941e8277037c12f82750276469c8fb88570e6a239a0f8c211041e4fc427481430266037c05d87171dee3bec03381f110b2215c963873525e208ac04683f72396097c13a905b234e47dc81092cb04760d0c14e836927650236274814303e2215c39a82a710b24b1c492808d21860394033821125de083c11093f1026600c47ca830303964084047804301ba486c82b819b02920a2413d4211a0a2083a0f8d2ef03e104ee97793f101be09d409d91f683e34fc40f8408d841e4fc409980df00623e5477b8efb25de08448fb8263234e1a9c166808d068a4252046c2cb011a13a406f86a90cea1b1a166c2cb09d2023406f92ef27e204cc35480311f2a05b41d642cb879a13a40a180df042247dc13191a70d4e09d48e592ef041e08549f88133017600c47ca8ef71df61cec3b5922500ea4c149bf885910ae216c27082cb059a1cd446192cb062a0a8414f843501c20dc4422884710e510d606f821123ee098c8d386a725de04cc9f880311f2a01d41078ef71df641441a243cd81be08448fb82752852472a1d6c07710ae1cd415387330cb21b1a108d2ef041e08849f884e90286023409980df0d5200c47ca8349030a01dc42c885d258e23649ca822b248a19d4108894501be13a43b68439239508461cd86a9075a0d9414486c70eda09ea107c0311f2a4aa406f918f04de47dc0188f950422430c0c2814304b2469c353826b23964fc409992fb1292215c42d82c90e6a4bd444d92cb11ce11a41b290fb0aba0ac403381e5228e10dc825820e8423050c06f8259234e1a9c13591cb04de47dc9f8813300623e5490d847525f6215c42d873525ea226c15392cb11ce11a41b290fb0aba0ac4033938301ca058c0f2819d228e48dc21b863704210ab60339258854f04cc0a184e905920bcc8d381ad8d4e08ea046c0df0d8a1b0c23684e90d52050c0188f95243600bc04691cb05ce09d413591f7231e1a1c39986690276216449292c708b64e54115852f0afa491209dc13300623e549c18076811b00c47ca921b005e037c362846d026613a4354814301763bdc77d813b00d2019c8d390fb042e) (q (ReplayFast.packedGroup 6 0x9bc26e834d189a1304a318e971cba37743b5818500a201c442b873525ee3b143c187af0d8e12442aa4c4d87aa177c94f8c4c989f06fc60b85df0bda03f407a8c6b17a616ec2aa4c4d837e305c62585df0bda31c462680fd01ea31ac5e985550b7220bc6364c4d98960f741f18dd90f560e843c1839118a90d362ef85ef09ba0f540df85ed102e15641a68c4b182e31c4635879b01fa37b21a6c4c128c63a5c7608ddd0ed60d3462786dd18a10476152802707aa0f9c16285df1c7a014462688171ca6368c03785ef0bbe137463887970f2a0124625811d18d53136152868b1b463134354876b0d8e390c236867f08b24c3e98780749417050c12c8a0b282707140e082f301b9282e152890f004e36840458a0b10b221ac0518da38982390a505c04d004e282c03a4ca18982368a626c3d507ce0b142f785df09b602fc25e8b16988b14ec1a78c4c91834b1c4604a3389822c5a0a1c3e707ba050c516d29105f928ae1c09368944f014c03a4a0b88ea390a4f5cca100e91526028905882870f541f382c5121e050c2a4945b13d635b43408741004e4bc445188c328c2282c6b149eb8bbe17bc48784dd07aa0f9c16281430a921d04a2d81c5038227ac11488a312b2230c4998a0b01a636ba505c2d5062127ae0e281c11c86130462282d501a636822a4d45b1ca21a046c68229114a23d42a4495b81ba37022a4cd8d004e17bc0df85df09ba3af42608c1708b2117423a8d57007e02046f580f717a5050e48783d507ce0b142f781bf0bbe011c26e81431d7a36346f584c1054a305c0e48e328287177c2f784dd121e0f541f382c50e82011c02080270466050c152895b1a8e37742a48e5d05a21a840288311261208ea2a4c25504b23a5c75a81850d321204a09854892b70a940df84c10cfe24cc6228c171896256c16888f508b2117407e8dd11a5e09642458de482871d0436580411af634ac33f89eb1ade09646c28699028527ae0e281c105a21a84028823b115a258439480dd09e6358a487c3d507ce0b140e183dd038a243c5138219044228ac01289eb14160a94a2f8d8d1af635bca2e82f90e820b446c28a4504e21b1469584751479282e2ef85ef09ba0f9c0df83dd1b163bbc75c8a0b05f239ac1688a41013e27ba505c69f006a095c12c8d551dbe11d402980750e8e32849cf49eb87aa0f9c1628a27038a070c10c80250cba08d40df83dd0382282c4f58a2d1c62493c0fe8a22945b0f541f382c50bbe17bc0e281c3144e137410c80251456088448783dd28be0be45164a27921e0f541f382c503860f742ef81c5144e51a4a2d946705f2086c012929f146a20745195467a8b607140e08a1f145a3bbc16a80d31b7928b650f81c5038203740e181c528ca086c5168024a8b7519ca2d8d8aa8d317bc2ef84dca8cf0a841528e4ea8cb519416a82cf1cd951962f785e70bbe17b46d282d11b8151860e281c101b9289e1ea83e7058a17bc2ef8e89144e35ca523c0dd1b51243e1ea83e7058a17bc2ef890f1d1235cc5158a2789ba38fc1548a27098239ea515cd731d1217bc0e185df038a086401284dd1cf613044d8490f921e0f541f382c528c2070c0e28a2b05460a946b68219148e0092a2cc4e528b1291e15285df0bde13746b783e707ba4a4417b8d63148e0b3c3718a40948f35bc1f383d507ba177c17b8d63059e4a7c5234a2b87aa0f9c1629461121e177c2f784dd252228aa513c1c3038a289c5148024a8c7518c25e84b91af5518e6bf84c11d5d28ae1f381c307ba07140e082f7143e28b40128a2b1412518c5134a2d838228b45148a0b28c703146d784c11ac5243e0e181c51b16243c01282191c9e0a841ea83e7058a266a487c3d507ce0b14a308e6b1b161c5c0e281c11d7200d4353805f121e393c150868725e2518c44f490f9cd6017c3538eb9006a07140e0890f1dbe09c46aa847500ea215ca31c7351c8e4e8a487ce6b00be1a9c75c80351a4a0f9c0db81bf07ba11cc33d946311ea240422d845917ce119c23485f70966146c30e8875121e13d405d82cf05ee27bc04f8a20a8c7017c35381c5038222c49a393a384764e8c6de54618386071410d802528c2362c75c803528c6393c12b82591aaa3b7c245942b80a61a6ca15546385422672a30d45f05462672a2fd45f054a2672a2fc1c3037e35ec6b6867f04aa095c12c8d771a563614017848b00a61d4c34d86bb129a2544492839708b601dc2978169030a04846b2545d9b1a362c33b8d731ade35ec02f847311f1287e0e181c51442287c012545b854635b2a2cd2911ac5050e6bd80270082011c6958d6509161aec4a883970286061412a8d76828707140e0814301aa358a0f4c12f03d10746305840d03a1515e04f81d2a8ab091435a54538c1a025c04785f107ae0782a28d28f0086507aa27c20b041a2aca0acc15502b20092258c35b0961513637c86ef0ce51e963cf87a50ce5056e217862d02b607daa25c6630cae1ebaa24c62d029607daa23c6fd09b9510e18f9442a88b2b740ff8af89eff480423a8f7e80f71d9c03d544384820bea8e5c6cf095917f628d85890a810f362fe83cd2395507e309941ea87f0fcc182943ea883184c8d3c413102514fe30991a689631a4c11a410f8c26043a17fc5d3096214fa17dc2ff07b60beaa1fc287055550f637e84d48abf157ca1dd43316d1) (ReplayFast.packedGroup 6 0x216449294030fda37549908e7693ef18cc73d845d1d0a11cc10c821b04fe0b1e0e08493058d24667428e7b08e635cc3d7890f092634fc48c87f31ced24661a084730cf600d40e181c106ae24dc71f8dd5045622943ed83971d2601e49d4816d1bf123ce0e181c50cde4d32319c45d1d0a00141f381c307aa071431980250432086c32f866d057e395434e8e7f1ae617bc2ef8e7b09ae120c2a6873b0e1d18ce73f845d1d0a35cc2f781bf0bbe070473d84d7097627dc50a875b17ce23cc48c84bb090638840ff850688bb35cc2f781c30bbe071422e8633004a39ec5438e7f09ae12ec4d84a879ae607140e1845d0c66009473d80350cd619bc52380050d120f9c1ea877118d63a042388a87057e38fc3878687095e116447788f70e6a4bd44308a8d1a7e236c5448e931cee098c4b78e54951b070424a82c69513014c4fe4a879cf63a0423880350cde1b1c24a8d3f00a609bc12c8e771caa27f49ea88571d261cd497a896e93fb064403b463388ba291c00286331d0231ac1ea83e704320afc336821b000a1a246b985ef07ba177c73f8e7b09ae12ec38787651d160be451f8a8d0e4a2a1a319cd73043238fc01983d507ce0afc336845d148e001434486330d8a1c3c25789fc945f215c03a49fd88da086471f8e7b0d0e315447784588c671a2431986418ee21b1a319c21907aa0f9c15f86891ae61b1c73f8581037e179c2ef86410c6627f45178aa9013e207454486fd1549315610d8e5500be1a9c0e181c10e6a4bd45f584691bf215740b38c4f86ca4b2a523c1c3038a4f4222ece7b004e001434483e707aa313c7408a470eca1b3462a8d3f008200fc15f8e3f1baa1c3c3438537095e117447b884b04f245b473b4c55948e1aa40028689001e00443668673189e3a0473d848918da305e029848910b2215c49292f527624e7474687831d25291e6278e811cf635cc62a8d3f0912291c73f84bb1bb237540c38c171b3d376624480270382011c71f917311ee218403c807502d206440bd80511cee368e6fc93011ca9291e73d8c4f1d02315469f8489004e001434483e707aa1dc45238047057e38fc3438c6d10b2249496393b108b2116c1158e8d071312bc2978341071131b67408079031a3882523ce7b18aa34fc7458d7307ce0f7402482591caa0be45234c55989e3a0473d85df0bda00fc6ea85550a6e099474583e707ba395417c94611b520b6c5994c4f9cf635cc1f383dd189e1aa43568e8b1caa0be45238d3f007e37540df94611c4236a40e482db15ad291e02f81c5038211d49af8a46989f39ec0028d7307ce0f5462a803f008e34fc15f8c4f18da3a2a63ac46d09224c5c73f4c4f8d1217bc2ef87650d9a313c387849109ad3156002868918aa1d943668c4f0922125c9798049045e1c3a62ace7b000a35cc7458c55008234fc636cc6b1cfe121498b4c6b8d121dc424886c698ab00143448049092e1b1c0248e7b000a35cc3b88e7f25e612ec71f8dd507aa0f8c13c8e7706ba0d245a24c4f8d121d943634a0b83860f741f181c102be059c0d18390921f0704163c55f1c4100160028e7b000a35cc744890f0cfe130416382a9141638fa60bc8f710c201e2505c0411a7e009c23a845911de23dc39a8861008e37540208d3f038201e40b4816d030a37e473b936904aa0d949658e54858f177c2f784dd000a35cc74484c1121e0f541f382c5058e01040238d3f141608cc6254a0b9baa313c23a8c5e858f177c2f784dd000a35cc74484c1121e009c1ea83e7058a0b1c69f8e3f098219fc11488a511ea11d422c42c7837e305c01f8dd503923882002c90f07aa0f9c16280051b16282c6aa804128b60b1a628c4bb162d0b1e01f8de9037e0b1c7184c4d838230b62af8e3094174a44002890f1d72009c6c58a0b1dbe122c33d8dbd27160e5c4a88a338d36210a505ceb908ea3ae45058e4f144e215c39a8c2d146631160e281c10d4e23b49d14c2d80a228ce12c8e6a9417083c452839700a611d403a4957890201e2169c8c30629050e3b585108147022c0514005800a0f541f382c5121e050c4ab82d3054a17bc2ef8a0b098213740e08c2d037e305c1ea83dd1a6a07f42238c5894170f541f382c5121e050c0028d4712af0b4c15281bf007e255c6ee82c71c49255e2ef85ef09ba0a94519434d88e638b2169c0270bde0f542ef83e31a56010401f84dd1af6516c6b682d31b0a0d344ab9463010209e45e98d7706ba0ea462549578d5212543b58944869b35946b68d7b07aa177c1f185ed1b220d8c2ac8c4485a719fc3a9880b258e2534239869b0d750016002890f2522358c16984751af50b4e01386ed1b0a014c03a885910ae4b1c39a834d04b20b4c6b7434d9ada1a04a2d92f11ad900164878027000a0d343768817a52236e2376c0530ea619dc240869b282d0d361a68eb508ea32821a6c7530cee120434d8957271501c6260848b08b10016487802700e21a0400280530396047623a847b1d5d001603886810286243c013811d07aa001415283e7058a11d4760876b0bbe0f5440b8757101231d2002c68122de228c461886d12b20a94013834d014600140e5846d0d161aa415286c70e761bb44188314869b009c34586810d52518c3b586c708da047602981ca80e3050c35482a5121e009c1ea83e7058a17bc2ef85ed14160474023868d0466))))) (q (q (q (ReplayFast.packedGroup 6 0x41c28981cd013a00141f383d510d60afc98b92f290d700a4029930300a617bc28985df09ae29e40148107039a02740028c2500ea4c5c42c885b10d6230c05182590432070c0e2895b0d9a1d94354932f0e6608bc11682c9004a29341d3830c92b717bc1f385e707ba177c2f681c503820be44ad45038e9a138c2814c2584b209bc72c9319252236aa53cca7910b2041c2898005039a309404e52f39ca23436979932e984b4c5c4928299005217bc2f385df0bda135c9978ebd08b2193498284e52522370253cc053283902762f781c3037e177c0e28d851aa23b24014847b00a63434a2f82a11c9a086426b849b1d6a309453c8a7b013a00940238de528c6519e42c8074a8c7249442280f308ad517e6c28d511d923434029847b005201d442c886b0146205a686c4bb1d6928b62428a2c99bb34344148cdca8bb157c712545b8abe35a2a15c81d18cd194e028865320b128b6107929922e5258e1508b0c8a27258c1f383dd145a144aa12c1c3037e011c1aa81a9023d144e0e685131aa2258c7718d85020e3ad423a863328c236e2a09c4751d69392e6b78e6d0c663692289c3d507ce144c15f8963020e392c12c946507ba0bf410c81c3038a08bc9e8c9a100494ec617c9460a55b00a40178d7a9c970f541f38513057e258c0e283e707ba070406e8dd984b20be2289c963000a144c6ec87710d120f9c1ee8e4b12460be2729c4751c49392e72583d507ba111a725c0050ee20c2c0834dd9800a1dc408385ef07ce0f74956929105fa3764185c30b1c962c4c1838b749c970c141848b2086172c341858b389bb3041c1f383dd05fa00143b883d51bb2519413184409bb32cdc433c83716710c2e1858b2a8a27219c24885e7000a1dc42ef86450a25219e00287710d12219c3874963820e0014366876712c63764344807b095e394c12c8e4b1a5634e46a382a1041e00cc451886d0146504c6964e4b800a1b343b386891ca6096435493a30446392a9d6c47f08ea3ac29d1c02d005235b2725c1c503820014344807b0d9a1d9c72980d504b212bc08380531c96390c6bd82a100ea36bc42c886b0145392e02980050d9a1d9c344807b1ca6096425793a3092201d442c8857124a4bd422c84570c9a1a1c22e85871c954e8e00287670d124b9a6ecc005039a041c6c28d511d6a00a46ec8e4d041e1a1c452839708ea072c9c580511b72504c7334dd99aa21d9c3488dd927461a5c35880531cce01d442b929126014e8e36687670e5d4d7e02384b0a6031cd44768db89bdb1e944094963800a073408383e707aa0afc6f693011b0a0a643b386911bb2258c0e0849d269b157c71648db80a64c0c46d49638052014c9a68697148e1abc35880471dd6399c6f2896300ea382442b8a0b25ea157422e534da69a014c01480752642216c16488c306194d3621e8e2ca6431d9c9ab5301800a0f541f382bf04b21d9c3668e538d52394a74bd29105ed394e1f383dd038a070439980d505ed37b60e6800507aa0f9c15f8d511bda35341378e218fea350a6f6c6a918d537662368dd925ce35426ecc47508da4b9c75a4da39a96120c6a341cd839a120451981cc951b1204519c4731a8d28563ed8d5e8a77027c58641cd820e14ec50a81cd005228cc34d805300ea215c1cb92f512a24a445468d9fa2fe04f46d74a8d8a0a3af2390c4af0e4128ce29d8107142a0734014869b00a601d442b83970e6a4bd44a8845d0aba2a3451986791d822a943f987db1d2e3b14357896f275a3972546c53b020e28540e680292855073600286db1af600bc546869b00a60732546c02f09ee014c34d8d21036e4c1403a861d10b24a444928d6309d6502250ac1070a7628546bf875f15192856083853b0d6e070450a849b0ebe157c7144c6d93ee390a50ac029142a3abc34d8c55a60a2fc627292911b5d2856014869b00a62852554c09d107d2a963ed87e51d8a1e0c7604a8d8d36014c6bd8a87805e28564f5939e93ef014ca1249398abe34d229dc1070a76355c6958633252234b248cc05f11f118ce04584f3127114ee00286cd1a56351c083875d0a76352c3b3869b273e252c39a869b0e5e036c35882c91a76017c11d453b8eba12de5f38925129a12da22ec05308d10bae0df81c1139a27440fe89d6820f041c22e87f11d09041e22e8e85020e11cc73d410788ba3a143198363004e3a046b985ef037e177c0838041007e0b1c73d8e3f1baa39fc26b8be7097623dc425822b25c239dc0d582eb01ea020c61242eb81062fc2083c45d1d0a18cc1b18107004e3a0469f805300ea1fcc1758e7686c719ec73d42eb90b24b1c49280270fb63a4c1758e7b06c6011c6ea94031d1a1e0c1ab87ae86c7009c0df8e3f00920bc411542eb924a009c297845b1cf5041e3198027001e0044740845d1d0a00140e281c10cea1a443478e7b1c7e3a341b18d3f0092122c175852f020e116c47b886110964e5473b807500a2013c6d142eb9d0a34fc2458e3f037e14ec452822b272a0d041758e768a770e5c51343639d1a38fc73d83d50bbe0f8c2f6803f1baa15641b1853b069e2d22319ce81038607144fb80250cba3a04319845d1d0a39ec23982c71a7e19ec6b98035123214bc22d88f710c207140e0938b01aa36a248cce810c6611747428e7b11e635cc48c8e8d1d0211cc1638d3f00a600d40e181bf00ea) (ReplayFast.packedGroup 6 0x3672110cd690382157c110809d07ce0f7494882f704ca258a110c005013a073408383d507ba51846b1822105aa0b3c6c68d6f0ece09844c0c441061508860e181bf038a07044d08ad715e6267c0fd802501022ae2050c005013a073408383e707aa06fc0e08221008200fc04082bf014201ec4c089ef28c227b46c68d6305aa2ae456b81fb15e527b60df81c1143e0a8457889ed156d287e0df8e511b42373c16a81c915ad27be0e089810abe073400283d507ce02741108041057e028403d810707ba0be4132826112c611044f7886b054211cc72649ef837e07045898af103fa2b524c0c1cd000a0f541f3809d0442010415f80a100f6041c1ee8d691c66260417c8265069a27ba4c0c0411c360a84a308d9d05aa2c32050c005013a07341108041020e070434489810ece02842af89ef9c5a35a470d93e31c650286002898104421a240e680050ece0f541f3809d00820afc040810707ba4a4417e844712c6287c1a681bf0382028457889ed83f62b524b1c9631af5260628881cc896f260423984b693033ad423e8eb08443070c0e282210cba197c0124221800a02740e683e703860f540e28981004a19ac4f6877104e208824f6c9ed038a070c4c08025000a02740e6810707aa0f7451d807b13de098412b8443147e21ac1508e4d1c8211cc21c8a68947f24545114a1f90d60a847268e511b4211cc31949ef87ce06fc1ee82f928c251944f78a1f013e290251dc1c5038626040128a47000a02740e6810707ce0f541ee82bf04ae28ec6868e5d147e0be475e946105a235946d74a3b87ce0f7451d8e6707ce0f7417c8ee328c20b446dc8d6589e6290a686c3e707ba343417c946128ca11cc51e4d0d948e28fe1f383dd14771d9c94882f726ad27b60e281c3130200943358005013a07341f383d5038235ec51d82bf04e227b251dcd7b03821c3c3b889ed9b0a11cca2d4981800a073408383e707aa06fc1ee8219043619b415f870f00f61dc417c946128ca287c51d89ed147e21ac04f896388e63612281c44715b90d361a68e24896f11c476941cd813a073425b850304ca3b22281c09d039a086c25b8eaf0cf635fc00285030d9a17bc2ef84d7020e0f9c0e183d5038a098412b82bf12c602fc8b792c7129a2604012865d0e1e11cc34d873b273d260605f8e9b07aa0f8c01f8de106ba0d2458744b7813a0734083898104ca095c25b8eb51c9a12ec01a82a10d0e4bc42378c69a532116225bc75f08f212dc721869b18a32394623c67d22a12fc627289b4930302740e68d7b020e0704132826104ae36146bb8d6d09062604041945a930300ec33d8483038606fc34d916b129a2494963845b04564b842978341024e3592281c09d039a041c0e181bf1302098412b8c470a0635b46c28d8d1af635dc01d867d090645fc4a68925258e116c11592e10a5e0d046b2803f024d140e083809d039a260412b8c4707aa0f9c15f85ef0bbe135c6288bf110d6120c2814bf18bde041c04e81cd0bbe135c4c083d507ce095c15f8c4717e22c62628ce4d1dc63ad427182a1097631a2623cd7f1d5e3b3476480bf08e64f8a612c8e5284e228a5f8cc2518a22a2e2718ebc8a070a8425d8e4d1ca23f642814981813a09940e649639afe0a8405f486b90d635ea48ac43d0872388a478c9151ad11dfe71e82cf1b41144e366877e839b073408383e707ba4a4417b85131ade358c27293148a270f741f3929105ee17bc1ea8513057e073408385df1302135c4b188f105423142478ce3d11e2368435384e501160b3c9f94a4d89ca36824c0c46f12c7390c6d78e5d054213941678c4692bb11bc75a491796f62b7c04f8b14922b0a8470d487987ce0f749d8486b8542390a289c1cd013a041c00285ef07ce070c1ee85df038a086402084d7148e009494882f70a2621aca3293570e761d9443c8e671b4a397423c84e500b2260243cc6a7059e36bc237854d1b7121ae5208a43097613946d745139ade358c27282cf1485088615f870e839b4a447308d7f013a041c1f381c307aa0f740e282f71b6a0b3c4d0899f004a010415f8963017d027608383e707ba07140e08513044221ac766809d05f2398406e82d11b6a13cc598409d8a2608846a58053255a041c6bf809d017e073423a8eae839b072c3438eae813b041c28981cd04b20272435c0050d9a041c0e68513013a1d94354873307ce0f7474b8005020e0734289809d07ce0f546868259057d088643592ad044221e45f884bb28b121e6435887908f6041c2898221095e00140e6809d0d120f542ef93050d2e1a7c35386a31b1a35bc6ca86cd0eca086c38589b5025121e608381cd0a26027411084bb10f221ac23d8005173e1d9452648798ec2041a435c2211a5612ec6a34221800a041c0e68513013a17bc2ef886b1a56088469c84d71a8e21e499787650432070c0e2876115164ac243cc46f006a07140e08d570e9a138c34f86330a0634b448b891501ba24944ae82c910f21162110c86b07aa0f9c11082bf1a56041c15092f31aae138c58c52f387aa0f9c11082bf020e00140e685131a1a027272cc68914f121ae23d886a94f31d94973486b90d629e2612c4e31b1929e602992ad1af601d442c892508b21934a2c930490d7041c0e68513013a00142f783e707aa177c014886b044228b415f84d7265e293698b8ebc90d7)) (q (ReplayFast.packedGroup 6 0x7045f382e701b12f9e353805f252201846aa847b03823bbc271936b01b128b624681071b1613dc1f383d506060b0426dc5ef037e177c26a80b4891b041c6c5804509ee177c2f784d5266d041e04d84db1b7a37840838d0d1cd5041e2468dcf1aaa136c6de84f7013628b476f810704d60012083c051046e019c1378106945b373c6aa802900a201d442c892517ce3ae2246cdcf1aaa00a426d8d25036e393c5168edf091a19f46f68e6b00a2506403a943126f937b626d8dbd01363436034800505cb0b946864a2d9c9e28b475c4de19b9e11ec6aa4a2d9b9e35540148485145a45cc74488f704be21849fa8e6a9b9f136c6388dbc9aef120c2a644db89ca13dc2f785df0136136c75c8d6d89762e2a0f6c62703d9359633b86ba9a1b07140e0806901b9328658281fb15d131c6030929098df31645b98c6990522ee262cc82710762de2625ce7f1d9a41647304a4189c639fa51fc1390f82385251dc3e707ba027403482f9107d287e0b9865290d71204742483588e636ba3a0c0c515c51bae272830c8d932db45d1882317410c362f785e70bbe17b46da84e31b8108962c9812f1c09088623c8e48820f39ac7068ea31d961a9c23d931c819702740658d2d00d234ec0338d31020e08941378d4306d634ac69f82211aaa0a941ea83e7058a0f8c1ee838f1621089604e8d3f019634b4034810707aa0f9c11082c50096355469582a5044a1aa469d86a70bde0f742ef8d390d0208a444f88a30e6a2564461823b05920c343998d4709ba1b2426084470dd631bc41a8c58861b34ac6aa82a50bde0f542ef873b0ed60c546a584db253e12f44188c70844b34ec69f8d570e8224ea110c107013a032c69680691a761a9c0338d311a7e012c1f383dd0d1221ac39d82211aae0be4168874d044a352c35586c718d611b46a6905905c62faa110c6cd020e1aa4435873b0d1202740658d2d00ce34c40348d3b002e00641f383d50bbe088413782bf0e1a1b1c23686510252357a110c6cd0d521a240348d3f279209ec4cb829900ce34c40348d3b1a86239c45688c306d60f8c1ee838f037e0704164830d15b6088457b49978032005c366800907aa177c3868ded046921ae083809d019634b40348d3b0d4e019c6988d2b1a7e012c2f383dd07c617b44cb82a11a7209bc6a1838f06d6287c3b2886b1a9a15dc2b18cca943f34ec69f8d5705a226b621c937e932f041c04e80cb1a5a019c69880691a7634fc02585e70bda24ec6ab876510d635342bb8563175d21ae0838e5908da1244435493b85a24eac82c486b9a96041c04e80cb1a5a01a469d8d2b1a7e17bc2ef90531aae1d946a384d709762e4a083c09d019634b46958107059220fe0e080d8820f34b40348d3f1aa2041c14142259a6234ec2f383dd07c617b46af83990afe159c1bb8c7a820f34b40348d3b00961a9c11d88ad1186041c6aa88ab258e239469c869100ce34c400481bf044a0a6411a83bd06aa34bc69a81c902d62aca112cd2d00d234ec02586a7047622b4461875d062108860fe8d34820f0a943a98310819702740e080cb1a9a08840358d31048e041c6a5899709ca096457f8b5b1aa204e4096847917362b142da8b7c820f088469f886b05aa355c35882c901963534695808b044a09646a88d47127628cc08342258d6202740358d311a5634fc02580090bde0f9c1ea85df07c60afc69c82a100660894697883f1a860a143b584911a8e251472c8d5b06be355426e834b0982312a41fc1c3037e06a413181211aa214bc51991051a8d089601982a1042a038441f889f11ca08946a882631a85265e6958d3f1a720a841ea83e7057e352c2728b1890d70274110824310d524ee6a387670ed635546a88a33194123c65198d5090d70274110806b1a62070469a81e715e508860658d4d017634fc04e83e707ba34ec17b806d059e34ac0df81c11a6a2b5c57981c903f634bc0ce8ab88197027469a822100d6032c69d42218b02179c2f681c11a6215dc0f38563160507362798c94819702ec04e823700da0f741f382f71a7e1a9c695808b0096391c06588b109ca13cc4808d4b1aae0884234939d0aba357c35781cd1aa21fac6ad92cf0c831fcc6a141cd8d5e0732110c4711a8d07363b58d47020f4d5c6508d54814305ec2b18210813b027405080850106041c1f381c307aa06fc0e281c1039a009410c89971326263c15f81fb11e2266a0e6c1cd013a0284249808508da041c1f383d5037e07044c88995133207ec6b48e2b04420afc50f809f133908860df8995038226640fd825704da387449d8e228143001404e83e707aa0f740508221057e08c411786f7043209c41368a4711e619cc22086410a060d32320c1c3038a26b2110c005013a070c0e2822104321a440208271046a00940e181c50c820d344d6464187ba493c281c1bf038226544cc81fd13550886050809d020e0f540df83dd0382088451d886b147e0a84320803f0102373c0e48ad31566080428146418382157c08382a1000a073452384731c9a1a243204a3f838606fc0e281c113362bc456a899d004a07ec0408ab690d7041c257809d1c8621ac948803307ce0f746d780a310de22944728eb504ca0bdc72e82cf161928ee71281070142088425780351c360a8410788a310da028c4f64a1f9c3638944f7c03b0d0e31a410749eda522) (q (ReplayFast.packedGroup 6 0x274125806700d2012c3b38d251ac62a941648dbd013a012c125806900ce1cec6b38d851ade348434d93a10f061cd46c8894b0cf21aea6b3c73b013a092c034804b00de17bc0df85df005201d442b885b0e6a230c26b849b16f62b7c04f83111d0a4e8472a4d63813a092c0348017003201bc00286730d2209fa692c0050ece1cec357896d9a4200a44b68dbd1cce38243288eea92db1a5c240807510ae0e5c97a8951273e34946fa8e0312da3852692d3731d8934866c28d671ade36542408650954b20fc1254633a4ce090c596424b800a092c348809d009618cc240869b1b8601ac690802900ea4c1442b839725ea25446928da9154a367c6df4aa58e2e2a92692c09d09e62a9600286911a4a00640028ebd0d9a2a9498f4d258d364e7c3f982550eba39da690c69b090206dc6908d631a4a216442b892525ea119c23484eb09e2139495694091af5370e956806f013a01b434d84810096005c00c80050bde179c2ef85ed038201d442b873525ea11a42ae8de91b52369482c92cb1b820d9436681611bda371435786730f061f946e14ded80ea215c39a88db25ee36dc0d18daa9bd3120434d809d009601d442b92f508d2157439a930507ba0f9c17b806f00da00140e0813d09ca37a47458e551cfe1b34965876706ca0b640b08e9311b64bdc74081a31ced37a634d8481260a139400293471c9639843b380da9bc319ec22c4633813a012c7428d851b7200a46de807510ae1cd43198e0900d6399c476c6a711d918ce0028e851b72361404e8dbd0c663b8c366804b005201d442b92f504961a4400c806f02564dcc0368eeb263e1e0c77382550fd23a7a526c1290e15092e04e83e707ba092c12182f684970274037827f0496012c9d18dbd00ea215c97a8de10d364c145268d8b13ee21aca1887471b19293603780050d9a1ccc39d876713ee293407f4de1813a012c9d18dbd00ea21649638e851c9a36141078eb49b7b1204a094d8b9b4204f4728486b90d636a47428e8b0d3235b627993049aab1a8482c823b05b636a2692c0792716311263cce4b1ca90b961728d2c988b35a40b98d6692bb257476449ff988a07f410289fe988b27cc0ff8a72985b134499b4a2d85b613cc63c8c2e839b179c1f383dd060217b42bb8e051b3637d47078e150ac20b6c0e6496795c607ec57f47e18ee61a243874763a5d62aca299c3d50bbe1c44387868f102512360e181c50cd619b401243318bce04ac2f6857f07ba0f9c17b8e7f1b5239547458e9309ca0b6c2b38c9485b31abc399404d8bde177c26b809d00c239fc6d48d731cf613946b64005891a013476582d91aaa125476f869b09263b5c23681c30382001447792f517d61f847068ef90fee018c7518385033e0572002c48d009a3b2c16c8d55092a3b7c2498ed71d7200147278687007611b40e181bf08b64de42978de9007e04840d28de085b3014c75c80051c9e00ec246846d00ea0014727848d1d721a1c01d846d07aa177c42c8925258e116c115852f06821e64779929f0e2901ce0339290800b0b640238de9008235540138eb9091a11b40268ecb07aa177c02980051dae124476f867b00e6500c22d8ef30a5e1a4c3b1885725ea14cc9b983308a6734940db82d9008e37a475c848d009a3b2c0028ed709223b7c33d802708da01cc22d853308b217dc0228d8b096601046aa869b0ec6215c97a845d00a628b430e8875124e157400481c3038238342b4815f03461f8c7514763891a0b640208d5500a6009c236807480e712340268ecb000a3b5c2488edf0d360b640208d5500a6011c6f48027001211b40e181c111de23dc97a886108ba1574039816902da057c706400585b200240228005091a01042c0826b09390b6675c848d08da013476582d91dbe12542488d551dae00bc029826f1d4609ac12c819100ee3a247358857185a1cd462243319df21e0c94f87a885b312340268ecb05b235542498ed704da378216cc69b1d7200bc33d848d08da013469281b71bda36f4045938b260a216442b839709e213ac27989250e6a4bd44a8845b08b2117435d85f70a36238443a896711a60b64735875d04a63a2216cc053042e23b4965823b108a1d8c3de833105b24c1a6dec69b1b7a014c75c802f091a11b4517805303821cd494880d900d20b2411d8e6a9bdb014c75c802f091a11b40df81c50382362c6f68dbd01624a44257806908b2036473588ef189b0b246264ded9d721234236804d1a4a06dc029802f00ea4c1442c885709e213ac49292f527ba11726f0c7f71d4512362468eb8989b1cd411d4c2d80961a9c0508e0d00ce36f49b188ec891b0704616848d08ea3552246c48d0012018403280631b7a39ac353847308e23b7c76b82711c1a39ac1f383d5037e07146268d8b015e09dc1604c4d9c62079c0e183d5037e0f8c0458c4d1bd2069c090811f0a9e0d7c13a80c71d1131360f381bf03820724569448d9d72123476f84731899373e56c8b0f013e2d12686c73725e1136e1f383d5037e071405880b5008a0b02246c1c1091a136c6aa4a2d88ea119a26dceb908ea30b2246c3e707aa06fc0e2827104ee0274160803d015d121601e80b0820f010c05b404d89ee177c2f784d51d7228b46de848d1c9e041c6c584db266e0a6401e8d55090a01345f3c68700764c449784a2da52201a47358a2d1d12) (ReplayFast.packedGroup 6 0x123622c929925e1119600b8019005e236c73f80050962014c000868907aa177c2728075260a2164326869f124a116474584af0d9a1d94526424b800216d473d802f11b639fc00283550962014c1f383dd11e6123403a88570e6a4bd44b78e55049636a409e84e51d1611943b287330aba0b343e645b59cf600bc46d84b11d261a8c2da8e8b14824c122dac053000a12c447188db1cfe000473d802f062216d474986a30d9a1d9498284e50e660bcc6d445b59d261a8c0e181c11caa19446fc8a0b0aba16d4234815d12060d948be92ca86233a4c351805300ea4c1442b84e525ea36a40338310921f00044718e7b005e236c73f80050962014c34485ef07ce0f542ef809d1ae6135c00c801700ea31d425d885910ae3a2c49287350d9a1aa499784590ce60afc341826f04b23a3473b8e550f064bdc74948e391b601bc24c48db800a0d5425880011cf6193c2488c2d1d0200bc02985e70bda027403a88db10ae305c749873525ea1aac4b78e55048e01ac2bb87cc8c9f243c258c4751cf50d561aa8e7b08ea002404e804306aa37540228e3f1cf6009c002800100a6256c73b82630aca3954745887910be36a21aac009013a01140138001000a0d54258864f11c6098c029897714f20614545807712b6215c97a8d8a95173af48678dae94f3002404e8043004e37ac4b68d9892ef3a9c6d5896d8d3e35b24adc135030a4dbc45248f790b2215c96392f508ce193434f92f11ca1238e004809d10d70704999485b841608145e0483f83fe2f0a327c6ad275a31ac08e44b180020d5435680050eca4aea1aac355000a00042b280091cba11d40138e6d10f21a7c6b68da486ab00240008005046e01441aa93ad0962193c43c9465107e215c425c735035920fe01380748c9f1dc49a844b186aa4eb400280010d1201bc258849914f10d56002800106aa0b5c25885658eca4d42299c6a712ed12c611b8027001221e41b18db520a636fa1b1c051046e01d442b873525ea4c6462542d78012027424882d686ab002404e846d023a0b5e3b884d10a2104ee34483d507c61e0c3d787c907620d7209ac68722d901e603c8abb01ee2b6203cc0fd01f22aca000c0010902504c000c0011d0a3ad4017813b1cce01e4353805100ea0b5c980885680f3000409d8e6700a201e475a802f00de001409a80751c9a216434882bd046a2494141835506ae3794a018ee6836f086402280248277000403c806f000a06fc0e281c10276393415e8045016e134424d934c8277014c75a8135008637943438053005e00140e080750276216442b8e9f124a4b1c97a845b28064de4115852f1dce3b4c1a0868f0f5e1e0c77593731c12068c51541359d6a1a1c01781bf038a01d45f38859053224949fb80b6800301e40378005038200043668363026a009c017802d036e13dc32741b7800a06fc0e284b1016e0af4721413580de00140df81c50a6606dc0588c2d015e159414c82bd11ee04d407f4565895e378425841b78a66159404d8005037e0714492883f25ca12bc05b82bd036d20fe27b806f0382193e24d945c8a670014022864f0a6612bc2b289251bc212c4721875f13ed193e022809b0532159449292c7101606dc721456580a6519a299c1bf016906de33d81b700a61a6c03a930510ae0e5c97a895108d220fc3fe87ff1a4608544204363800a014c34d856500ea21641cb8925258e2544327884b06c61aec39d8532909712bc2688e7f25ca39ea327c00505320af44058e3e826b212c405400180f204d4000809b036e014c34d930500ea216442b8397124a4bd44a884690c9e349c75e883f8c3a1a6c33d916b08b2128c9ee464f800a1d1c271917f0c9e0114636464fa66e12c62688eae800300140df81c50002009c017802b1d7a1d1c6368ddd057a12c405b8ec109a219e49498eae826b04d4125856510d5092e0349290826b0f9c1ee82f9026a01441258e8b10be20fc6d44565805e39ea24fc2bd016d0b5e0049290849704d40288079013606dc1258d27093e0024013804500ea394416b895a893f0014616824b00de0704719849b0abd092e34e8051000a06fc0e282d10e8e416447c893b115a22c4327867b053225841cb872900ea009c05b84d115163aba09ac07900de00140df81c51caa39b4029874713ee38f434882bd008a0a0c11a80b706ae13447388e610cf24a4a03cc24b147636f404e804b049601a403380050d9a2a9403c849f07aa06fc1ee81c1026a35cc3ae8d69088e4be209ac69b017600a403a930510b2215c1cb873525ea254409a8df527420b2406d41358d3611a430e84f7000a1b3438b81b726e6159442d93a125960b2409a82d91a52238c762485b9caa141472e449f9b0a399c70480290d4e194403a8eeb10ae313416c4079954a0014366809d0496019c0348d2500f2127c7338e090ca20b64775449f84962a946928079000a1b349ab82d9013a092c0338069009634844b6802900ea215c97a83110ebe398470186511d9d0c466fc93731d2501e604e806700d20b2404e804b00f2361473380290d4e4cea03cc09d009601bc0df8d6300f24e8472a8d6f1bea50c43af80291c7a26f45758b8500ea0a0c24f885710b650944618dd1062203845544079813a012c458839700ea01e40148c449ac735fc730802926c64e82692c47b09023b22552c0050d9a)))) (q (q (ReplayFast.packedGroup 6 0x18c7338db91c121a9c045c08b03ce031a083c04d011a07044ae934c811b01340e181c508da0234083849305b204ec7428ec907d61194733821b004a4a445f88db888cb0fac47e881687d701940308e6711fa36e216cc009007a027209dc2d9000a06fc0e2846502750b6609d846d000a0f9c0df85e707ba17b40e280af01620a6425786f7061a02fc032806100c60d8c17b82d90afe032433e831105d73abc72e88fd1b5d02fe0df81c5016212bc05782990386291c1758025091a19ec18883eb017d123675783eb8ebe2702175d29105d50d3e02f8532862300ec246430d9c7e39ec01d831085d7086c31989b30dd60c342738ecd05af017c42f4107809a00046a8849b0d3600040658d3f08da041c6a3424ba8060d3c88641078cf6001426881bf185a02d402282991a72193c963894d10850236236804d0002001404681071a7e354469d805f04961d9c6a390d71aad092e083804d0935041e0028107027701fc04e408d800a0234032809d020f00f408e408d8e7611b40268001000a06fc0658d510d36126c268811d1a8e02d4022939f053234e44a692c70c9d013602686c50002013424b8d471a7e124423680050d12041c69d824b0d9a1aa4046826f1a7200ec09d889f11de193c39093b482771a9c02f8735265608ea046c6a9000a1b3400084971a8e12446a58d3f019611b434481c307aa06fc1ee81c50382350c09d808d04320af40228997004a34d42208437142627cc4ff81fb0b7a0baa09dc0cb0d1209ec10c82bd008a08d438683eb0f49041e000804d092e351c2488d4b1a7e032c23680050d1206fc0e2821b0d5a09641318d4305ae02343c185ef1aae1d342718a910ce616ec3d4813b0de61bd408345bb8b7616bc2a78c05052e34bc0b78d308bdf1e0c366931f07d7350c69f83d507ba110c3b0843914e902366a18d3900761a1c1f585ef03860f542f383e30bda0d7c6ad9395114a23d422d94030a5e023469742d784c6125c0008d5f0fbe350a026c0050d120134491804d000a1a24973804d000a1a2400083e707ba0be432982d70012012c3e6806128ca212c43c83e707aa2c3413882be90f30f541ee829904f22602425c00505ae00240008689009a194c02587cd185a01841b1c3630bde179c2ef85ed1cda3af476692d11b810d8ea3283e707ba0be41b147cd800200140df81c50196355c69d90591a8e092c45584d1258e02dc14c82bd1a72193e01d868725e10b5e00080050d120134329809d0c9e00f416b824a8c9f001402686890c9d194e1f383dd05f234fc72a84b106aa027401e864f948e1b1a1aac05f1d16070403080631b5235546fc84f305b622c4617890100fa11ac0978bda809b00143b287710002013404e864f023a00f41aa464f90f2193c73f8e8b1caa39ec6d4805f08de217a327c87907ce0f7417c809d03860f540e2824b28ca00f42238279122a28dc51c802486ab34fc1ea83dd1a96355c6a384e308de098c6a184430872334a026c00500120474026424b9a96355c6a38d3b08de414a08ec1bf038a02bc07fc70101610136002876507ba17bc3b8800107ce177c065806100ca0bdc02684d728ca2cb45978363166213e47664001800a000407f824b0ee20472125c00501fe000412586ad08da4e4a125c005000203fc2368e5901fe193c12587cd05a20d52327c4751cb90d5607f87cd07ce0f7417c835506c7070406c8b3109e60c321aac00506aa03fc3e6824b06c611d472e83e707ba0be4329884b10f2019c327484b837e07046d784f3185e30640fd8e528f9b11d475e44e79cc236942738e6c8c9f39747128ebd143e37fa319c3e707ba4ba207fc0ff255a03fc016802f1c8600141aa849f837e0714232c2bd015d0d8e016802f037e07149568e4309a2127a07fc355000a119461680ff08ca014c1aa800106c60964319807510ae4bd46c5864f061a1bac09e8ecc8c9f014c03a8859124a06fc0e2930511ee1a7c14c80b7095e4ed475e4633838216d6034933286c70f9c1ee81c105f203642589305061a1bac1b18e6081ff119400280010d121b343b286a90b6a1c2c38684af09a20a6415e80ff000a134435487650d9a1ccc164864f048618ca327c05300ea2f9c42b884b1cb903fe029806f01fe390c03a885910ae249439a84590c9a4c1427287331b420b2417981ad1c7916d6002846506aa16d2319c05300ea216496392f117ce193462a8eae8b6b06fc0e280b10e1202ba2b2c0192651119600280010aca1194029807510ae4bd439a809d0496000451d85b500d618cc326869f1b1a072c12c8d8a8c67014c03a885725ea17bc2f385df0bda4c1423486331b82383c27285631d9a124476c463389c613cc6da8d9b0922158c6db44b18d3e1a9c736446580a601d442b8735013a092c00080050382157c72c84b108ca02740e085b50c660c345be44b1800a000472c81c10abe014c03a88570e6a092c34487710962248c2dacc7928ca06b2258c05300ea215c39a809d08cb01a471990591c39092e125864e862300140df81c5016202bc2578299057a38fc343848c8497236c73f83550962000473d802f04961aac1888a468497243c0008e7b005e12c41f383dd038216d412584651b5201a43e682f901b11f3600b8019000a1a241ea85df0d9a1d9433981290f061c2c3868e8d095e0a6415e86831c7e) (q (ReplayFast.packedGroup 6 0x12c03987751b4501ce0268d51000a000402587691aae1a6439d87f10fe61f943ed8d4d1a86356c6af868f04ce1e0c69c93d70cfa34bc35d8037129a2494963822b06821ebc297845b1a8d012e0268d510002012c33e8d3904ce1902025c04d1aa2032451980c7009601cc6a580cb1aae1abc50a404b80961a5c45588fb129a119c23486bb00fe355c279871d1a5a08ec0348d3a819301346a88a33018e032400081070d2e01cc45588fb08ce11a403f92911aae13cc696407f8d621abc69d8d5f0f7a4b2a039c0c70cc2195c0268d51000a2494963807f00e61c3a064cd4b009a354423c8001020e031c52380c901bd041e02f805905ca34ea064c1c50382138c2728d57019234b206fc027018e198432b8697009a3544002846711f6249496380730e1e12bc6f08d4681930b9c06e40c7809a23c40638d5701be352c0838d5b0192351a065c04b252503260268d510e8a1a6433c86bb129a249400280cb0a9a34e469580c9093d041e0268d511aae1a646a58745020e351c2a6939f1a56253449292c7039a047469c41cd837e07149af80451a5e02dc01c84af25c904760268d510cf60014347803b25ca116c1c4822a820f01346a88001000a0ad40398c471a71037e0268d51018e355c34c8001000a037c15a80731a724b1c33e894d26ed037e0638d5701be24044a8810681bf073400280c71aae037c0268d51023a249403f870f0cd21a640e087f30fb6350c6af93a90f8e34c42ae805d08d103260138047019107366a6804d0fe2354208ec94d020f01346a886990e864e7c6a340df809a354434c80050cea1a443478d471a72356ca0580cb8076092c69781bf124a4b1c29a845b272a08ac6a6852f05e2350a064d4031a5d031e95d8004817f22a411d407f9a8e12bc2688de1006a34aa039c04d1aa200040028299056e0ad46958d390066202a026c073000200143b986a926ae01fc69d805f059206b4455826b1a721b343448d4704460132039cd57017e01cc355807f1a76017c00280010ee61a240e281c10d8e11b413a8d43018e352c2718533280e0b24698806701b9031e00080050d121dcc35582751a8609ac69c86c708da179c1f185ed038a070463580d501b235346a3806701be451c2bb92c51ab501ce05f8d5700fe34ec00280010ee6179c1ee83e30bda07140e08d5f00e603540338d31073215fc1bb856719961c64666407380fe01cc6af8d3b0bce0f741f185ed1a620e642bf83770ace332205fcd5700fe34ec353805f000a00043b9868907ce0f74696830105b6217c27981ad08da22c4480846b0d8e1aac6af87b9192d01fe12f8000809b00ec49292c7276a193c25782990fc1000603f8001017e01346a68d4b08ee070424c8938817f000403f80bf1aa201346a6847d0382127449c40bf817e0f9c1ee80c705ee000403f804d1a9a098c71040c7818e02fc026800100fe001406481070ee21ab412c935704c6350c0658d471a72086c6968d4d1a7e070c0e28d5705aa13cc2388a43229e00940218d2e820f000403f80bf1a5a01346a68d3f1aa2041c6ab82d508fa13cc24e8c8c820f032400286b126410326000807f017e34b40268d4d1a7e001469d82cf00ae06b445889010192354423e885f273a355c6af876727850326000807f000a01346a680bf1a5a34ec02b87711a8e11c442f90251aad031e03f8001019600140048c2c817f000403f80cb000a02fc0048c2d000201fc05f804d1a9a019c69880691a761a9c2f385ed0aee012c69f8d4b08ee414c8a686511aae240c6af917d0d5e4b2c1b292c50fce356a05fc00100fe21ac065407f85b2001403f809d185a031c13280be818f01fc04e81c1266601fc04e82d9000a127c063846d061a07141f381c307ba0bdc064877f133e4f42064c0c708da001416c807f013a30b4083407f80fe031e02685e70bda031c04e80630aee032408e8df91d0212dc9ed411d809a031c04e83dd00ca0f9c03082f7023a03242f385ed00c615dc0e084b7039a01f45c041cd9bea0b3c6cd411d8bce17b4031857703822cb459a8af300fa089455c40c9818e02742f385ed009a018c2bb80051cb203241ee806507ce018417b8e5509620d52064c09d00c20f7403283e705ee51947a840c785b2013400285e70bda30b424f80c7148e019403080630aee032408384b70d521aac1b183310399041e0e281bf015e0a6499b84af000a127c186813b05d5031e00282d9185a031c08380bfa66e00140e281bf015e1bdc14c84af093e047402684b7061a02fc7268eb502771a1c188410785b24cdc00281c5037e02bc37b849f023a30b4026806500c212dc31983630619031e00282d9023a4cdc0e281bf015e1c1c363408d838226644dc89a7147e2722045c087035609f2026c00103820234063804d146624e2026c0c7011a070416c804d011604ec2af8e29020e13944f641078386071453e8a7f0049022e04680c7009a01840e0808b1b6a11e4083408b811a031c02683dd00ca0f9c03082f70382022c09dc47308f23aba045d2671659013616c80c7011a013400283e707ba30b404e806500c20bdc09d808b1cf611cc163413b80c2070441a81078abe3672045c06300ca022c1a68e1d059e2cb2045c69b0382157c23989631cba022c6ff40c7809a00040028e851aa20b640838c2d1c5a02746c2806500c2) (ReplayFast.packedGroup 6 0x36e616d91c29b6f198c32b87a89b6b2bc41828af29b5f3fdc154915e9b5746c48cb82d123d136a61d18abc9b4b166c5bf4721874a2d521fec0130e410f3637183fd0799368e310813903dd3686337865d0f5d0d8e04f86e106c5367e9f683509b370e6c22243c5832621f443f88d1110a0dec1e289fc9a631e646984d998b2a36560978a7f058d364620290d891e310744784d7f8d261eaa306c60d03c134be6978d7f0ce53636033815e8d231a4411a48f7845e23da0edc0a9021a076a53cc00b14f1362e0cf81f69b0b002c00480d49aff159400f80d29af709f413d80850d8d31b620e8c6c8c630fe42fd86309ae70efc8684d6d8c2204346b64387850e0e1a6b7c3b92535212e316884a9553107c5544d6d815607726b3cc1912b912a62f184a89acb03e42fe4d5f9abe23aa478c89311aa23c26b1c3bf2489357e44988d50f7623c2434c28707ee21a26adc40526811c0638080ac91e30cbc1cf88f09aaf124c9fe4d558cc64e126a8c3bf0891352e46583509a8f002c00d812481cf507ca288124812314fca208413100206fc2159349251e507c22383b301ce0c7419180909a87109c1d984449a7f10441f6414984820edc0a44d3b84620b0a69cc2bf0d9a1a443854d3187f2312c0dc4d2f803a005c0694d2d8036005406b4d2b873e0dea421c595108534a694b849e9a4f0cec1c84d25862e0904216928c9a4714ac3c64d21883e2aa43e08131267d0df620f92ef06f9347600d800d016133b600d80b0839b10440e64aa98c3e2aa2625c0fd189533ae191842b0806111a50fc581143d334e097819291c71e0c3e4928511c512c62268c17096133363c187c89993182c4094c97885248f243cc0fd0f320d421b1d21b10f20d8a646c78328961f2263cc24b07c20baa53eca7d110d31d619483b308910e1e20d871b0c3e1efa17bc38705ed06e61fc85fb01fa06e2375c41d0dd531b609c862106f641440f54c5586424cb2626c68b0f55312e94b83508ff318041ff87f903a5311e00e800f016131163f88fc8985f10a419092a6922b306448a80b2985b002409045b585fa16d417c4c19802600240594c17803e00440574bf18c4e10940f541ed884a07b25f3c401075e11125edd2b7248d2f0e21493a697830a4405393bc80d701ac17d4b818d221c3255dc24505f52aa63e0881a85d30ba49a741578cc21c320a9c15702a6009253cc00901ad1bde53c881d0ded2a963c192890f512a2e2908558951314a42f8437386e621a253fc89314fb22040c9436186c229f497187a894fb0d74349836094f333ac4148d1c949b0a1c51c497d81e2507a2c4c6210b1225f2523c62324b526264c4881a812302441f64a4190f20aaa51fc06702b928ee35692b885bf108c38d82de94731c7440b4a378f7a146c2c381390ad128ce35987c88ff322343fc4a1f8256064a50ac91f0a81282e04b8726859b1ef428d8621059927fe145831705810eb61d6819693fb17ec4fe4359a83e0d64a2049fd81ee06e24f6c06100ca0bda0a6c14d228d26ce1dc90d0934f1994335872e932f0f64222498187fe49aa4bec51b05991fe64be87f881ff03fc15f497783ee019c92b496fa22640dc16d911e92c7018c0ae495d807a021a4adc6ab0f91256646888829273018c0b14923923e21fa48ac00d02c5243e191924e91ef02a415f48f38b1249b2478c12d06f523ae31392dc91c7091417c48db845a0c9416148c58dfa112a454c1a303ed228626091d0851f201414783ec9083051c46240d181a2210243cc8b9111121ae92b808f0e4d218e084811700491c1e362831f0e0d217e00f80d4909705640fb44a989521c9a421c1310325170e1f083d307ce170a420c0cf004920d60fb927702c5205e3d1842125511ffe12180d105f51ff6923939903c1170e93f85c307d91f3636287788f4b078492380430f9d1e06362877c8eff08b413f474592b2228a393c1f724ae019c06b47218036058a188c60d06211c1e1208085050502b620780ad05891bde4188cec87c7102c1f146eb827218840f54675863e17bc3bc46538516492a320c40b248d18ce11682848bdf1cac3968672836f11cc0db45d58d3a35922e5c1bf28a50bfe2e582fe8b7701444fe454d88fe2a2229ac5f3244914ce34d916a89cf014498e42d986360b620f4c62103d112c63079446893f0fe44504499807644121bfc03926f103ae075837e837b015c72340e3837a038a246c7fd0f0111961fd836283a70ffc0e943eb80764ed20d6c05f035907c603181f087c7183443142978ae60a5a1ccc05d26e50d4e215935a83bf10140ef41c58d220712073c35301cd0e26203936486c717fca2b43558bfe23aca2b433f8c5616e4322433183c251440594311a48e07840478112861b091c030827e85e317e407b83ff03710bae120934e85cb103c84a42d9848a1cb494642cda5b607aa163c621025e07aa125c42d0599089625185f70ba905260a4842f071d088e92b855e83a718040e941cd8e12112a0e2c045057a08d20dbc02f0cf61a6c0db807710b2215c49292f508b6161c22e41b78d3600bc33d85a10b2a4e5c22d411d8d961c9a083c7fd0ffe2102073c0e7067d037e02893a0819724949639056819300ec343845a818f018c072819902c501fe0e181c5036d01ce347937a809b07ec1018ae8809701346a88001000a))) (q (ReplayFast.packedGroup 6 0x114466d408b9ff23f2c21e806127fa3ec47f7805f0d4e022c020826d25aa40142248fbb0202117c62d408b9fde01847f0808b00164134327402783aa142c05a802701c211cc78b40e183aa142c05a80270a1a041c070855f1e19038601381d50a1602d407087671e3a19dc39d8f07042a3c44286835316d22c5421c82a31e2a0954787410783aa142c05a8767004e3c7433b850d0e76041c1118f1105e62cb2111c05f017d041e0ea850b016a1d9c0138f1d01c2143458a8b7b060a1b8a013c50b016a0754070876b0ece1dbc286873b0c5e041c1118c71004e13a47f8900f00be19ec05f82c901b218ac275863f06c113a633b80b5004e18bc27484eb0fe23fb2275c69d0d76252c4a7889b0e6a018405a904f035a002c164808701b205a40f28877188913a633b80b5004e31c427b863d0c7e13a41b0c06127fa1a6c02f86bb017e252c16492f5209e0364720800b0036025c2ae808701164b5413685b903ee0f641e783df253e0d842f882350cb614b2274c0b509d23f5413687f31fd1009e275802708e63faa013c02709e1223696a804104f9009e33b806108e6223445592c70fe640040d5826d010e3f6c01388c185464bc2446c69d00c206b416480d70016021c96a81ab1f72459480044f188e611f480544eb88e6403a111c1070a1602d40ea80e10ece1cec11184eb08e63fac7e2843d00a913ae2398f9e8447142c05a822289d319f47f882a30d36454401b42238e76088c7f88fa3042a19ec807421580ae0852111c50b0a1a088c7368f98844719dc285850d0e76016410a8e6d1f81085616780be820f143428580b503aa03843b3876f0e760a2412b888d020e3f8c7368fbe820f1a6c05a84f7042a19f435d894d1296249496392f5020e00dc1518d891f4601649d2846909d613c4111803b08b64f4c1f5422384461fc480b403798be3054630822725e2193c25185ff07f200dc27484c4911b1fc4239822320151bb61518fde862b0bd43274223a01e19dc111802700823f6c7e282a3087a4bc417ac8c10629088e03280870356095c2248fdb1f8a0a8c21e8b1281c31dbc78986ed0ede143439d87671ff619dc0708fe705121ac403287f11fee18f47e1855f2506088a144c06505120bcc06c891322f1038634e86ed111a1fc47fb863d27fa3f0c7d6855f03ca24347db8e671cb205ac07082f5085e23fc2ae8567270e3ffa486cff727fa3eb402f869d1aea35c40958ff5273e1f6c494488d80c60184733888c8ddb11cc7fa41d58a1602d43b587670ede1cec4fb81d51ff23f9c7fd84810dd922363f88ff68ddb01442ea8951072e01d40178ff483ab142c05a876b0ece143427b873b1cd639dc34d8053016a2c545be8b7b15be128c1fd8a870bfe1314807890d0dda223401581d49cef143428587670ed602d4735901b1f9639b621e8e709cd7120473549f78a1a142c3b787670ed602d439d8e6d1cee39ec4fb82551fad39ee3f98ff29cef1434285876f0ece1dac05a8e6d0e7627dc73b82551fc61bb40178fda9cef12042248b691cee1bb40178439200139de21c90069cdb406c7fc8e6b1cda095480284391ce32c545bd86e396d21b8c1c48b869cdb3fe47f082a3162939ae23a900c9ccf18f40fa855f1f8526264c48bbb0dc62e4a4c4c6e10dbe2e52372c73b095e207437240bf8d3a02fa44bc62708461e8c392889713110bde1f082f69cc303dc53e89fc9cbb100c1938446949b03145264e5983ee157a72ac62b1ca310ac0fb4e4f825a4b741cf8a7e9c9b00bc33f845a9c9705d49e04e49805e1a6c9b8939e90db06f4051886d1159391e02f82d120b24c241874e4380c2021a720c6a7264938fe01d93949c7b3d940bb8f3c9c6311c47b14e2b88ea45c2714c6291df530b600a8c2c90e718041ff88729c47483c404920a9c43101c40845fd8be6185c2fe93c70c75212e215884a9c3b18240f1498193024efc0f54e1b893e4efc1634e15880e2312707c82715dd383606289349473031451c4e09884a07ba6fac4811be928de3108a368e0f0edc38341b780a606da110c05904411536016854c9b4b08046d24da3883a368a702c40526910cfe301833e9a470cf469143e787ce000436d83d505890a6e02f829a8c6b019c31a4e0380764f923dfc41f0f7d0d561fd83549b7b36e482e906f05a2417a6dccdbd1b7246426ffc3cf072530f630c861b0c2e30f26fcc6190c362c2a6d2c419058d165e2cb8da4852b0a5436c4df588ea46da6f6cdc51bd73dcc2398f849bd33d7c2398f5a86bf0f641e7835e9bcb006c00680b29bbb13047e34dd581d204826e1c2191b851b56200932c809b18bc0264337866e1b526d2cda51581218e43192468d430b4435046e78e8a1b9a6e8c2c1008a02c26e2c48108ea48226e1c21d0581169624084731ee5165e2d28597158d3046309928f011e0cc2350c6a126fd2f2e3de90f691432c9459e830516f101360268ab504122b4a026c04d03fe2aca42dcb0b04062b4226ac60f09a91e865788ad308ca2bf2024c23300911b563d091808a97152c36a483f91424782106c20d107e08345e5820918210836106885a907f080c41f4c0b89b602722c6c5a70b19223e5b7879516ed166644781ea8b1b16342cc8c0a9b6b513c56e8209157d082e6da8af8840b5114105820515a536fe16a82cf222936f616a82cf2341) (q (ReplayFast.packedGroup 6 0x352202dc3e507be0e3c01c83e90bca20042f5828300b6028435e86bf0d520be42bf81011d5a39d474a8e191e020dac1688c7f103a3202080c3e907be0be41f2838f03aa040415893cb1bed0ac61b68651198e3314111871b1c21088e63d87b9190107561f483df05f20f941c78e791cb637f475483770ace088a080c7df1a8a11d474c40a184320f941ef838f00720a0c346805b100a200c3398283014217942f5857f07ca0f7c1c781d502020ac41b784379ac211d4763436f86c20db41bb8dfc856334f423a8e5e83ab0f941ef838f07ae11b424886c503aa110c1588e571bee39d421c836f14b10ac62f285eb0afe0ac41b6836194ce1ee452e42b19d2a3864768836b0ec229820eace5b1bfa194475640a187ca0f7c1c781d51a8a396c6fe8e9d01423a620eac5e50bd615fc0ea8df71cca39d42b0836f14b9075602e85e50bd615fc0ea82b11c3107561b58a6714ba1ee46b08ec71dba028601780a0820317942f5857f07ca0f7c1c78a5b15022a143e08ead1cea0dac70c405d80ba353c23a8eb280bb11c423f8d4880b7200c4ad403984ae09b401c805b00ba075408083e507be0e3c2f285eb0aee1f2a080c69b07ca0f7c1c784731c02397c74c880310021fb43e487cb1d86195c2ae87a90202153c6ef422385a231ea102c205160a2dcc0fe8ae883ab09b402d87f30fb63ab202ec03900b6017409ec47308fa3aca02ec46d00824b5202dc03904da09a412b827107d20f7c7508e691d0e016c09e836506da3bb402e86af05f23b9416886e31d0d0176401805d0fa104f67438ea107ae0f7c400813d088238bc21b8cbf103a330209ece6900820fa41ef83e5072204f43e286af05f23b9474382d11d4211b41eb83df088238bc21b8c870b224b5476a413d90061f1c02eceb70ae611c476a405b84e2095c734826904da3a841ef83e5071e382c473836b115e23647438ea110060f5c1ef8801088238bc21b8e4b197e0d043cb8d7f1dd100e602e827100721cd41368ea104ae39a41348e8700b6382c97a805f0d4e06b49658e4120b206f41648365044615749c38ee480b7201402d916506d6416434b823906c23b9202ec03925ea1cd4136826904ae0f7c1f284e903aa0e3c09e805c85634f54703413d827a37f41588e1906da4b2a158c05f035a390482c82c90aba4e1c708413d8d3a201402d916526ea08ec82c8ea91d5a0b2424c405d84ae0f941ef826d03aa0e3c134803909d24bd41f488030bca37dc34d805d073211a473a855d0fa21abc17c813d1b4e07dc06c42158f9239d20eac69b04ae09a4136803909d21cd40ea8215268e08ec11e82c904464bd439a823d06ca4e02111c36500724bd413682231d5a36b4720939d0aba3a740d08634844700e439a92f504da09a41eb85e507be177497b8dc7088238ec21b8e410aba031c1588df1248e088c0428c1f10d607246cb4223a5ea39042ae8634842b075412b826904da00e427492f5008211a4233855d044619e410a42239cb6018c1f483d70bca0f7c2ee82f9027a39bc6d3874709c6398c2208e1f086e0364435887703c236d40438b730a1a2dd210ac25704da088a0eac05f04ae09b439b821504d200e427481d5129e230c020880507d20f7c23182c905f21abc3da8437117e0c4a231c5af0e6e0f5c1ef84410f6a01646d380d9086e056c5b8846316d916be39b83d707be11043da84370b5e2afc43bc08516d1085612b826d0e6e017c10a45af80c605a40c781811cca374c06392b7010e17941ef85dd0b5e21ac4a180b88f6b017c70f473780be396a274c7351cae39e40668dfb0fc63a543fb8e830ae6313c3e5403984da09a4138880111de13a47438e790fda3a3c34987e31d2a1fdc7418e7d254a19ec297845b0a9e00e46eb44e9929609b4134825704e20f7c1f281d51d4239a402f84e90f6a4f54328836d25ee0e4476a8e0b116206844808e410aba031c6f38ea107ae0f7c2208e2f086e06045f244e984e2095c134826d1296075473486a700be3bb4274823b11622404720855d0e6e19e635786788e6f0fa41ef82f90dc73a841eb83df088238bc21b8b2a8cf3200c3e344eb8cae1f1a274c2711dda095c734880505920b4477284998d5e1ce21b0c2c90e710d3e3f18ec685133bc48bf8eba83ab20140ea869b05120b241a783611cbe08549cf86af117d0d8640181ad11622404720855d0a0a1f8c46f8ec6869f1a6c2828e9885131a6c3f98e99273e1cec06d42239cb608563f18e7483ab07543f98ea883ab45fc3f98e98834b0b441a7413da5ea1cd49a3813d1cdd041e75b84751aa5038633d86791d85022e35381bd0e6e193a01bc4071025009e39d850b0ede1d9c3b580b503aa009c78d80371f42022c05a901b1ff23f8415180e1200a10e418a900c81c303841308fee81c33fe435381bd11564b1c327900c81173fe439d82571fde3e84045826d2009022e16786a700b226b201bc76b004e142c05a850d03aa3c6c3b78ff90ece406c27b8289201a19fc0459015006e0a8c7f0826d0fea401201bc471016a3fbc03080e11fc200ec01b8499113e09f4297853720aa413c7d88fbb0016069405c40e19ff209b480284390892315a045c50d0a1640347fc901b1f9610f47388ff91f9610f403093fd1f623fbc353808b05463f84020826d010e4b5480284490b723eec080845f19be) (ReplayFast.packedGroup 6 0x18ac32242899bea37a2133c4bb13dd031e33f80c684a71a0446040378c0e00da11cc5e50bba191a10ac7270abd0846028933a83ab1ac439c40e19526207454a405980b213949d240c7806a0852050c3650aba031a015c0530056061403b4071938a1b744d8405b9a6e11d4713404d8902028201cc04d19422b2a014cdb515962dcc1038ae8800700a401c800304b2354c12a87f31a8900a60018259007200a4083800304b200a4402880300b61a5c351869f1dda3b943e482410e71016e001825904aa00a4750805300e21a4c7748eb70fb21fbc0178eed1daa016c2ae857308ba4e6c70540718006096412a80291d42014c40185e50bd63adc01780711dd21f64776805b0aba1174481886100ee25a42b981791c1501c6017800304b209547508805100620046bf87a9045a0d6c2978de7030a01dc42c89251c9a115c77084af0e2500a6240869b00a6000c12a8253005239e4a168e9880531f940018253005206dc0388edb01c205e470987e31e0a15cc02d40e19d1e1204029875d1c9101c6029800310062004349807106b603840808859124a1ea429781a481c306dc0c281791bc6372c14b87e31be101c640188011afd00a63f28ec3005205a40c8818502f23acc6ef8e010a9e4b02014c4810d364bfc22e855d000612040148e01069e200c359838d0fa100a62ae8803073200a4763405b900600a635987c68007000c014805b04221f94739405b8072016c01480710fca3572038c2110005016e0018211005201c439a894b0902000c13381d500b622c41cb8051283a1a74402880101c21aec39d82390faa364c1598ef4847300a403887351296120434e86bb0e760144001826703aa23e402d88b1072e50744808e410aba08e416b87cb0d5e0ec414481c51b1d0b5e40288010062365c159c2bd170108e6402872f06de3c020d2c67b09164b22038c0290902000c4018801034a000c133802903aa08e44a8839700e201440018267005207544a88397283a252c82c934701be0b246d98d7d011e0acc9ba938f1c010ace75f880509323b1a11cc0e100a2416434e823d06ca037c16486bb0e760acc3ea82d7005e037c18493f510b2249411c92c885af200c76392851d7d0ace06d8efe847320043cc8795104a33c41dc8cb68423200c40081a483ab200c40087e51d1e06961ab8d7e80b71d4c2ea4029800609bc01c8d531d6e00bc02d80291cd20694458839727e9069602881a51dda1a9411e81d5120621849fa41d58f7a39020d2c80510061abc942873906ca0b2411c405b8052000c13780391aa639a4028826700b63a1a038c02f27e9016e772905911620e5c17180748053000c1378039020d000e02d81d5000639a401c810706de0692001c44103aa016c734805100720a0c03880030d2e199432b81a50d5e08443e58365047a22c41cb82b31b0e00a401c810700e90ace7728039008a0acc11a84371b76041c16b4437856601141eb85dd0432019c047886326a908462ae85731daa064410882e3805e3ada0d2c1d500b601c43ef8eec80b701c401c83df07ca09ac02d86bd0d561afc1c881a507ae0f7c22182e3198e209466242e390020e8c81041a58fbe10da02dc2190d1a09ac2208071000600e440288030ce60b8c23a84630fbe0fa41ef8e951cea016c36289a705f23c0416881a514921c64522405b9002016a231c2e308ea200c40087c70f9215742b9815106ca118c732819113ca20744f04463a71a3902171c8031cbe1a9c3ef8ec70f8e1f242ae857306ca017496582e308b911060ea8071000600e46a9826b088234f4353805f1a820fa41ef83e50d7a1aac35483911ac20be46ac92f706da0b444588c7d04463204480855d0e3211aa220cd3d10061f7c6b0836f00ba15cc3e3436f8d4e017c40187c720ee1f22158c0e5033a058a0eac7f300e33a6472d803900e20a0c750867b0072351423a86a7005e0144a0b873b03aa1d3c75240718072351423a8e5b07d20f7c10c826b0d1a39e403886bd0d7e1aa417c8ea905a206946498719191d01c673c8e5b100a0fa440183df0ce601c417c8ea905a206945248a3d0e321b1452240719002269c362805b95062074542400380720f7c1f2838f00b609ac0018d451cb63a846fe869d00e23ab42408e9906de200c9cf873b03aa4a141588ea486df1a74028894b12a21cd497a8397259611a4098810080e300e40018d451cb601446fe805b04d63a849ba88b1072e01c424087d51d564d7c6ed802b27d501c602d826b00063a8472d8dfd26ea22ac49280391a8a0ad41598ea51af201c474c42b18e7a3aa2038c0290cee01c210ac4c108b1000e3ef800283ab201440082b51701040624594208007016c13583e507be0e3c01c81d502020a7440180030f923582001c2b100060852158c8030f923862001c36b02f2239c40188af116221ec1cb800300ee157401787d11d8d0856401821483ab00e414e805b04d60f941ef838f0d2e07547348d3d1bee39d424082b110ae4bd49c042b182f2255a0eac03900b609ac0ea86af1dda358470c8481019a05e4a0888b083ab00e414e805b04d60f941ef838f0d6a07541b58d331c161f2c24086570d2e200c400855d08d223ec49287ed1c261ea42978e010cf64b220eac69704d608f445889010f96157401c8469020304042408106820300e46a980a188e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x482402e826104ba095c8f291bf230610e4233831485db11cc02e820f0d3604f483282ed067e4664130868c867f1cec19f91b5059e4eac0de433f8ede0c9418f920d05b62882176c47300ba083c09e90650146482c1769171054646d412e876f063e466490682f389e60dba176c26d0d19083e09e80a305da11cc832920b0cd61994397820f24190bb609e80a320da48ac4d3922d041f13cc39f8a90827b04f410782ed134e48b2176c20f014648ac39f813d13810ace31585f0841f006400f80d708e604f410789a72419083e16480a308e6482c34d813d002211b400c805d010e007c39e86cb041e466402f823b115a2584394845f01aa2a7c2189448841f482c130825d04ae09048e991b522e229841518a3113fe100c2048a75073a294a09ec01108da006402e80870146007c06a80d708620c7c09e84730ef20c7c17687f30fca1f6c8e9920f24220edc471413d803e006406b813d0d3e1a9c91682f3233904f6051922b003e006402e813d01ae0c7c8df92090592035439d801108da021c10782f3233a017c11d88ab115a4b1c46182b32306119c32742b38cba004413691e508720c3c14c82a5046a405484c8c16841f4824915867f237e0b2421884af002211b400c805d010e1974916820f08c20acc12b919d251a08ec11a88ab213215bc9aa893320290ace915867f2306119c231864e841f48ac365820f0e5246744af82570ade119c374420f8d3e11aa09ec0a300ba0acc1ab813d04e609a4107868d2411083e2399015230648ac154835a827b04f4008846d0032017404384b70cba19bc00f850f01aa035c218862b067e49d46c58607041e11cc3d4839886af028c159801108da006402e80870cba19bc00f83250586236c136850f01aa25e419f87b1041e11cc1cc40a380ba11b400c8011003e028c26880870cee145c059873b0eea1d9c14c82bd0dfe0acc1ab44cf94d6114453744578bae491a159c05d003e121423680190566143a1abc05d06ae11cc33c4357a41246fc916918320da193c16a808b114646744618261061e10e48f240a380ba0d5c051873b0eea1dc43b39015237e48b4278820fa37e18d48f240a386ae083c26784af0db6194402e846d00321134227801f0d2617c422b89a7245a406413b827104ca470c8c380a320de03543158514814700cc15080a310de2294978864f0c9a21b48cc4457889a083c267844f0db6194402e83570d2617c422b846d0baa1452349c66b0cba20041eb83e900063b543868277057d17562f285d488af01749048277236a1d2c4e04357841e11cc1ab91b50eea269c906874313810d5e239866b0cca0d5c22b872f2419115e3a389c086af11cc02e846d0032004437e8679010d083e02e846d0cd6197433b85170e761dd43b38357237e4054904922d09e2479421c84570e260a64723919d04ae460c17a820e88af1a7c39d801108da006402e80870dfe1a4c150918304ae467402f84568d27358c51144f184da09848c1919d0542017c49d435780ba11cc27891b5241a1a34136826122e24664150805f06ad1a363f991d28cf3197433787f30fca474c92e920e827b04f476a46778ee2145a328c05d096e09dc00042d39146081c169451793a6145a31ac439089226aa2d7c44914e915468de846f2369119e8c182a324550dd6150901686b713045144349869247fc239921c869311e4237920880bb0d6c02e82e306ea119c39d87770ed618d41a4865104de09642d7843908ea014c8cc86a12419115e168937e8693017423a805d05c6115c13185af06920dd423387770c6a10e401687710e760d6c905868105460bd4115445780ba00b41ba82e308ce1ddc31a876b0ee20d6c23a80532332482c22b920c86930d041ba805d05c6119c3bb86350ee20d6c21c834b069211d432e866f241e42bc90587af0aa21eac15193b3253e1044511446780ba119c171465186b638ac02e463586b6017423a91b48b5f0d6c02e847523a5115e34082a31a1a41621adc47f00b90b8e23f8dc480bb017417185a30b521fd44ed8e31077e29cc4148aaa85c7115c403835b0e760dd432e8011003e3dcc6f587710eee1dac29f8f871eba3e2436585af1ea6096486a8f55118a0b8c4aa893301623c622d7c67f00760a8c37388c08b4b11c423e8f7488af017422b8aa7103a2aaa274c45f14d9115e417882715610dd622b85ae86b711b4332865d06b616943638f8486b711c432e866508da3dcc23e86c71ee9017602e847108fe11f47ba846d0cba1994363805d08fe11c422b8f4508fa3dd43b887771eb610f44d5838900e3271440e89c880bb017427485af0ca23714335865d0046004400f84750c6a180c30286070c1202c480589c5132a26c41ba809f024e26741ad89c10e1601c4905435b8ee21ddc711835b058518d6226844f0be218a431a46519ee6017427485d58baa18d64dc845f136917562be8629136e49d42288605136116be2d78f7308de3df22d7c47b08ea47fa274d3ad1a9911ae02f82d11fba4162234c0f72115119e23686650cba1b1a22bc47f08ad118e3a286e888af11c423b8f70888710c40fb4441897a44ca21bcd6b24e90e668e987e9241d0dbe16d8a4286af1d1c49d43098cae1984387404f809e0c221a7c73525ea2fdc11e4309805a05e403b42e38e6a434a16bc405246d0ace3049333052f) (ReplayFast.packedGroup 6 0x23402d85b30099023604581ab24890136176808b01c2199433787c7061e118c31e850d0046006402692750382059c046404d803e0f7c1eb804d246e0852187c2ed0116038431e82b7003e004428580b10dce143427b8019010e016c187844c80b710dc02d8466861f0d5c0e089af009a49d2070c0e10c8e18a417693fb0116199432e8023003219bc18785b90b7a1f1c3d4846302ce041c1a48ab1143a2a8c54e8a670f2a5012231c3b524890d2640e8aa108be2a0a187c6470c524fec15b830f0691113e1ab8994861f4fec187444d8e52281a1a4c0230032057c371834909ca138c816844d20850d26011801902be0d24814903d089b118c1abc99103f626621a4c0230032057c37184f321e244f40f38998809b0f7c1eb804d088e09d4222405b80b619e493a42b78cd6197420292470a2a0d5c15b83490e150ade22682cb01161974337803727ae112415b935f1382113c39b89c8889f12dc31480230566006432e808b0cde00dc9eb924d084e059c37186650fa24ae4224863d089e09dc083923f0eb6489a227c6650cde1f443718281128a041c23691fb235243f47cb86a709cd1136045866b0cba19bc2148793249a1c349eb803686af101464b8357071214544e089c90032007c06b83530e6e1ccc226873d1341113604586e3089a113c6e0863d0eaa41aa39ec0c513311cce40f8a9286af0e2428a81bf0032007c4e4873301ae27041ab87378e361c64521435781161b8c778881f24ea2a4c31e83568e67101464b43578dc60d5c38c87251489145628a80708e5f0f5c22346e38dc601c2373c3270dcd1ca640e8a028dc7269c371866b0cca101c91b87388dc71b8c4d546e9a6c223ca373c019013a49d41eb83e900060afa372c43b087a46ba371c82913910bfe28d80f705fe238221bc08b1f8e18fc31e8d69086d133e2678a688d9710049a046b39076209c53b46b187723682352c4bb09723f32351ca01142e07ec4ee446ba882153ca0f436f86de11ac4f446978b660a7c3e54633864618ca1b0d12d1bba44ea083c3610f761ef4551404d809a041a1b1c3fb06c5183e097902a89af19ac32e844d182e135c26c860f0e191a4e0c290828d1b12047b843ad93fa03dc1d646799ca634d233bc6fd0a7d19461c284488c9b03d40c945158a2a4a3a31ac5fb0bcf1e6493745a38c26104c29f88c50b45175620886ff102116be208894889630734258411d8c1e04722d1c6ff066115d60dc8f3b0a8115be14380c5102d154630585178dfe4eca28ac011003e3854059850f8dfe14fa0f1c41303c513c623a8f4a89d30cbc1d087bd18d912de40081bf0c2649d2235c36f1426081c4e8446793ea29ec04f8a2488c727344fd812f13d111864148a06873b20a44188ab0823b1134a1e408b811604741ccc50d0c910dbe1b789d703f627ca1b7c20103fa27321adc5e70c890ace3038801089a113c1594357a446139483a4349a4921c3219fc6290ae90ace0e082b285db271441689c0823b270441289c8814718a42bb408b935e017600c801108da017404380a300ba022c13b82ed0891022e04580a3077e1fd408e42f388561e1a051c0a301160bcc051808b067e180c2ce8a6e867f028c32283158c5213a4538430f8032217a179c5a314e50bb613c805c845308a421d843d235908a689184392231028e045805d014609cc13c847108fa46dc21e9130844f18ac09ec6090c89028e045805d0146047413b8471235a10f4891411d88e211f48ea40a3887210ec051847108fa44c2051c27708e24462045c05d01160d2413b82790aa2028c21c89ab00ba022c1a4827704f21122051d1d308de4772045c05d0146022c138826504f208a408e91d3232e479c8b4820f00be227c39a905905da47a208ec22900ba022c13c827104ee028c008801f044e017c353813d230a45c43ab867f087216bc3b5918705a241643658e47115622b414c82a50ade25847ef811d0dca02ca176c76b134d04f61148439044e017c09e808b014611b4332865d0cde1f7c363873b0ed60bb490592330d0e00ec82c8e4711560a6415092c7202e08ac60b83410a7e3132176c08b0cba199423686c70ed61cec113822900ba09c4051866f0546391c91c833f113e1cd4179422784520174045826504e209dc051846d0cca197400c801f233245548cf82a3041e1d5c21c88a311860c3c16486c70ed636e406b905c827b0174045827904ca04f48cb87e9234504f6114805d011609e413282770146017c35382271156416418a813d0ed648e497b91e8844f09e413892c7044e45a43f49188844f0bb41ab86850546083c113834b23a50d5e9058e3f23cd0cfe9069187041e48ca18ac6650cde0bce96583650f910bb6907820f246908a602e808b04f2099413b91b12322017c114889f0e6a4b2c97b8365238e0bb43f491c485db1994666422980ba022c13b91b504e2457c01d80a3238219fc13c91b108da197400c80110cde193c09a8229272a08ac14c90a11fee47141a08087182e14fc08887b0841f0a8c327413d8cd6199482c823b059204f497b87331b5504f633586650e6648e2045c2ed0146083c39d813d20da0c548ce805d011646fc3b7831f05e648b2045c6a72456482439d82cf037a22b4461808b08ce09b49d791e481171a9c0de88ad11860b3c045830f230610e413691e4862b)) (q (ReplayFast.packedGroup 6 0x8400e8a091432283c50d8a11141a0a1c19783f701a605744e7839f026e1eec16388c906a203c407a941f13cd0b1e3fd897f11a223741bc85d10d6104de215842714220e7c50d87fb065e105433386710f921eec748912121c223740b5863881a70efc333865f04360864397401d938e02bc21389a50ce202bc21386670f9206ec31387370852005c00e842b01a61fec20a84330436268c4cd87bb07420cbc434898311a6209440d837b06f21c5c09b86a1058d1cde0578429133d1cbe9228d7a8cdf1c9406292528897209c52f42a98b3602bc3c78037079e0aa4409860b104e295c3cc8a9a85531e3c528879919922a5a10fc79714ae1eec52540b78f76298a057c72f001e087400b821f003a02bc203869f07da000404e86db089602da057c65f0ce21cf44cd866f080210143d5800f043200740578809138502be05782a88cdf087410f873707d90aa633782a9054a458a337cfe505463ff2335c66f0f2e19aa39ec00124fe1014200873d0891120e241918a8e7b197c00780210ce2086400e80af1326268c4cd83bf2662263c3d5859b01ea3ecc84f82a121451cde0078017003a06fc057809c8b37270c3cb89a2889f166c22747298e522752399c7750c911ca607e89ca83070604794416582ca060c0c6818f1e5905960b28f6503023cca0b2c16502fe429a386c70d0e5205cc0bf90828e531c34799816b1e7d1c360c1818d02ee3ca2385c18b02e6438a07fc403001e087410c801d064e03fc6e1470981ea27e2378c7c10cc91b9e3c783508dc703dc07c89f08dbb1b7423a847b21591b76797846f1e611ace30382968d630b4440d46a38a12192234fc1bf1002104c93f467982fa3d2233ac673221e0a8488e467385520a94881466f94aa1e6454c438f879e0e3a335c795149d19961978d2a8cbb13f45e44081810208bc13d461b97721eec5b042af93122c5c59086dd164502c600980090161016e215862b12ee39541a981c11002101c1c492a7088a0abc02d45ef82720e843de841d24c50b362c382cc815b1c2405645c38862140a2ccc68b25491626214831d249d15d62028609054e15d492345839272003496a45759caa12dc1a945158b06146c31d93c70a81140e315935b002207da273c6070c8907ae53f81ea89cb103440944e39c1a1e8a26bc5fb01fa15d2267c12f0b1112de0478043002112c692b83cf03c111a6303862b0826491c153945126b607dc047801088cf1abc94f86cd02511186145928d079e0b02227c20908d1113630d85990c750ab636780930959004600882ac886f0044425439d8022218a0a9c01102a50dbe008884081a30044068434d8022170a188c01106210b9600882e4869300443784331802217ba18ac0110ce90566008815885b70044a2641138022044a146c01105190b16008879c8253004409442b3802219ca012c0110049032e0728199007e032a05fc0512845015e16d8057017d073e0e782b319361c6464e42b38e4a1c7468d41cf9a2a325438d8d12823b00fc0318199010d03ae9f8898b1959022e29085ad0aa501fe07b81ce80e3004416282c1011e4ac202ec3ff013e2142026c2a11849012e02590c51e8605b4844404ba5da3cb40b58f3c8047004403f809c803f00349b340198f06349a008c0eb00e2006404585b9009a008c0258011003e047454e8a85069a20e42308aad12f212c405b8a3500ba2a3a08ec82900950176228809f1f89008e075808b069a012c01186b3137611841ce81fd056620a450e404d823a0062025c023066229a402e8019009626ec2d98a710b720d24332866f14ee01c43e3804d0f72200430384cf1d8a0c5493a434980460d221abc92112110d2602e8349069b0064a1486090b7201c46d091a68663006402589bb023b16f4045404d804601c4258882514e90066011834900e2008c00c85030116200430382b3139249d41b7863d009a20944e0404d8826181c00f8979023a0cc200cc08b0032007c03882b3069a18f406a804d13690d36038860710021b8c00c92751c664a444da84f31b390136371804c86931acc4dd42b781760ada187c8a926910bb6214831925190b1e831919505b6473215bcdbf12dd08562158e5c82cf109c72e4107865224c2011c02301d7012c4dd40e187f627f2046c425058d016e07583ec809b013489e84f32079013637184e309ca410a025c8271391008e011860700e1008e011808b00b618a4371804b009a00dc15982b70cca197433787c701c2041c10a808d077e1ac435185b70d8e059a046c04b009a0e2415b808d08910856011804d05660adc92283bf089d059e0b3875b0e86489a0b3d2210e9248fa070c04d01bb101c6a1402380b618a4025804d056603741d986650cde1f1c3718107227e4524011874909c630bc54840dd80b618a402684070566199433784450852109c3e881070047008c00c81670cca4ae400f80dd0dc643348a49047145a445a046c66b0cba491419184d70e1d016e323804b809a0e2436d8037080e0acc40082b701161b8c32e866f0c7a49d41ee8001088a09d49eb804b1c6638946e6834d1c5a1a7c3a193b70a5e1ac2025c08b0046006402585bd0b62124c0af83571b922732025c00104ea0064008855f009606ac043404b80962a34a09404d856e022c008801f05da038427b850d0c7a142c05886e7061e) (q (ReplayFast.packedGroup 6 0x1d0c8a240cda27e0326249873e818f30649a140c1895e00448a287e50eba1d3c3a1914b018e4482019c011228a44dc0198f4f005e03044928de1095e069429792c70d36033489081b7228603249cf80df227e1f943a787432296031e01891490d1e031c03d40df805e13f498240cd8022451434d913700663d3c0608925034a14bc0db91430a0a032634d80531296254497a839708ba04042ae81690b81031e89b8299056a193c888405180a208ea060c859226e00cc7a780bf805e289a044c011047a4512027d1370022451434d8504806700cc88b8011228a09840de403584ba445a019c04f006200448a291370cf600cc8888269224224648a48077227e1d9c34e8511095e13447e980350eba462a03bc011228a1a7489b867b0a661d7c4a58d7704ce3f4a027c0332222010410c8011228a1a7489b867b009e1aec4a6894b124a1cd40638fd304d209b4890912b268e033482390cd096e4b54849823f2285013e0199111002245143a982692241011e89b803b0022451434e867b11f6240449292c712a23784064880b04564e7c257852f05321b841a087990e7600c49c8914a806702848909137007600448a2867b04e644ac01988fb12064b1c8be822b07424b2a019ce410aba00448a2805f274a028489091370e7a450c139912b00761a7401988ab0e6a24944a58de1281e4e7c257913f0e761442019c011228a4b2c0668365219a00ae0d08582802300447a7802b03ae445a008c011225600cc1379110806700ac88b80112256028413a9120802300ac88b8051226e00bc71b8e390066444406f8011115622c44928397120216ec03b914302d206140bc9093219a0394128914b1c824574341861d08b24b2425185f70a621ba2008c02b222e014489b802f261e00ac88b8051226e00bc981802b222e4b2c1b381ad0592239c01991111c82457400880310a2645242a480be802318740289137005e085c71b8e390cfe393422c851b0bee128c008890510b221342dd85688023128c30e90cd043244dc71b8e390a36114c2fb8905109a15a41bf9093009e011c42280890182004482340338056445c89b802f1c6e38e434380df0066216442b8925258e1cd497a83eb0192193c11585f706860d1c0d692cb1c82457414383690a3618742518538809f147c0718224806700ac88b8051226e037c8bd402ba26e09947a784750056424c89b825922221a1c1328f4f005e098c895825f2242086c02980331fa6013c42c8925258e0fac129864f026a12bc0188299227e4cbc99a9148809f44dc0179243009e0a6a09ad13704b24444343825f224209947a7805300663f4c01782530c9e00c414c84d1265e1d148a4896d208d00ae89b82651e9e098c8958259222204d4452839708ea00aa0ebc27704e244840509110805b1a14016854d0696075a14dd0cd096e411a11ec69d0477096c88b4211a28609b439b41bd8fe644aa05fc26b2241028605080bf1e9e037e23a9136817f028423680df0d4e017c89b803b0d0e11bc238913f228609e489580bf11564b1c8b782530c9e4e547e980310532452c3b884d10612251205fc23b037a45941649047219a01849e692d4814344dc06f80bf1e9e08f489f84950eae028413c912a817f037c353805f005a02fc89f829b1fa600cc10886810e8e0b240188513229102fe01680df0d4e017c8299149017e1aa442c8857258e1cd4129823b00620b249e2429b805a037c89b86870536215c44f88ef2486094c97883eb208e00c414c84af0e890a6e353805f0e6a416411d914905921dac06d40dfa28a19f414d89190d4e38dc71c80df11ca314444f88a50e6a4bd447a934722ba390430e913713de032425f84b30cba146c45a429b8536451206fd14501be0a6e239913681bf3f4c33e86a700be38dc71c875b1e9e00b43b7873511da037c82382c9011e035c03390cd069e0a6c03b476f805a28ba3adc67d0d4e455c133c73522b64d1c823423d91fa411c11e8fd3007a456c44f88ef1c0644da11ec267226d02860509093026a453c44f88a522864bd447a8e410192157429781a10b810286353805f019622ac47d823d014239023abc279219a08dc880912a8e8f02fc98d85488e8b1dc43e7871128a202d239fc7f122851cf613987378fee44aa265c0930996454a397c31b24f91ca63458689101d1c26006800902c51c06853816d1ec90b3620e82cc80ff17ec03f405d8bfe017231ac0fd0c691b8e23f85a485ef0f6417b469f860e2932234c69f08d11ac6301808a80b311e402c44cd8c4e38221a6c3db06990ab626682ac8ceb25dc41a438787ee0e1a339c3fd1229102e30f87be873b102c1ce4639883a357a2e8c3a51085072e2118a46806700cc0e543e9884e36421a6c3e90699135e21392a688970a2c380439f887e10441cf42d1900234fa15bc2b712de410c1689034887f26fc41289c6873f1bfc6e1437b8ece1dd417d435b8bbe0d6a1bcc51b09ad0dde33a8fcd0ce63efc1518fc286db0c1421f42cd82720b321a8c5a11cc10b1e333865f0436003c00b8219010e1b1c13f42a985521ca44ec42a98dc61c2452741e38c26078a00ec01d026f0ee422440d3903a112c01b8a62803b271c40e801c815f199c32f86710f921eac8e7821b2326005c010837706da437c8d983bf02b9007615480af0852109c2158415002e) (ReplayFast.packedGroup 6 0x80c56644d3972e13ec5d144d1907620bc41b8b770a1e2dd2262c4fb16d9130e2618bbf10662ef2261c82110562eea25fcceb18b112de4138c228967383c1048483904e2b42234c01500120492233c31f04951176a2093910a7d116e12083b71a4d11660ce93d888af506c324444b886211a2220c82719d110fe0548024886f1c1437a8052881b10b492c43eb9a361eec66543e9865e0e84698403b8282040c01d43a38cb64c9a1cfc0b126650e761e7886a872f1144262437f802e16f428841db881e076a1b7c8490ca90da664e87bb04450d9e1d290e486c3200c96641598c1205621abccc31a0501de03b8360869f0c8c1f4434b8c02127a1a4c31b08950c5620d866485cb03445e042df877218ca155cbb305560d2c18a805b05bd0aae1a4833105560c9c5d7882517650aae58e834b080e0aac581833106060a7c5af8bb3104a1eec5d78c2f166a2e6c14380c503950aae5d982e516060aac564820116e20ca4198c33106932dc44148bb2866311241df833106922ec41a7844906b22d2c953842716be0cbc2148b35176604ec581842503761fec564812d0f76199441288d3175e21a41a18b1c869f0cc41558ae70696016c2248b0303f60efc564434b97620d2640e8bb2868f507c007928e844b038c11243438c26145a173c62506850aae1988bb3103a2ec4155897905cb20945d742ab97662c7415582df90522dc2155cbb3103a2ec419884070712016c36d8b03084a189c4128baf1c2a2e3c16f8ae707f6027c2328883111249544bf88b903da0b9c14382ab06060b5449882e510350b7e5d98825175e20745d8833100b62c0c20382d705be2e6c59a84270e4a111c181856e86871c7406287a3257a1972198cbb3062b209c5d643118c3213ec187c4a30f4603143928934861323c496e42df96be0b7c5d9405b8c5610ac203805b061e139a17ac6050a164fea173cc2f16690b963dd8b5e815b0a2c18b80ac85bf1f2c03a42db8c1602bc40742c781ea0ea493940ab814e02ac01242c58c5a0bcc215928f283e003c0fb41f3886203440f942b581924c32159c0f50db90aa62138be680af18a402b42a18c0a19120acc40f1116029492380a902b10a6e26183570a79099e48e853c84a7181c32341a3880e181c2158e550c56111432281a30b62016a128d3bb098900be286802e847b181495a423b88024c8a118c5430b921512115c6f710761bdc417882719e1089614583d106720b0439780450049087e24f89590cc90876379805281130e8c1d283a117c101de03b80888437010c676812084330c5c12542178c56044c0fb4211882630420ebc025023e0494052860c837b103c0f041b7a1ca158487140fd836e06f45e280fd17e906f607a80f9184d06de60d8be301ee32aa0d6c03d00c24ce405f895c801f003c25b41a5801e119a0acc00f0b85054e00785028277003c2ba4071801e01c209ac00f086d04a6007839c8227003c0a94101801e0dba068c00f01a103fe007831081c7003c1a440df801e0cc2069c00f0629033600781588197003c16d40c9801e044a05fc00f05c902be00782c480b3003c0944053801e0aca012c00f0049014615082f4809f2dac57081fd15f90086392856e802f18aca1a400f801e005c028401d8c12190a00bc0530cbe19c400e839f01920efc1d983b90f56356c3c9804f002e00840ae86710cbe014c33686671a5e1eac10d899f0b3602bc05f805913be20744f14059938e04b402c40bfa05e0b3c86d4059903a2862027c0d314c9003e007805100a600742018dc30db602fc04d839f0cce19c44988449077201643e48011009e087c3fc404f903a2812007c053009e003c1cf801d1351003e02780530cbe003c10e8017004219c410c89a9003a02fc20180ff05320b0462384d3095e032c1df83b307720b1c08f87ab08da03342ab8559151616dc2f081631ca200e2066c65f0ce21eac0078021023e0864154866b213e04ec85a40cb809e26a4064c0530891030630185c0817f014c10e821927c2007205bc40d0f5d028614382de81131a947e2407786c21a9422040758f76004202ccaaf0cce19c43e480b70021015e285864680a710fc19480519352013e41489c6808f08c44ff403582fa05e47a440338ef61b343be402f8b624d72008c011228a44dc2398011228a06f40198035224244dc7a7802f00a227ac0088047006a4484044913f226e21c48a24047a26e00cc7a7802f00a601d400891450d3600cc89b8f4f005e21641cb8925258e25446f080c1273d00ee22b81f6806b00cc7a79137009e25441cb80be806700cc0089145006a448401d911701424444023913f09260842023c035224200ec03b9116807700448a2869b006a448400891450eba00ec89b8011228a19ec35d918b129612bc97a8047227e12e46bb80311fa60164823909726da0af48884047a26e00448a2867b129a249422d852f12964bd4019849322861fac1bf8beb2296424c8668199019603944539110807744dc01d8257222100d689b8011228a19ec0238031019244fc3a884b9006a120c01d8269222100d600891450d3a00d2023c0330022451406682692222015c8a4825d222e011c00891450ed2016482382e701b5015e89b8269222200448a2867b0d32037c064913f1aee3f4c84b904700ae00d2064c033002203248a240df8022)))) (q (q (ReplayFast.packedGroup 6 0xd8e414836288831e7c06543f390522b421bcc0cb253d0d8e4188c0e85ff0b5440d425b95960cc41bc8acd04b61e4c303880105fe18ac1a9805b0b76191217fc2ff0881096e566844107e6181c2038389006e1a3c38786cd0da2096c4128bdd178e0d8c5ea4441904a30021f9c407192d096e09d825b05fe2f645e78bff0d3e2f4a17fc2ff104a2f4217fc82505fd096e2148447088a1e9412d830086f30de45664155851610b40aa42e39bda0b8c2d24379907220945f7436d9566027c55b4331959a20b456742ff8caa2f72101c203093d0836106849e844b172442a40f9844a307407c8c28844b03d407b8cb081230244112420d81ea0ea453e409190760242104c8e907e6105c1b6409181221412101c0f514f907fe65d845f197107a609887c111e502e646b88f2815f1c9469040918a0602e4057809118b102be057820309f502be0ff8c3d0172209c10485cf03fe11042d38503017202bc65381d1098a339ca20878f12fa1152057c5f5075202bc67380f90d02248c33d40afa88214fc37785f5015e1314097863b089a24fc2109255191607a405d8666841307fc281820d03a20aac20984fb17560b34104420d83fe140c20982ab09f62d4c2748209820e2d9a05cc0b90412383a05cc1ff0172209c155858f03fe140c317828d016a08340e885bf1b063604577858f0c2e17d432f8883110e221449089410c760bfc5d5420d95de163c30b85f5098e22144a084d30c7502e605c85030dfe14fc1068209042a12da106c1ff041a140c2d7860b0baa1e3c37f853f0662209c6118ce701ee13142c1433183fe140c2d7860b0b1a17543c786ff0a7e209c4d98b5317560de4577420d88820c9c19840b98a0616bc30586ff0a7e07fc317858d0b7e193c29a820d0b9e04bc864801f0172209c611844f19cd14d62d7860b03fe18bc2df858d104e13ec37f853f0a6a07fc097816702c2432218ac13106291a16098812f15ed1a0e1d48b408d031e646b2467f9626119456e465f88ca197c03f81d118e515a609887bd0ad119ee2c7820319a519c6a289345283d19b63de8c308cd704c409787b91861199628986650959199e18f872d157507fe62c850503fe0c8421492a70a0515d6569809f15e1075e2ba81d68ccb0a4c17c45fd848249c412540238006008a2e7c827107630da29ac2090406304a263c49f08ca314a261c3af0bf912ce25083cd8f2e0f320ffc1ff18b2140c26182c50965130e0ff882710b507fe0ff85f5044b209c5cb41ff904e2e5c41384d318b2209c28181ff098e2bbc62c82c51bf2089431d893f24aa130a263c09f08ca22244438885121624844a08ad1044a18ec2e785cd098e1b6c9d98e210c161e3c5d580f70a6907fe0ff8b248cbf074c2328c7683d704b41d281ea8cab0b9c604464d88ca027c520459797fa1144606453b8752193228acae308ca2c6222dc53b15ad0a36577809f16490266146809885a3148416841ad835a4db222ac6170a2905960b28596858f0fe41634307885a116a050c307014108ee213823a842f10bc10b403582ea00d220fc41f08a9193e0ff82aa84330a2c10c45fd86321b522f9c3b90e2914562f985148b07163c2fe445582621bc2229c1fb1c350dbe22a845306dd15965cf8b310e362e8a2a8c725165d0a56255829483c700f40f1454584da1a5226dc27d0506010404341ff98b21e4c0ff40238516008a188c00109b60f9a0ffcc59062207fc2a8850286872cf458580c5174508962d38ad083ff31641888327044a430c62c822508060c441938bf303fe140c1a1882717562d4c57783e916cd089662c89b30622316420181ff0a060d0c37f85d5044a1514a0a87390ac9130e2618b3c8a0b209c28244c397461e8c585431198b2100c191864f03fe160c18881cd0985141641b8bbc86231414433865510562e7c1888b928cbb1f0c6934655977a2e8c58582e7172d193e9a080d88c1b18342bd464b8d82014a126c26d0c960afa112d29f1022182ca254023849a089401183ec89b71b6c26d42258676093c11246438bae4e22319c5d90bae15da316c0972395186632d92888c1b149c3e446018a42183430080868c1b00fc2aa460180c63bea2e2c2e30dc63c822e1c1791e5516ee53c81348b3701a40308282826b10ac31681c103ee04d404b85708b2f1ecc7958f4303123d222c1c2f318b115d60e192c28adf02c44ae40338ef600cc39c4099804a0ce404c4565864a1f32208c3db0e4d0b4620885d90a4e204c168929e8a9b052c31685768a8b18bc2e2854489e3153423984f08a9b44c42408f448a93070c54445458246165c845807980f22b9456380f51691150e59587a316d914e66d48abe8a670eac3904531881e491a289c6d3074f025c2564089874e022428943a781120e9a28fc22d064a492a1d3c3ab074e2f7a289cbe50752327a287cce5194a1e54651428f881e06fc1f6828f05161ce2268c831161103363e287c30ac902a67bf84730d19029605280a9019910fe1458317087d078e01f81e2897f149c3c64435803614a421a443f881e23da19cc0a5087d0b4638287ae82ab0ce416840d18c5a10c492b81f702aa03420ffc4bf09a213ec0ff8e0e89f7209c58544d1897e13442878513106e13ea289c34310b6208456782031611143e6b984d08a0b20dc5834503904e20bc5df44fb960e) (ReplayFast.packedGroup 6 0x1e6c33f864d20f91a0633d8405053e077c053855d0f960d0440387150b8a1a045d58b33173219bc5ae468181b21e6c33f907c8b8b1ee42e2467f903a0d0a33dc0a7103a2de2336c091103a2ee22f3c81d1679117640e882d17790b064168b74814f0b042f380a685830b0432f80a6858319b422e80a70cee25e48c7928f283e14fc04d80f10db620a45cb8b25175650fc2fb82c08cdb024463480a68cbf20a45df464f90722eea2f3c8291679117617280a6870f20e462042e5905220e45de42dd90722ed2053c2e51ac6029a11bc091176d084e0488b36827304e43e09030814f0b941098341070e11740538b3b0682084c172838708ba029c202829f1612179c246925316c9029e6b68611281a040c94e80a7004a077c2ae8389006e4ee4a0d84570e0603642de819d0352069ca2586c7089201b418182370c9e0b74111855f01522cc427f8b388c9f209458342dd82820b744128b628bcf1c6c3928d16870f084c17285e7080a2c245dd8b3b03760a7c5b283871ae62c8a2f3cd73046111761728213080a024459b8b05053e2d843378b9c85cb084c172845d0cee2dda22ed24906160cac06c8af901b62cac5b6814120c10b961098b77231e2be421281bb0c3e2dbc5958b6b0b1e2db2127c8251865084e1098b79177e1844a0681031ada49242028e150a0a00dc9dc845705ca24dc20a844906062e8c5928b0b167a2ef422e8b6684272efc0488b79080a0a7c0ef81c72882179c39d883d131a22741a08c8d012205a4109824e8bcf14fca2081df068235cc9c8459b81222dca282c09117710b0645b89210bcd05760ae85fc849f17140084023851610b41b080df06360a2c21683610c9e093c01180e30581140e5d5882916dd10de21b89fe81d303a4092448395c6031456b43f3974e0fcc5b140918a0a31646b185030906385404844db98f2166c26d448d891a2cea32ac06302bd193e18d928c8ad30f446ff422587520892271c7b90f7a3302080c10103e913862ca856888431c3427044198c4a138a179c61f22ed070e20c842082ab070c0aa409182d2024209ac13505e510d60e184348b070f4c3b6437586ea36bc15286ec86eb46141ba91c0884310942108c8a8aaf4d4c2ab428d851a2e5a1e6caef10522b72172c3bf088907ce25183cc828315943928719167100ee6b6803b02820b94080403b886207cc0fb8103007617842c14331865e0e84198464d8f7219b231dc34d0db118d63ba853e80d7019c035428184860a02318c67f16d518be1fd8e608c474bf46c646178852493a2e1c16f0b850a4e14982fc8c1b0ec463c460ba422159c87445fd8c1a15da2fac3592489175609c8bca8a3b1a4c79f448d818a2e82199c7910a3a1edc199848c8b9f223414145c994f2390a2e2c7bd16cd0da63de8cd084471f2c00882230f7a0da226fc1fb0695106e197841b10d2137a2dfc4211df9165e1e891068b070f4407745199ed244a40bf90a889c3422c83f817b1e5507a60f484e1155113ee3578052894f002408f441f8a364d8451b4007894e001a0f4c61f03d10e3e21287b9099d0d561d5835486fb0fdc143837c83970a1c3dc81ca82630f441c740b98c3e107c3e0813101710c3e313830e844b03d40c982250405131621281390f824cfc5544225844a21f2184d2dd0612393c44887d70989134e09683a506a1131646582c6866318d4429833088bb031438e8da3117a4d62205c42d0bf90fce51b88151b450f2ea258bd686fb1c94205420984121e8a16ec627084604e43e08aa906fa261c1e582dc86db08bc093433187f221e212dc3f90c621e6462542318c2649a48c7845c805f096c56583f3005e08c42c18ad109a609461a98629100230bc30384fa8463160c2df8330805f2b0c0178ad10b06169431484d3158a30bc4bc838904a603640ec8ab9016a0db43b387251f4900be2c185a50afa18a430482cb05ae04f40178647013616042af84f704a208c217fc04312f20e2401b8de50eea24dc2244251956a2b1c56281d915721894251890705fd08c606c86c301e20b2c04d8609037e13146048c0d0686165c0dd862509460bfc2fb8db11b6609444848519124217c411882ad0f2a0e2460745bf8c52094c2d384e68b77191c2d3c5b10a21160e5618ad1103a160c02d8ace8b07169c2d285830c062b3c617840712f22b4406c80b506da0aac56281d915721ee43928fa7034a3e922d3cad1103a04ec2d282d70b062b3c0ec82d7027603641658979071211ac60c86490a1a1dc44ae85c50abd160e5618583103a2b422c1c5a515a22b3c617805b0b062b1c1558ab5158a2ae40dd84250b1f128c392858e8b4b2b444128acc8b1f17dc2c6c7fb0f72146c423881a8b07187c3118c02872f1874a1c42ff8bee128c27c839684b7096c56582ff12f214d62698ad085ff0fcc565825b05fe2b4461784d289d3207460342ff95862b4427482fe89f716ec27342ff85fe134c1948ab508564a9a17fcab709a613ec1c486db15720a1c212862715662af423283fb0f76220c326925512fe0bfc0f644fb89a613be203810689d304ec55a82cb1bca2b442748ab9158a2af43dd889689d30b2c3618043080a109c9268447075e049426384d3903a2b3a263c53f08d61cca262c13b17a112de36d84ee88ab0f4c14887fc87e70fcc55f444f8a1a1e02226cd851c85)) (q (ReplayFast.packedGroup 6 0x41f3828b1a4a008c06f836108060b640e2833b051e49e410c82c300e2004c00d80cf003201b43be850d045501b610c8071019e349421682d9062e000401181c501be0cec14783e705160d84201806d076e49e400d82c3045e047c13680130032144c120915905c613c410280cb0f061e243e189750b81032e19d85970196057c38a84be81970cec2cb918124ca057a036c2191a4a0c5c000828b24f2008c06f842d05b2071419d828f07ce0d8420182c300e2004c00d80cf00320904693865d269e0a0c0f8815f0e0e06842ab82ab00da207441480ca80db0df4036401986760904216826f0ed61b1400c865d269e057c08886490455044604882ab22b2044498985b9040a01dc66e41118446117c9fc4071862e0004161822f1a4a008c06f833b04320904088826f00e1044618b8001058608bc692802301be0cec10c8241022201c6038934e82230c5c00082c3045e10b41f3828b1a4a008c06f836108060b640e2833b051e49e410c824101220edc017826d0456113c3be80710b2e1e0c3c487c3042e4bf408f81130ab2170408841138c7e180c088c2e301fa1082038c11324f5008e37d8d3a80030c5c10c808f00e206fc20781110002011c0114111822201c2159c14d040213420a6cb79103a2dda088c34f00f90306060864680e304440388149880601f603e814c8223024469280710572102420183d10432023c18b8241267212141cf804304fe05243b586c5005e044416082fd103a329c1598cd885fb32941598cd685830b04610411185ba02440178829022203d436e942e85bb20a44188c2a8583207461140718432023c18b828b00e23744000c6db0df600040114071862e349410c82410516023c0588d1d26721214038822f11661a2413f4281851634e493e423d8b6218a411e423181be0d3417e42298b4207aa111d1d908de478a0a9c62b26b6172c0a9407f83f601fa0e2c803100a014a0d8c515171506a61e781b0833b1824320419b8dfa190a0a3c609004a30fc155410d804a0aac0868c6e820335cc080410f81222cdc5dc8b05112e2e72080c02505560404086c5b30c5204f2080c22b0122184c2d782dd0b35009601280a11786040401294290455040608780258142051c080810d05ae00940cd881d105a32d20cdccb3104a32da080c101004a2d02080c0250201040e081811190620672081c1a91949032e670845f19ad02fe38c84c4804b02840658024815716f41cc4025828e182401281110b7219142f08554804b009401d406d99e234646848d0f08a208a201dc03b103a0caa01dcb7910622efa012c1470076009405088070896507ca20897901e21e3c036882915f22d5418583f7162501b65bc83f104460c2c5b3403b804a051c050803b00fa01b40a6407d90620b02036d28f288214fca2581c5283e040ca20928f00da08c422b80ab0b7a4c2c4a281a7050101b6a20853f0d1e507c05f831700fa090c6bd839b033601b405d837f104a20a45b1905b18650dfe1bf905b070e30da1bfcb6310723302012c025103a0df64188b78804b02840a3802505230a44195c82916ed0a4632f8cf0829b0534412882919dd053667888391a3d00962168609037e104c8c7941f28a2510429f81030d1e1ebc19d836105160a4422a802508ae4c2c0a6430b865e0e846cf85ee821b1b0c081810d0852077c16b8389006e49343c99391126e115a111cbbf08962c2a01dc03b06fd07fe4148c40828f028463780cb880a4a02063c613037e510429f944b055a031a050c0cb2852028459380cb285202840a3881d16a5051e0a380cb027650a40508b5115ea2d4c9dc8b3f0cde2d1a0d4c81d194d06764148cb6828f032ca1480a1168204064148b52819702843368091014e043c5db40a781222d32050c0a1028e1164053813b03b6044464c88291909028608080a10f3614bc0a384590c12029c09d89130c56201c1a0855d0e2a088c0ed832b044e005c0ce81a927b207dc1e787a50a160c2c065843b2365040629784590c12029c09d89130c5602844038341081e040405f41478c9e157405380a108b2244c09d8147100e0d043e584e303fe076c08887150a1e339c65e8c5d19be3c0c1be41ff814e1164489813b0aba028427187cb028e18243158807068214bc3cd871503b60cac8e781ff06150dae9ec81f7079e1e92195c609027618ac19581ff844e06749ec81f7079e005c28587a483b7182431592df073a491a0a3c0a701421164304813b122618ac4038341081e02fc959810183b6491c0098147020201a4418855d0f961c5428784e3235643fc2b1923b0b7a06a40ff836b23f9193e41880a088b3028440380a704560efc70240cb9916209464440c7a5c6032a050c091014e028459b813b167a20a459540a1814e02843158609018e193c32f8413283e19dc4bc84e70f4a1162327c0c70142029c33d80172836193a33dc0a1014e0dfe1bf8226818f029c050813b0c562ddca0f928f16f2209411380170a7e2dd40ce941b0dfe031c0fa40a18122029c5db8bb9014220a45b940a181222ee4211861f231e2e94a0f80f1173a1c943dc87991036260c4c28987123e213445d926f05e617dc0958b9119fe492470a80bb163e02845da464d90522c2a053c0a7106219ec0ef86811602029c33d81df0d021574202829f0f960d04403871501b2) (q (ReplayFast.packedGroup 6 0x153c2be89d30462131c26b41df90522da2014c029084a07942af83e3195a20a466b86c303be03c401783a91b320c562be8d00837332a40dc8cf281fb03c436180fc85271b9c01b42678aea2bf2128cfab1e1205cc7d4416d82da00ba025c04b027605d42e140fb8bc6191202dc62b0382181c4008e5500b61acc1c482510c8e099c26480fa840f08041038ad2846f12b4369829284631f2c00883570f721ef466341498cce08c201ccc6f0a0a00e440e8237080e209408380908073209440e8038809b182496f924712ba01840fc4039807202446378d630099043e1dd9244807331bc01c8236810734a41634039812200e420380830856029e1948446807305a404881e518de08dc08780390bea029a087cc2f03ca0524087430d812e04fa185c7a301ea21ca174c3e105d1060e0c1844885fb0c6c95742dd8cd62fa216cc7b906d10b36412882d18850b16091813f0b150b0632d84ea8577200403e42b98b4233f2159cb6f040e2b92153c09f16350a6e1dc835c852f2bb440e8aee851f024441c882516f10a064ae910a84fb1af432542678c7e15c2124d09b0c8908fe38a812300f24c4c85540cf8a6e033a10ec703043908be409807c844715842b190f88153088c23c80a88323475c8f084bb200d05b6386816c830f0644864416d884208bc0b68187219108be7a481711e7108ae4128c36844702a4237847b1ee9085e06289350b7d08162ed93ce83d30e5c13341a387523662088c0f503f6260207dc62b04a6068c288409181222ef40888007160e08ac5dd855d00b620a45ba4091855604441158bbb0c0e20040038b070c5607040488b751caa068c9d9825309ce081428840b9817204441158bbb0c0e001c14b8b06817304440038b0704562eec2d6805b017102f62be82aa800f044400c8acd017a03ec00382ab0172101c0f48c97167107a605c8bbd00322b349dc81e916c5001e00c8acd022218a42d98645000e044430180b900322b340798bbb174e18145c986371ae62c8205ecaeb004a2ef415580f30179006600c80fb84562eea061c5210a52049200cc019017302445ba401980320aac00380b90b2a0ea45de842502d207940618d9901ba07ec5b187cb02c22bac23585d4818703c407a941f15d502e65de8407174e02e46a18b6280330444314801903f6030a00cc1110c520064061caeb027a094ca0d85a68033001c0888bbd0c722d8c111842707520fe408880370c0e101c1a0852f1a620d44a0a944b065a04ac02c83b30725001e0888b4f177a189c212800701222dd40618b6304562eec01b87a700322e9c57582cd055603cc56680f7045103ce31485b309cd0066088800701862d8c0488b75006e2d3c3d38ba7059a0aac3148607177a109431392690d8604f456680f10031030e0488b7505522d3a048c8291779001e5a781e50222001c2198201042d001e5de811116ea001c01b80bc800f2dd408880070c522ef440e8bbb0c0e139c12985b3159a07ec575941b012102f640e8bba800f2ef415587b90f1e10943138b4f03ca0aa45b193ff0f9608ac5dd87a7174e0fcc1798927109a24ac48f89850666206c0038acd02c207ec1d28aeb06b24392003c5870a362d3c1548b63177a189c3fd81bb022226f4a1493a715d610a42fd8b3924de107c29e866f017a030c391871f01f603cc1b78006845720745de42238afa2e9a10bd2f928522b32109c60709c907a63378b9e831320e47ca418587ea081c7304183863a060c4128b3c82af195c0ab4183863a0ca459c413b809604ec0c18f3882770614976907e8207040c28e819103123ca2081cf3d21c6061c8404071855e0e2408180710dc20442089cdc91b9a34d40b68df280070f94001835c8183101430988130d860a9c0218de501ce24dc01286450c520aaa053c405014e325c10940a7814e04ec038806d0106044c19480c08227044c1d081bb0a0a05243fd841b025a11241df804c827719b411b86130a2e030608888250a0901b609d806d058a088a036c13b05560094026822b042e0aac09d822f0226084c03687c10e4a2aa40f48985018223541f18315014d08be09d8504845710ac2028d5b088a0c8410b82ab004a04ec1cd804d022601b428281110e3207a469080c1065e0f8c05342238a0a207411b42218a3208847a681811e6d08860c2818b211d085e2028d42819f121c11f892f019d0816264857083e30cd421383af0f8a09241c841c58bee0a6a048c6290b7500be048802e8293024430d411f81220882089c09116c104460488bb4820702445c840cf812216aa065c0910a0d03060488ba481070244582407181222c7a036c091173901360488aca80530244682402381222e0a00cc58103d500060008d25062e00640a4828080330c5c00083e7051649e46928219048210b416482d90046037c0e2833b06c20a3c20180190ece0aec3b2827f04fa0edc03680cf009a00a40ad8649042e18ac04180c0809b09f41db827f061a1cec038804d05ba0b02026c091005e0134081407184fe020c10b822a809b03d4043803f1f56421c842804d211901b6216831700020f9c1458d250046037c1b0801905761d943b3840305b2071419d828f0432090413e83b704fe0c340368d85010d01b6048827d076e00bc1cd827f00de0fbc11586490b0216dc15983cd075a140a00cc42d062e) (ReplayFast.packedGroup 6 0x2e8c27f80070b6e17144798baa83972e8c27a85d309c104e641282ab00da0d940b087cb0272024416b80d880af2b444128ad1039600bc0368609156a024416b805715722b1433782aa83972b4441281cb040e30220e5c091157a00bc3048057055601b416b81d924921014213844706062adc56881cb1571081e0178c051c2a13a20d7c3ab0d0505f61038af903f62b720a0c1410aca1c7459e413b836a05940174103820605f409d416d835e05b20cac6b9000d05c62ca83ab0329040e081870102e205ec79641f18a02001a0bec16f02fa05e479941eb897a20fa0efc6070071008629f802083a70a2400341b988be001a088c41d025a04420d1c5950a75065e2e282aa832718ac01c41898b6200e207ec72d0d7a5152070c2f5007102e61a98038815310c4046d35b0071022e299853880ff064480084b9200501d624d80a9000d016617180068053114400340238b52001ea19800716d100869508122800f008c003855f00b64562003c023000e016c01082f500e90086011800700b62e1c014800700b2008456f81d3122e085441680b8805300a402c802115be064c01180071caa18ac9ef802f054217040ad857316ae259400840298052008c003805b085601649ef802115be2fec67d80e1121e319a014c023000e016c9ef80210e2a03f4091808c800f022c0038e150641001e57d8007004606240458197006e0e2403f805900422b7c9c881b90e7617fc232849f0051065e0458023039a0a640c4807f00b2008456f8197037217fc24f8caf104a00a20cbc08b039a2bec003cb89000e2dea05ec0f50345022e0c4805900422b7c045834b170d022e5a1807f81162bec9ef80bd15822e242128627004600dc3cf838900b2008456f819701ee038403f838f04522d5c0ef81cd043a07c463241df86e200841918916832f008c02c802115be077c679846518c625e40cb41df9c2a065e4128cf8817b022c57d93df1582008456f8059017a064e1788b7e817b01649ef802115be2fec67d89fd01ee03841e383c318ce02f45ab82290c4a33da05ec4c319220dc418183271a0e28e467b408b8552022c1184059804602f402c805b15f5016601180bd006e1e3c4438921110649549ef802115be01640e8819717fa33f415c80f70bf615042e692dd0325065e05e8059110649549ef882505522d5c475802f1c2a2fe202cc0bd080e0164441925527be2f8c65788eb16ae20940838b4e83270aa45ab40bd9712064c0c480591106495440e8cad18720aa405e41938312221c44080230c56065c32386490c06064a0cbc02300b206244438881032e064c2be8b8904620aa440e8cac832716040118e5502564f7c0108adf0b82056c2b98b5700220e943dd819301ee33f20cbc0231106016472a812b0c5624443228603032e2e2411882ab05e60aa46554197804618ac124802302b618ac322860305422a940cb82150a21065e0108917016a3f243f38fd083134f7c560405980b20c82075c8250121022e2be802280b341c40118341110e22049ef8021011603f409180590e2a0236075909080b30d049ef80210246008c07e8389006e101c4bc8e150c0e1be4377944b0f5e00bc02c8785075202342e08917016a3ed43ee8fae811b008c20383890c0e1bbc02c93df1c2a00bc4bc833f0b020622045c08b09de02320c4c193032e04ac03793df1c2a00bc0108917016a0942046c0230c06008456f88871102220c92a93df17f603d41d4808d0c56395450f8644811b342461c93df17f6008c0468314811706245ab832f00422b7c1fc8341110e233401193df07420fa404580fd052633ea045c18916ae008c44388cd1102220c46893df00422b7c30181df005e03d416385d10f1e00dc0458d0083bf385428582f525b230e42f78d0083132d5c0118887119a220c46893df00422b7c1f48797058e00bc5fa850b05ea4b645e685ef055501d65c482e710b9008603a840503120a7c0ef8bfd25f601d40ef8bfd004238544128bf883bf077c8388b8900ea062421380230d8603c4036855f080a10940f582ab1b3636620f5cb8900460084308862900ae02844128d0683bf01d40368afa8313008403a802300da157c11886290142062487d8c3a8313008403a802300da157c118862901420a842d685b30b022d5c36180f1083a06246848bfd19fa1e542fc83a5025a07ac0c985cd142a21fa0c4cb57083a008403a802300da157c118862901420a842d985810d8603c431381eb25f50286a0d825280eb50cc010818919aa19dc81940218042157c036943a804350cc5b48405064248dc59680230642101491b8075014200845c440a18c1218d4263864922c20aac05085c0804301b41908075064e2bec1818b7d004250aa03ac06d15f60cac2028023088e109c5ab86091712077c03a857d0461077e0ef881d19e9077e0ef84a30cde1c9420c91f705550cae1908405246e2cb2190d383170901d6a208413088e1124213835916ae323403a42e7904a4cf205ec8eb16ad00a66248979169d001e77b80bd004600a40f2855f162a1e4c4bc8b2d000e0b9c5be41df903a33da05ec023005220a4412903318ae25e466a4029804620745c38829095e07942af8029112202f40178b69277203cc11840bd83ca157c04680bc8053008c25781e50abe22142328adf103a00a40ef86c3006e))))) (q (q (q (ReplayFast.packedGroup 6 0x23c40f743418072142c04d82cb051a358c017809b0596133c1a08c2f0999133e194844901360b2c63a83b91b9e133c588808315a9133e04f8741103a2b5c61784c6899b2074263cb9515da027c591448b80c6122a1bcc60706f113162a193bf0c610da61b48b2a86172e2c5a28b2f06162e521a0cb8b018a2cba0f4c51b068207a225cc17d005d126e1a68d94884304b410b44019ece0c2424d424d88060934224435f862e108201ac0351ec90a86a0f8d470b4508b60388711006105de0bb801080e710041dc890f045a0d7c039847e826f00e425c9429005e2e5c5d181370d86046c5d585f7094601b4585860905522d9c09682a10c52458432284f70b62085c28882d716790a8615581610f96065c70b82a0897312e416b80ea89730aa409b84c500da131c01c9429005e182440e8b9516122d9400c812d22c213dc25c44c7974620745d084c586b2130e22484bf865203aa09bc58902820ca409b44bd971615445cb44b98946085c2f38b3a8547065c00840f581ea0a8a253cf6b1ede06e440c843d19c511f638a931308f90dae304862b06d5089e113803889373d8c19a91d4891f3d6c1848f5e802f005c01c448b8c06021c38485ad0c01122613b826505f1121e354876b090b11ec36343eb890a0cb41f54485a4160c2491544819e5a0c54852447f86462192112c225225911ee23d803888fb3db418a91d888f71b04048882d0d121a2c4b986c1012211be4128bbe889f0ccc227446d88de11b223ccf2520de001c83344778c0a0f9c04b808f09b911d60d08473803e4b52238cf65062a474a237c33305fe3de2236d20f062a3e2a232c6b100710f26301803887531d2c35042a38546480a169c81906850a8e18a8f80844b0c547a3420f86563d120d1c2a3041e0b4c56a40f585ea0cac7bb40bd83f604bc3108595017a03d41d481a3044a0f2443f87d31a9508ae41c822a805b48cc8fa918d1f2600b4920424f849e30da230cf4d062a44ca20cc4191f0e0bfc7bb4419862a0ccc90543eb85fe484a0f5d217062a3e420c8c41907d501fe0c881eb00fd0946128817f02d63c2a1a9cf4b06a63d22176c2ed064e0bd4898445fa2460c2489344598c1200e218cd1df06124742176d12d061244e215fc02f0b4a385429a4255863210a4145840305da16d412a82be88af3d7418a91b486fb0ccc17f8f5a86df0df4184836e88ab0f3c9f344538a1a00e21b1c36317d91146216828b13d90d4e1a98f44889f0bfc7a2444b8896405417f900c88970cb4184900a804b0094155444185ea3dea211d207062a3e0a210c26304de1182209c4130841084e220821288433d141848f4a87eb06e41fa8cde883f107c19682ff242d107e91883092421106e2d9929488331ef43dc8cce88270cd418a913088130cd47e543f785fe3dea1fac02919b50fce131813a87e3023c99980d101ad081e1038afe87df142c01c43e98b7a00e21f3c0d901ae019c72a43cd89fa02421e3c63d0a950f0e3f991fa817b07ec05e41b7836e158c2b391ec82f73d0c892817b218905de0bb90f702e63e320bbc011031a05dc7a0431b903a2e8217ecb09103a2c2a055c0ab0072178c147850b00761bf426a40ab81560f1c14741a9863606a417e40ab851e2dac01c862905562db41e68b6f078602ac55f43cd80720f3456e85ff07ce2afc31482ab16da02ae05581b887cf00e43158af916f2109431482ab08a62d041f0c1d100750f365bc881d251e2dda1e3c0390c520aac5b683cd16de0f1c2db81b8879b00e431482ab07862afc01d802512f202d21e3c0390c520aac5b683870a1a06e21e1c0390c520aac5bc87b90a3618ac57c84250ff606ec5b68615025e133c0fd882511e62b740488927125a213444c8985099a206c01d84ed0cee21d42fb8b6a876f1e0c27d43af83722db21d6c0ab00710e761ce914105fe44c21cec32d061244ba1cccc3f0bb2028a1cbc81d1611013e0278029045308a458041fd872e07f4447439784521e54576438f864e0c2490243878c9200e207dc5db01f50dfe0ca809086fb46dc17f91be86df0cb48da436990622cea065c46d0195001e244800686af122c0034353890e001a1a8c4f9000d0d3e2ce8006869b164c003434b8b22001a1a0c585000d0cd62408006866711fc003432d88fa001a195c47b000d0c9e23c8006864311dc003431588ea001a184c473000d0bfe238800685eb11bc00342f3891e001a15cc42305710a8631082a082930c7c0a440718db601c210bc625042d0bc60fd84d282a704640a942e78516115214dc4010535000e1eb80028427084c01c42e39c2a0bfa15cc61d0b1d0a860dd841e8533187c2c64293812e1992144c015094d09262468b0884631a4413f421f8c4a0442101c59f000d020e0fd80f5083a04b404185c70611020e1d4808304061f5c10f40b7a53e02dc407422995ca07f45b7422395de07f45bc420796da07f457141d9844643d42b392308397142401c414182820242060c629049100660b480c100ae101491b88250031030615587c100ae01b41b28161027204bc30487cb104a20742ca83a50122123487b90e50b5e19dc1ac846b018104e6036836502c20aac02b812f0272072c155806d01220b5c06c87cb0b8a40c20e5cda31126213444a884f06ca18840ec81cb0e76101464b814083b3188409784f70c92) (ReplayFast.packedGroup 6 0x9041228243081e18240c38ccd045d061e01c810107820224207860917b600e407386290afd05ee08085a4802b04040008243087e103c14583d907ca075c00a40e781ce0aaa0aac0c30af100063c98001007503fe1e0808902f50396873830921dd02b604480fe802b00e42079048800300e4000810102b205540568015030e258c072941e802b00e40f181010b5a16c400a8086830f00e405682d1014502b601c81010f260f0404480ad005e0564155816102f71f2c07341558072040400087930782103c304831704f6078415e853e81ff0aac0b087cb036d039e2e2868521c9005600a80e6800300040aa810104320d1c073803904323494056840f12f206fc145842d06c20a1c813839502f603fc01c897900c201d428885b7093905ee13786a9086d05e60f880be80b3127402c403582f605e401a417b82f205ec0c78186850f00e431485ad1df505ee0bd81791c790a164a38e3484ff113c7a48315225d09561be8456848f0a1413f83c10482091c9a1424d863e09042e784da806b00d479f421f859a12920c3cf390cf205ea000d249000105e60bc818d0e1505e6037817b02f2061a10ed2d70ae1033e8ec91f123d6033c85541f183e20242106d20f061248ba0f9c3830af507be8258038838f11ec94540f381e600e20b3d29f06f2087428840f38b6605441cc40f188ba017640e81c7017e0ca46b180f101e610ac10a924f017a01e4989805c81e720746b180f1005e0ffc5858b6705e22eaa078c02f007202fc2ff80f11616026c0fd92d9055605840978595041a0aac0978b6716a6065c3e583a507724392078c0390c060ca4315842b042a4fec223924f0afa02f427b83d70cea027c2598b52817f2e5c05f8b4502ce2dac09b8ae1043e2bf401c881d104a2e5404881d112f20ca45c68b1706e20fec5ac82f1021e00ba05fc0bf02ce2daa05fc0bf005e03cc10f8afd172e18e407840f3843e2bf401c80bf005e07ec5708609172e03cc412916101360242079c21f15fa00e405f802f03f62b845cb801901e32d6440e842703de2e5205fc21f15fa00e40788b8d0b722e5c07982ab103a2e549dc864916b2026c19783a1171602fc04840f380722e5c07981f281e309345ac93b9076a03c45ca424d849a2e5440e8b96849b00e4079814705560cc4570421f972e059c5b5803900b607ce40e8b9482cf20a45cb413d8652194472a413981e600e205ec0bd02722c4a05ec0bd055604f45918b2502ce07be20384bf088d07962be803882cf2c942158af1007218a440e88251646024404d8252817b04e458980bd161e2c941dc84c2817b02f455b8b25104a358c04840bd817a2c8c09ec81d164902f601c803700b62c9457880bd104a2b54048867705961b0c04d9451248a379449b8648817b0fe401c80bd103a2bc402d8b22827320a459240f1a48a117205dc4f320220c2480e409b8072142c6b1802f03ca04f409c809b05960b5c09b834301760064314857d018e0b1a05dcb5b018a2ca204dc13d027202ec01c850b1ac600bc07881fb01360ca43a08ad70f2648dc0138582827b00e42858d63005e03c40fd809b065213dc21382a91cba111c953840515da2b845718ad903e62b5209cc0390a16358c01780f103f613dc09c8aef15c22b8c56d8627084a128c09681ef112a213c27a872515ae30bc14b4139827a03c401c850b1ac600bc0f2845305961b0c16b813700860b8c06c81390afa4c4c38a8469268a40bc4ae81731e4d04e6155813903722d6a09ec0390a16358c01780f103f60794229811102ce0b5c09e80d90c520aac0b0860e82cf114c01c850b1ac600bc07881fb022203ec1ad809b065213dc5778ae115c62b6c3138425094604b40f78895109e13d40dc872505562b5c314857d0f2648dc30b8079016a0f5c1628fae82230d3410182ab0c5215f409e8ae481e30ca422483b90136044401c80f1004e142c05a83290892358c0f2845302ce111c95383d3043e1db417c844d1e1a098c204421f83ca036410f8f9882cf026c088803901e2009c28580b51f9e0ca47e18d63005e079427b8429084e036425e8f9906860b541438639164d03c608880390a16358c017832908a6182420286c3026e1ff4224844701e2351c1cd84150afa126c15541118072142c4bc8167049a100c1948449246e0ee4088424d83ca0b5c09b80d903da15f49898715208a087e163834283db1f2c151409b8652026c10f824d03d9087e01c809b0596142c6b1802f065213dc0f68403043e09540fd844715de2b845718ad7084e128c392842115b5095610f80390596044446d877105bd087e20181e518aa1cbc3b38254822300e44bc850b1ac600bc27b816705c204445d18b5315de2efc10f8b6685c30c2c57041118c4e0a1c170830f15c62d1c0888ba085c32b5c59d8111164d0b1e40e848c850f2d6c1878b2883db00e4285809b05960a346b1802f06520d0424f8ae1162e07ec1fd81ed1122221446582871b9e137c2638037080e1e3c08382c716b10a1e0f68895117622445c584250ff606ec1b8858916b22cbc25e8287112e0dcc170449f868200e4285809b05960a343138d63005e13dc26681fb0bfe027c0f68b19112222542518885109e127c27a8b0f0e4a162458644cd8072142c04d82cb051a10943138d63005e0ca42248c7507722b6c6e7812d0f76)) (q (ReplayFast.packedGroup 6 0x6bc16f814c871f3da40e387df00610dfe16784871f1d0b3e35b817483cf06e436441c9813600ea0bac17524260cd47bb417586120dfa030c75d0121015619382f5216101460e4806100220c240b4805123b605d40c0838e80a309cc130826d2376466c8ba875d087a19f402a90691c8600f4809805122dd0726030812b86120cd47bd406183d6008c9188169242e0bd41a7811f0022018487c8063023a257485f817b203e06040e491f304e6472421e8add07720ecc168807880c3008c9188011025605ac0ba90bf23e6355c139826100c247248d29073030e0b3c21e81e715e62be422a8c96871f43b408e90b68657108c195844083ab31e424c8c7903aa0e521c4c5211ba90dfe18a8f8e86fb342c0148d1086f3095421e827e86e70c2481f4357887610e488d41d3882610f40e943538cae198c05b807c85e7047c069800b001212b404e836a800f0d4c003835705e644ba1b8c5ed0bd6151c4b5436b8be2039c00ac3d700290d8629285c086b700940cb818f02ad0d461a882f5064e4852185c30b21710c3619390ea856b05ec18682b486a30e3c90f434fa4420c2490343498372081a1a3c34b2461001e00383528667007c0b643218c1615842b190ec800f4504003913086170c2485642bb86a202fa0e7c153079218020b3c32102cd05f60be876282af1ee4111410d82ae043419f815704ee09fc0e780eb0445073e199819324be09dc13a82bb032d055e19f86a904ea09dc191831d0366073c0a5813902ae106406c8091017a050436f824908f1073e18e832304ee0ccc19f86a9039e02440cb80bd031e4ee406c815708f20c2c20c41cf863a09dc13a8333067e073c1a587df08e10d160cb83419a86109c928433386660d04355827707ed0cce19983418d5609dc7c6831524210cfe3bb8386867b03b424a838685ff0cf48f282ff23a90cf6184833c866303b41c38253015a1442029c05301be18ea190c33106420bfc900432d85fe0cb4858433d865a474a067c0cf0fea0832198c32d02cd0c5e2418ad286171b7c12442c58a420b12111c22316150bc61a7822882cf059c8ff83272411059e17a8309243900e60b38038827b04f401c4111822200e2177c37900710b8e23b803885c30dac01c42dfa54600e216ac97300710b462458038859b0f1c01c4147828e00e2165c39900710b1e7148038858b25c401c42bd87ce00e215dc41b007102860508038847b08f401c4019803200e202bc05700710a8e46780388517427401c40fb81f600e2060c0c10071007600e8038850f0b1401c404d809a00e202dc05b00710a168b08038840b081401c4253987e00e20cec19d0071076e0ed8038848b094c01c41ad835a00e211dc4e7007108e63518038804f009c01c422f8d8600e2110ce55007100de01b803883f34fec01c41f1a85200e20f1c389007107864bc803883af0b2c01c418f922600e20c3d3d9007105ee96f803882b34b6401c415583f200e20a9c6290071047e31e8038821716b401c40f98b7200e2077c5b7007103b62d9803881d3191c01c40e78c8a00e2069c63f007102b63028038811f0cfc01c407fa1e6438408f903080ef027c56e4003815a00e41f3808f012a03640368005071205a42e483b3092616dc24b84d900061c5403f807721821fb485e4003800608ea03bc4d900fe03e40c08076815b0ecc110407fa15201fc07c40a3807217742f280150c8902666268552802b00e405185dd1002005461f85b90e2a026415d8697053e4c4c0cb8f04802b00e400a85ad01a60f7c22380a7063a350c06d81410f96065c7804015802a028c40081230e2a01e49898dee81470f7c40080a3014e00ea051c3df1ade0aea04cc80101320ca401d409987be2004223803a802b00e400a94290146200401d8015015a02641ef8445088e09cc194827506fe38bc70581731aa502b601c880108a6142409b807c813300e400a94290bba491c0f083df1002003c9ad80990b62114c0b082a900f902662ee81e1248e010c40092d500760f7c04c40158072177492383df0bd6051c00a8153021616b42db80a3015a19540698099888a111c194827506fe026418a8eb681a7200401d40a38072200405140ad807200542db85ad0556177492383df0bd6054c400803b088a111c139832904ea087c0978d331c020d5c7054015807217740f092470086051c9a284691aae00e440080150147015c1b1401590021c5400a40999aa60c246a440478be204fc0744035847200e200ad3130509000601c80010202182421f8241048600541a480350c52011c51986691006026405185ad086a0492051c0390002090c12081590202005401a80471466026495b85270145026601c88030cd218a41a4840f0c12387421a8338808f00e401a80010486090421f8101081e05643048047248e00e431492b702a9011e01c8035002a25e40008243087e040420785ad008e1c546918339024a387201ac039111600e4000801501320564120810102c20d2401782430f26103c19c80d3015a0f0401a40ad8482098405640d3807225e40738047848a038c4ff8259008e034a073c52b067a1e341a280ee813309043e54015807200041228243048210fc3c98101081e0a2c0ac81bf01120f0400a817b030e17a42f583ed05de026429480ed0a561f440734187807205643c9817b0002) (q (ReplayFast.packedGroup 6 0x3b40a9839d009e052c2fe404f821e03040f783ef00be03b41d681f105e2013c90487f3077a474a067c0cf018205a607680588263010c1f840cf818203b41d6855d02d20b2c0cc819f05fe1fa406740c181da0304165819f248a054c095c23b0075030607683ad03de1dc400181470eee017c0a9823b04a60de413f80c10bb216642a6846d1012358c0fe8c3480bf03b41e485210aa603cc0a9805f12a61e0c4ad405f81da0eb416282c7023a0162019c1e10e5205ec40782350ee609ea013c02707de017a013c033004e04c46b1803b00ea0fa407c80ed0556066c3ba82d505be512c1ad8bd7025607aa0cdc3e901da062e15581d3075d055e04d82fc8263358c07682ab07d200cc012803b03be04c40748193069104c60ef872901da0aac1f4802501f2047c3b880b7253e0b5433483cf07aa4b8c1a483a70119017e05681b1050900ce076803308c607b2019c3e9004e00cc01cc05f044900ce1f48027082600cc0c780ed055603e406987710ed61ddc0dc86c903c21ca416a80b72802004418387b911420b4a019c0ed03d9009e0768033023e06ac92282ab034200941f4802703ee0d240d08033023e009c0fb80ed01f20fbc0d59245055600941f4815700720b5416f944b17ae00443dc818a80730fbc92287710eea117c3f9913106ae0fd2013c0ed0066034c0d5924505560fa41e78027253e079a013c1ab248a00ec01987750ee21b6c07680390f9610b40c7838b079e009c12e80f907de034c27b81ab248a0aac01283e9102607843c781a7017e04c40cd84a3040d069e06c828d034e0adc414845b1905069e13381bb0571066e07682ab004a0fa407c8581017e04c4114851b00520712098cfc506123f2a01cc3cf07b2009c01980d3035649140d383e901f2066c09887710076204c01c86f90f5e1ad412b835c826300cc06981ab079e04c20cdc3cf0066034c0d5819b02634a7c098419b83d219a4331865b07ba0f3c12e80ed006603e41f780d3023e06ac92282ab034200941f48c6b03361c4c40992e3074e061c111828d04ce1ee40dd8011057302fc11482070572116a0f4c1ab248a0c2c218866307ba0f3c12e80ed006603e41f780d3023e06ac92282ab034200941f4803b10264a7c3c792e318d61284111828d04ce1fec3dc81bb002202fc11482070bee00a40f4422383161ee480487f3203d062e111818b0021009e01980d3035649143b3802705d70f3c14cd29f0075009e01983ef01da00940cd8027051a1d9c38b811f0356491415581a101f207dc15d81bb084a0a643e586af0f8e1e2c1758d5485331ee40088031017e08a425a85f70531066e0d5819a8617078401d42bb87de099c013428b849220c457c425d835600cc1f780ed004a02d40cdc1e10261055e0d58131a48a00ea019c3e901da06ac92282ab03ce03b40d59245055600941f481df01d2064c0cd8131006605ec1a486bd05d904c618582bb003900ce0ef83e901f203a40c980ed0356491415581a1004a00cc09887cb04ee0bb40ab834e826304c412e8394826304c41e582f48067077c1f480f901d203b40d5924503420c6401981310efa1dec17a880d034904c6a00826502620a2a019c1df072a15a494f88130df2512c3d7833b072610b41328032863303b405586e503d90bd600287e906a10a166b1803a8363066c074401d803a20a40d84213879207e20d8caff16da016c18d417b84260b7a00ec01d02f62b8c1078329020e07ec22483bf005d041e18d81df0a2e101c0d8888324aa2fc40838b5b025a1bac01781390555007627b8459050a0072053c4590509007627b801d005e05ec107806d00331014053842715fe00645ad417b812205ec4128ba282f70f3405f401d803a00920b5c0e502d60152059c531016605ea16dc2db062a0cd485842d381b240dc169911e85b309dc132844d05f5039607282f505b10c362b38f6e8317159c0dc837d218d0606209818b02fe0604200430b85762e8a0c5c4810826062c16dcf3506123cba16cc30d01c90b3e16e82d91012432a166c14121f9015602a830a855f385428b80b484eb06e4107c82916d905d657781fb161504d638882af000503d61bb80bc800b001418c405f85ea083a002c2f5064e4752001c0f502ea017c20c8461000603b4155800507de1ddc09a843d04ea0b540f1940106b600c213ac14703722e845b68ae3248a0ed402e4135862a46e2002c419000603b41558461090a071c356803106b60efc1a240038832034c02f8003000a12140e383530cc6195c01881e30f521f4c18a9218800b042c24281c70d5a00c40cb828f07660d02001c41908c2017c1f7802f02fe000c1f780bf005e034c0028135007614fc01082b3005242ca09ac77707de005406981e3248a026c2e082fd026a088421580b914f215c4131829280070fbc01787770ed6042c13a81e3248a026c17e8221085602e40338263088e0f4c9f48a7901ae1eb400183fc84eb0fbc13a84b90a7e00ea13ac10b0eee1dac00a80d3023e001401d86bd253e0b5416d83cf07a60b345eb84ab0e4e10340cb803080bf10640ba805f059e09d41c742cf9ec202443a5897b1f25017e02f80d307de00bc12980f91eee0aac05f81b900522e6202fc2cf1f1e0e641bf8f9304ea3d843a58f4d087a098c7ab805f0d410e661678f8f1e9a3da421d838f248a) (ReplayFast.packedGroup 6 0x5ec01d4003804e00040be8011000e003405783ef08a607942a782ab2696104c0a187712886000c16a87cb0011000600880d3023e005400380af004e0fbc01781bf05ce00040f2811b019204fc155934b063e025c12580fe800300440698007015e006c021803d25ae024c0948000807b001c00d8043004e114c2e081bf01a6047c00a80af06d6011c2b5803b01fa05ea00dd28f0075004600980110b4600ea008c007004e30b41f0828880130b3c0084007801a02bc01383ef005e114c004811f01a6006c0be805f000e012c089836b007a004c058915323960124209826f06be03d201ec009023e017c22980d3001a009c1f7802f000e044c1b592bf009600f400d817d015e012420981430ee2019617d825900c9001e02f8027003605f400480d3023e001c00680af07de114c024841302861dc40358c0b06d64afc17d825927de01960d480f480bf02bc2f48009004e114c006801b02fa01942e0856b0a4e104c3b880fd00bd01962f484530a46104c3b886bd00bf11ec02940418a520d8201ec027003605f400680af07de114c05a841302861dc41af401b8012034c08f8015000e0034057802707de00bc0df853101660774173819d0026006c04987cf0be200f40258467078100f62b6815e80130034004877700b10026057800d001200f401383ef00d6010406a92fd147e025421682f9070204ea020c0af001a00f41f782fb07e60162004c00d07de05b2003c00d07de00240b68027003e054c0048d85001a02bc1f7802f08a6059451580410eee001c07384590971010617d803d8ed60162004cd850012002c05783ef004e047c0698041007a4da42b6842d009208dc1b581bf013a0c4405a4049863e02ba01ec03d1b0a0034057802707de00bc0258049063e102a024c00d015e0fbc229802707820c7c0ce8233009205f405a84130ee2194a020c03d1b0a0034057802707de00bc22985c1003e012c18f866708160f041f18233066e012405a80e30ca500f66c2800b001a02bc01383ef005e00f408f80d30082007c16087cb022610b418f8149046e1e241b5404181a6047c01383ef005e15ac2b9804b02260dac25691530cd2198436b87c9085a0e0c180403d9b0a0034057802707de00bc229803d0082040c9b4838d00b2050c3bb82fa8083361400680af004e01041c2936880830fbc22980c10bd2149c02c81430ee21ddc06782fb03e6186201ec00d004e0fbc199400d807a0034069805f0ece02bc0138453063e1134020824308aa0a62020c05f0ece00f400680d3015e009c229831f010e156c4ae8041050207740be80f480bf00f400680d3015e009c229844d063e0fbc01782fb28860984032855b12ba07740be853308bd00f60138453015e0fbc0a182d8801b02bc0138453089a0c7c1f7802f001a0aac1a6803d010e090c031837b0176114463c8d6704da017a05dc7cb03b20c24190403d88a6009c1f7802f001a0aac1a680af063e113401e8041003e017c3b3837b288609843e5808b036d0036057802708a60c7c226836f0cce02ec043895d001a112c06f8241043202f41bd82a507d502ee22980270296054c18f86670486018c1bd82fb08aa18cc2fe857b0e56075430681a5019a1c542a240af8176036401383ef005e114c27b80bf018602bc04d81c304022cac5b68b790c4a128c062872509ea085c4278173130e00ec40d81e10a7e4a3c3ed8d670ee23c8a057c0bb15e62c2c1f780af0c9a2be2057caff004e00bc194813703ae1014224844715ea0e6c2138af7065e02bc155815303ca031c1cb40c387de02fc05d8459037e009c0178453021e2bcc57f815715f20ca409b81d7080a08bc224844715ea2c2c021839b084e1c9457b832f015e0aac0a981e501860dac58084cb005244d20abc64d021f0fbc05f8027005e026c0ab810f02ba2c945d18b3d075608220aec3ef017e026c4148157831e2de2087c1e1039102ee1f7810f017e02ec0ab809b068605742468823031f13dc595830f16d905760f088290989055e05d83ef017e009c0178af315a6055c57c841702ba078405e820b06a905760ab828b021d055e05d82fd07de02fc56985ff15fe128c27b81e103c6099c25b87a081770fbc087802708a612e404d8aff05fa077c0f081e3055e099c15d87710175052e08581ce821f052c06c83ef08a6009c0ab84b90652026c17e81df055e043c7ce41579f3240ec2b783151e3d052e06c83ef004e02fc0a5817d02b9052e1f7809b02ae099a087c0d9021e052c0abc1e107de009c05f815d02ae12e20aec453207613041b987712081052e1f7802709ee099c05f809b00ee116c0be828d060a0c3c58c410f8606036401383ef005e114c39d8f9f062a0c247838fa10ee209c47cc82c31f46068c7cd40df82a60572027c1af047d009e1d68027009e0aac1a5804f01be043c3bb876b0ee200941f78d63029600ec0ef81e1253e02d41e783d31bb2017a0a5c0df1ac60d2c08787770296095401d81e104ea22820a5c0df07de358c08787770ed61dc4027802504e2099402f80b5035a07846de836880bf0b0c02f410f809e0aac087804f004a0e746b18348821f063c02787cb0b8a107a079c0bf00ef01dc58940df804e0e1a067c0df00a61ab419f82fa8183054c2bb405f86ea02f2027c0ed02a608ec02f80cf1b6e1c5406083ad01e6)))) (q (q (ReplayFast.packedGroup 6 0x9c198400995de2b6c569831724a5001e01381d1000e0eec03e400781f2074408a802724c201f49d3844907b209a414d40039746000c0038193000203a40ef86c8800700040058159000e000c19480e100b60884215815b003a15cc92780090f762d6a005c0070002083c19480e100b607e4215801d05560f2492787b9001204f43e540098e2a4c4c9144007804e001c01780ad00020afc0d886c8800f2bfc003896710522db40838e150635001e0038027005e19dc02b8362800f000400b820f014e0062001c3870003000400487750006003c069800b08a6009c003806f00760c7c01080490b810026001800f01a6000400483cf085e0044023810b0076003494f40118012003c00183cf002100363b88001001210c400780d3001600341f78453004e00bc003806f0326170400985e9055a1b3c17984350242104c0bf82da8027003c01384530b82034c005800d000e01bc000819303820fbc017836b0ae2061c2098a7902fe375416d4009801e034c0058001032607041f78453004e02340fb80150c5a15c42e0800f0216000400a87670012114c0c981f7011a000c069800b004e0fbc017800700de070409f80130cea060453c803b07620e040f08230802b0024229800f0002064c0fb808d0006034c00583ef000e01bc0e087790a260dac2b8837103a60b540a6400988a6003c000819312ee023400180d307de050c3b8803d074e025c33486590dae035c17c840d04c6002405b803a8013003c01383ef005e000c22980070a6600040c981f712ee01bc08582b103da05fc2404003801e002c00083ef0652112405c842b0006111c28983a7012e0f4c36780090579003e000800f00360ca4365400f8002064c11d800b001a009c1f7802f000e070407380fb050e0f2438a8079262642440c690ba801b0004113800d0002003c0368459032602a40c384b103b604cca20803a801f000403683ef001e084401d400f80da0c2a006c00108b2064c1f78453004e0f8c0ce8109022e24f401f85c101a20104435818705c20f6c09880690095001e0008007044e010c01384530002001c00a806d08b2064c1f7800d03b614c40ee941f033a110c18f82e70f9e01141238143081a1c241e08089021611f2006c043004e114c0008007001601b422c819303820fbc007811914f21704221831f001a15c2007c043004e114c0008007002a002c0368459032607041f7800f088607dc1708d2d07b610bc0de833900d2012c1e081250112042c79e82ab0f960c32025c001064a009c22980150a3e1dc43bf400f88b2019c00782b51285010e01384530002001c00a800b00da11640c981c107de02a40c384b1011a076c2178043007e010415585c107fa19cc3e5811b027e454c19283c101123d642538f428083002c22c81c1014a087201fc22700010056026803f023a390c0c3400788a6009c0038775065200541398269063e1724020802708a60fbc0008193005e08ec07381f5011a05541e4811d07b20d7402740418002064c01383ef005e114c06981f5011a055408e83d9085e4a7c1ae82d1009d0056003832900021dd42298041002a034c02580210075012e19480270b820c7c01d80498326070494f82d5079e0554505854a804300040ad810b01a60ca43ba8777004e0fbc017845305be00841e081808083114c01383ef005e008c003832907de010402480f310520a32024c325000d010600383ef1e320c9405a400b87ae028a003c0070016006e00081930255002e000819303820fbc229801501a6002c1b5804103ea02342b8842f0036011e3e5802707de00bc229819700a1010606980010326114c0e0800b06d60054003802707de00bc01e80470ece004c2e48a79267201042b8848f0712104c128843d007607840794041808e001c005803d08a61d9c00980270b92062a009c001004e114c069819303820dac0098041002a1ffc221857102c60904206824d070a0f4c35a82ef0075011e22980070016009c0698001032607041b58013008e151c16a803a808f064c8b382eb03ed00f622980d30002064c0e0836b002a0fbc00dc1430ee2009c00981930d7a11ec00d827d0db20a5420840138a4e004a00dc1930382009c22180530ae2004e29185c08017034c003800107de00340aa800b0ece0a62005c45307de000400380d3001a006c046842f032607d405f8027005e1de415691cb0016004c1fe80870216104c159803b03a600a40f080771e2d006e003800102aa00460698771053100360c98027012e144c8e58779001a0bac393400d874e1b5c33086590cd2025c8e5851308620a4c206848904c6022c3e48f6f0076065c08580b6800f00040c983ef08a6112405c842b088e0f4c1eb80070006025c2898727239600269f482630ef1001e05f842b088e0f5c9278215016a016c22481930382009c01780e701f60f241438079000e09e42f99313065a0832003cf331e12080c15381108007000421582210326070401380d30ae231d433a4001815e000404d8c2f05f90006000800d004e0fbc2298059007609fc3b8853f097100060038015023e004400d8001027e4a4400140018036009c00080d3023e005400380af08a61704091854902423614004401b804e00040be8011000e003405783ef08a64afc001821b08260fbc22981430ee21ddc03240098cce) (q (ReplayFast.packedGroup 5 0x643e5800f0ec21d548708031063a4d5a00ec0bd1c8a18bc5ae87bb1755006e0c288291755006600382be802f02b456d80f116c900560038ad1074a2d9a009c6c50005003634282aa801700041474005800601d40b3801508ea0394005800d005e0014155812f049e08ac0ff40058026003400a8167001600bc2e0807508e60ecc072800502de01542a782f48027003400a8167001600bc03a802b01ca004c155401582ce002c10985c0801b059c00585c1079207e4006401380161f2c16e8050801b004c03a800302ce002c2e0820505da0a8c155895d00c60394006812f0a9e087c01b944102f9004e00585a500070aac0dc8002801f024415581970d0a1d2487e400d82d60bb2005c0070013009c1474007804e002407c8013000e088421580b90326070400783bf088a4aac1eb800b015a12a42f8916707460b8a005c027000e10ac955800f00120fa411081a10269001e0038015077e00241f48027001a1214356800a801b002400383bf002a03e400782a926261c54009802701b6050400b87f323f1001e00a800f0026002407c8007004e1cc416092a501b205041549313001a41e200ac007032e005400383bf0026009c00d40158026036400380090f96065c007801307d2009c00a897b0282003483d4015800e0072007c3bf002600241f48007004e4ee40cb800f00320082007c3bf080e11141ee93b9000e00243e5800f0892078c01b81df07d203e401384850cc61984a25832304d609dc3f0835d0656041429680148043001c9dc801d877e004c01387cb01b6050400b40198032006e3e580db02820f0a00cc1950321005e8f787df247d005608f84c906d5004e16483bf0305003e1e889968013001c0048013032e1f2c15580270122354413b8085001d004e9dc802701220046416846e801f06541a3400980120162005c42707220f4414f400980120ed4224800b00120ed4213829f07a2097c1c840099aa2003c11c80091aa1003e013810d0909002601380070016009423d8323063a02d40cb80bf017a01c4155822d070e00c402d807b0282408c04f80088017354400593b9076a001c1c38027038e072c18e832304d61c44a0092d300e2003a005c7cb000f009c198800b027203b400883c9000e148404c808f0f061192008c3bf01da002c013833d036605140a8814f036a08f409c80110e22040403991090646049c51d8080802303b40058027067a06cc0a281b5047a04e40088101080601cc1b6847e802300442ec8252802304e400580ed011e166435f8027067a06cc0a8823d0f924a1c038844904d60c74007c141005900361a18249103e0242005c169010a) (ReplayFast.packedGroup 4 0xaaa005c0dd00210026008800502a603740f64005801202ac41480ab004a0a3c0068ad10042054c155812f000a064c2eb8da51126220441883ab02e200ac007806f003e188c18f800b003609043338283177e1cac16083b7006500960068ad10042054c155812f000a064c0b087cb004a00ae1d590c4804b3304271836680430804055401b84820c7c2168153032650dc1c8862305ed003e0c980d9068640e2006c00f0155002e0a98193063e510c206862305d100160068581001600141cd8153055602ac007882915a22bbc097801a801f064c326400b800a0a3c01d8359054100160058387001e054c08f80ef04f20012007c00d023e064c01d80ef08d605f401c400d80160e1a001c003001a0062001c00702c21f2c0078002802720940ba400f86520c7406d82cc80071f2c0038161002643cc870800f095e009400190e121e6009439d843301961b1448d88c700420b24189402581221d7c3a6875921f243f49a880308027001c0b087cb21c200640008025002612542488176804b000487084330892009413c897b04c60a7487e83a921b90096000801380c243e2007c00702c21f2c00790e121e643e43af8091017e008416b80131f7a12ec8764021a1f2036403f4013873e01fa007c7cb000e0584879801302f21afc048800702c2))) (q (ReplayFast.packedGroup 3 0x3a00dc00108b900660098b78802f00041474013800203aa006c00105c9000e0cb80028013051c338400180260064006800110622d52000c00500260034004800101d2116400b400d98ea003200cc00900262d9463a8290802700140048001004e0d94006924507720e6c0748035040a177c22c83c9015a0a1c2f9802f262601e4848801303f601745848ba916a2085419784c704b5004e0028009000203a422c8296801f03dc1e2400d8076002600280010489001600d80910012001400c819300260014202800d1a86003a00dc00d000a31d4007c00502a6064c2e2800280130024048800502a631d40f6400d82a6) (q (ReplayFast.packedGroup 2 0x2fc11d81e503122eac0ca8029001e2d4ca258083090a2bbc00490ea801f002c0068007005e04dc0ba83b9224500360068b7880170004172800f002e00040058090801f000404880130032003c02d8010801f00140038ad116ce0e94001823d00462c2c096841d03ca2eac00d8bbf039a02845778175003a) (ReplayFast.packedGroup 1 0x13001a006c5df84071a860014000800d00362efc02d8b0b0016001c0178b67025a000c0488015006e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36210 : (runProg 6 (evenMask 217) (s36210,get4 s36210 0) p36210).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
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
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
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
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [60] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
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
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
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
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h35 h60 h64 h72 h80 h84 h98 h103 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u99 := (R u35 Z1765 35)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s36210 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u109 (R u93 Z3141 93) 109),(R Z6982 u98 98),(R u1 Z3 1)⟩,⟨Z783,Z4176,(R Z7742 u98 98),Z783⟩,⟨(R u93 Z1527 93),(R Z5028 u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2339 45),(R Z6256 u98 98),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u84 Z181 84),Z3434,Z7177,(R u84 Z181 84)⟩,⟨(R u84 Z1039 84),Z4568,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u35 Z1828 35),(R Z5531 u127 127),(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R u49 Z2529 49),Z6466,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z483,Z3649,(R Z7398 u80 80),Z483⟩,⟨Z1200,(R (R Z4777 u8 8) u72 72),Z1200,Z1200⟩,⟨Z2042,Z5777,Z2042,Z2042⟩,⟨Z2776,Z6696,Z2776,Z2776⟩⟩,⟨⟨Z577,Z3881,Z7544,Z577⟩,⟨Z1394,(R (R Z4862 u8 8) u72 72),Z1394,Z1394⟩,⟨Z2242,Z6073,Z2242,Z2242⟩,⟨Z2916,Z6858,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u64 Z3267 64),Z7029,(R u65 Z31 65)⟩,⟨Z883,Z4316,Z7806,Z883⟩,⟨(R u29 Z1567 29),Z5146,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2395 45),(R Z6302 u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z268 u8 8),Z3489,Z7231,(R Z268 u8 8)⟩,⟨Z1107,Z4688,Z1107,Z1107⟩,⟨Z1871,Z5588,Z1871,Z1871⟩,⟨(R u49 Z2588 49),Z6512,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z507,Z3710,(R Z7432 u80 80),Z507⟩,⟨Z1236,(R (R Z4809 u8 8) u72 72),Z1236,Z1236⟩,⟨(R u109 Z2110 109),Z5879,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2803,Z6741,Z2803,Z2803⟩⟩,⟨⟨Z600,(R (R Z3996 u8 8) u72 72),Z7614,Z600⟩,⟨(R u60 Z1417 60),(R (R (R Z4881 u8 8) u72 72) u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2258 60),Z6114,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z2982,Z6895,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3318,(R Z7077 u80 80),(R u65 Z64 65)⟩,⟨(R u84 Z967 84),Z4388,Z7843,(R u84 Z967 84)⟩,⟨(R Z1653 u80 80),(R Z5309 u127 127),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2482 u128 128),Z6358,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z316,Z3546,Z7284,Z316⟩,⟨Z1143,(R (R Z4741 u8 8) u72 72),Z1143,Z1143⟩,⟨Z1943,(R Z5662 u127 127),Z1943,Z1943⟩,⟨(R u84 Z2667 84),(R Z6558 u98 98),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z539,Z3759,(R Z7468 u80 80),Z539⟩,⟨Z1307,(R (R Z4827 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2159,Z5984,Z2159,Z2159⟩,⟨Z2844,Z6777,Z2844,Z2844⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4036 u8 8) u72 72),Z7668,(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1462 u124 124),Z4904,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R Z2292 u124 124),Z6156,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3018,(R Z6933 u80 80),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3359,Z7114,(R u65 Z115 65)⟩,⟨(R u84 Z1023 84),Z4500,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u35 Z1772 35),(R Z5465 u103 103),(R u35 Z1772 35),(R u35 Z1772 35)⟩,⟨(R u113 Z2511 113),Z6418,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3594,Z7341,(R u1 Z408 1)⟩,⟨Z1174,(R (R Z4759 u8 8) u72 72),Z1174,Z1174⟩,⟨(R u35 Z1978 35),(R Z5730 u103 103),(R u35 Z1978 35),(R u35 Z1978 35)⟩,⟨Z2750,Z6656,Z2750,Z2750⟩⟩,⟨⟨Z561,Z3821,Z7506,Z561⟩,⟨Z1356,(R (R Z4844 u8 8) u72 72),Z1356,Z1356⟩,⟨(R u35 Z2197 35),Z6024,(R u35 Z2197 35),(R u35 Z2197 35)⟩,⟨(R u64 Z2860 64),Z6824,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z721 u80 80),Z4116,Z7707,(R Z721 u80 80)⟩,⟨(R u93 Z1493 93),Z4980,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2318 109),Z6202,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u60 Z3060 60),Z6953,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 Z3169 64),Z6990,(R u65 Z19 65)⟩,⟨Z790,Z4194,(R Z7748 u98 98),Z790⟩,⟨(R u93 Z1531 93),(R (R Z5035 u103 103) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2359 109),Z6270,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z194,Z3455,(R Z7191 u80 80),Z194⟩,⟨(R u29 Z1056 29),Z4602,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1833,Z5538,Z1833,Z1833⟩,⟨(R u113 Z2549 113),Z6474,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z491,Z3674,(R Z7403 u80 80),Z491⟩,⟨Z1210,(R (R Z4782 u8 8) u72 72),Z1210,Z1210⟩,⟨Z2067,(R Z5788 u127 127),Z2067,Z2067⟩,⟨Z2780,Z6714,Z2780,Z2780⟩⟩,⟨⟨Z581,Z3885,Z7549,Z581⟩,⟨Z1403,(R (R (R Z4867 u8 8) u72 72) u127 127),Z1403,Z1403⟩,⟨Z2246,Z6081,Z2246,Z2246⟩,⟨(R u113 Z2933 113),Z6865,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u64 (R u60 Z3271 60) 64),Z7060,(R u1 Z36 1)⟩,⟨(R Z906 u20 20),Z4336,Z7815,(R Z906 u20 20)⟩,⟨(R u93 Z1581 93),Z5158,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2409 109),(R Z6318 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z290,Z3498,Z7243,Z290⟩,⟨Z1114,(R Z4706 u127 127),Z1114,Z1114⟩,⟨(R u109 Z1906 109),Z5608,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2602 113),Z6520,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z511,Z3719,(R Z7439 u80 80),Z511⟩,⟨(R u84 Z1245 84),(R (R Z4814 u8 8) u72 72),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u109 Z2122 109),Z5947,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2810,Z6748,Z2810,Z2810⟩⟩,⟨⟨Z607,(R (R Z4006 u8 8) u72 72),Z7628,Z607⟩,⟨(R u60 Z1429 60),(R (R Z4887 u8 8) u72 72),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2262 60),Z6122,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R Z2993 u124 124),Z6901,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3325,Z7082,(R Z87 u98 98)⟩,⟨(R u84 Z971 84),(R Z4420 u127 127),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5433,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R (R Z2486 u80 80) u128 128),Z6371,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R Z322 u8 8),Z3563,(R Z7300 u80 80),(R Z322 u8 8)⟩,⟨Z1148,(R (R Z4745 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1953,(R Z5681 u103 103),Z1953,Z1953⟩,⟨Z2681,Z6606,Z2681,Z2681⟩⟩,⟨⟨Z544,Z3773,(R Z7484 u80 80),Z544⟩,⟨Z1321,(R (R Z4831 u8 8) u72 72),Z1321,Z1321⟩,⟨Z2166,(R Z5992 u98 98),Z2166,Z2166⟩,⟨(R u64 Z2848 64),(R Z6786 u80 80),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z682,(R (R (R Z4048 u8 8) u72 72) u127 127),Z7676,Z682⟩,⟨(R u29 Z1473 29),Z4923,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2298 45),Z6170,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6939 u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3370,(R Z7135 u98 98),(R u65 Z126 65)⟩,⟨(R u84 Z1027 84),Z4516,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u35 (R Z1789 u33 33) 35),(R Z5473 u103 103),(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨(R u113 Z2515 113),Z6428,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3614,(R Z7355 u98 98),(R u65 Z441 65)⟩,⟨Z1186,(R (R Z4763 u8 8) u72 72),Z1186,Z1186⟩,⟨(R u35 Z1989 35),(R Z5742 u127 127),(R u35 Z1989 35),(R u35 Z1989 35)⟩,⟨Z2757,Z6664,Z2757,Z2757⟩⟩,⟨⟨Z565,Z3830,Z7515,Z565⟩,⟨Z1365,(R (R Z4849 u8 8) u72 72),Z1365,Z1365⟩,⟨Z2212,(R Z6042 u80 80),Z2212,Z2212⟩,⟨Z2870,Z6834,Z2870,Z2870⟩⟩,⟨⟨Z746,Z4124,Z7714,Z746⟩,⟨(R u93 Z1497 93),(R Z5001 u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2322 109),Z6214,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 (R u60 Z3065 60) 64),Z6960,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3206 u128 128),(R Z6997 u98 98),(R u65 Z23 65)⟩,⟨(R Z802 u8 8),Z4206,(R Z7752 u98 98),(R Z802 u8 8)⟩,⟨(R u93 Z1535 93),Z5062,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2364 109),Z6280,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3462,(R Z7199 u80 80),(R u65 Z226 65)⟩,⟨(R u93 Z1082 93),(R Z4636 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1861,Z5549,Z1861,Z1861⟩,⟨(R u113 Z2555 113),Z6485,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z498,Z3684,(R Z7409 u80 80),Z498⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z4801 u8 8) u72 72),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z5822 u103 103) u127 127),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2784,Z6718,Z2784,Z2784⟩⟩,⟨⟨Z585,(R (R Z3976 u8 8) u72 72),Z7571,Z585⟩,⟨Z1408,(R (R Z4871 u8 8) u72 72),Z1408,Z1408⟩,⟨(R u60 Z2250 60),Z6090,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z2949 60),Z6872,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u64 (R u60 Z3277 60) 64),Z7066,(R u1 Z40 1)⟩,⟨(R u84 Z922 84),Z4356,Z7821,(R u84 Z922 84)⟩,⟨(R u93 Z1593 93),(R Z5257 u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2450,(R Z6330 u80 80),Z2450,Z2450⟩⟩,⟨⟨(R Z295 u72 72),Z3505,(R Z7251 u98 98),(R Z295 u72 72)⟩,⟨Z1132,(R Z4732 u127 127),Z1132,Z1132⟩,⟨Z1925,Z5618,Z1925,Z1925⟩,⟨(R u113 Z2614 113),(R Z6542 u98 98),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z522,Z3733,(R (R Z7447 u80 80) u98 98),Z522⟩,⟨(R u29 Z1266 29),(R (R (R Z4818 u8 8) u72 72) u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2144,Z5966,Z2144,Z2144⟩,⟨(R Z2835 u127 127),Z6756,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4016 u8 8) u72 72),Z7636,(R Z614 u80 80)⟩,⟨(R u84 Z1441 84),(R (R Z4892 u8 8) u72 72),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2273,(R Z6131 u98 98),Z2273,Z2273⟩,⟨Z2997,Z6911,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3337,Z7087,(R u1 Z91 1)⟩,⟨Z988,Z4450,Z988,Z988⟩,⟨Z1723,Z5441,Z1723,Z1723⟩,⟨(R u49 Z2494 49),Z6386,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z343,Z3572,Z7308,Z343⟩,⟨Z1155,(R (R (R Z4750 u8 8) u72 72) u127 127),Z1155,Z1155⟩,⟨Z1966,(R Z5707 u127 127),Z1966,Z1966⟩,⟨(R u113 Z2714 113),Z6624,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z548,Z3799,(R Z7491 u98 98),Z548⟩,⟨Z1330,(R (R Z4836 u8 8) u72 72),Z1330,Z1330⟩,⟨Z2181,Z6006,Z2181,Z2181⟩,⟨Z2852,Z6798,Z2852,Z2852⟩⟩,⟨⟨Z694,Z4056,(R Z7689 u98 98),Z694⟩,⟨(R u93 Z1485 93),(R Z4936 u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2305 45),Z6182,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3051 u127 127),(R Z6943 u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3385,Z7159,(R (R Z162 u8 8) u20 20)⟩,⟨(R u84 Z1031 84),Z4532,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u35 Z1820 35),Z5479,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u113 Z2519 113),Z6438,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z459,Z3633,Z7373,Z459⟩,⟨Z1192,(R (R Z4769 u8 8) u72 72),Z1192,Z1192⟩,⟨(R u35 Z1995 35),(R Z5752 u127 127),(R u35 Z1995 35),(R u35 Z1995 35)⟩,⟨Z2764,Z6676,Z2764,Z2764⟩⟩,⟨⟨Z569,Z3861,(R Z7524 u98 98),Z569⟩,⟨Z1374,(R (R Z4853 u8 8) u72 72),Z1374,Z1374⟩,⟨Z2222,Z6053,Z2222,Z2222⟩,⟨Z2878,(R Z6840 u98 98),Z2878,Z2878⟩⟩,⟨⟨Z767,Z4138,Z7720,Z767⟩,⟨(R u29 Z1501 29),Z5012,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2328 109),Z6228,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 (R u60 Z3069 60) 64),Z6966,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 Z3216 64),Z7018,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4246,(R Z7760 u98 98),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1556 29),(R Z5107 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2385 45),Z6288,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z244,Z3467,Z7204,Z244⟩,⟨Z1095,Z4666,Z1095,Z1095⟩,⟨(R (R Z1866 u98 98) u99 99),(R Z5571 u127 127),(R (R Z1866 u98 98) u99 99),(R (R Z1866 u98 98) u99 99)⟩,⟨(R u49 Z2576 49),(R Z6496 u98 98),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z503,Z3691,(R (R Z7424 u80 80) u98 98),Z503⟩,⟨Z1229,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1229,Z1229⟩,⟨Z2083,(R Z5852 u127 127),Z2083,Z2083⟩,⟨Z2795,Z6724,Z2795,Z2795⟩⟩,⟨⟨Z593,(R (R Z3984 u8 8) u72 72),(R Z7590 u98 98),Z593⟩,⟨Z1412,(R (R (R Z4876 u8 8) u72 72) u103 103),Z1412,Z1412⟩,⟨(R u60 Z2254 60),Z6102,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z2962 60),(R Z6886 u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u64 (R u60 Z3282 60) 64),(R Z7071 u80 80),(R u1 Z44 1)⟩,⟨(R Z957 u20 20),Z4380,Z7828,(R Z957 u20 20)⟩,⟨(R u64 Z1624 64),Z5275,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u64 Z2455 64),(R Z6343 u80 80),(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨(R Z299 u72 72),Z3531,Z7266,(R Z299 u72 72)⟩,⟨Z1138,(R (R Z4737 u8 8) u72 72),Z1138,Z1138⟩,⟨Z1936,Z5653,Z1936,Z1936⟩,⟨(R u60 Z2645 60),(R Z6550 u98 98),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z531,Z3739,(R Z7462 u80 80),Z531⟩,⟨(R u93 Z1292 93),(R (R Z4822 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2154,Z5974,Z2154,Z2154⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6764 u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4028 u8 8) u72 72),(R Z7647 u98 98),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u84 Z1450 84),(R (R (R Z4897 u8 8) u72 72) u127 127),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2281,Z6146,Z2281,Z2281⟩,⟨(R u60 Z3005 60),(R Z6922 u98 98),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3352,Z7092,(R u35 (R u1 Z101 1) 35)⟩,⟨(R u84 Z1019 84),Z4472,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1735 u33 33),Z5455,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2507 113),Z6406,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3585,Z7314,(R (R Z350 u72 72) u103 103)⟩,⟨Z1165,(R (R Z4755 u8 8) u72 72),Z1165,Z1165⟩,⟨(R Z1973 u98 98),(R Z5716 u127 127),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2731,Z6638,Z2731,Z2731⟩⟩,⟨⟨Z556,Z3813,Z7501,Z556⟩,⟨Z1349,(R (R Z4840 u8 8) u72 72),Z1349,Z1349⟩,⟨(R Z2187 u98 98),Z6016,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2856,Z6818,Z2856,Z2856⟩⟩,⟨⟨Z715,Z4094,(R Z7694 u98 98),Z715⟩,⟨(R u93 Z1489 93),Z4970,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2314 109),Z6190,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u60 Z3056 60),Z6948,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3422,Z7167,(R (R Z166 u8 8) u20 20)⟩,⟨(R u84 Z1035 84),Z4553,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u35 Z1824 35),(R Z5524 u103 103),(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u49 Z2524 49),Z6452,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z475,Z3642,Z7386,Z475⟩,⟨Z1196,(R (R Z4773 u8 8) u72 72),Z1196,Z1196⟩,⟨Z2031,Z5770,Z2031,Z2031⟩,⟨Z2771,Z6682,Z2771,Z2771⟩⟩,⟨⟨Z573,Z3877,Z7540,Z573⟩,⟨Z1382,(R (R (R Z4858 u8 8) u72 72) u127 127),Z1382,Z1382⟩,⟨Z2238,Z6060,Z2238,Z2238⟩,⟨(R Z2888 u128 128),(R Z6845 u98 98),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z774 u80 80),Z4162,Z7727,(R Z774 u80 80)⟩,⟨(R u29 Z1506 29),Z5017,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2335 45),Z6246,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6976,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u109 (R u93 Z3150 93) 109),Z6984,(R u1 Z5 1)⟩,⟨Z784,Z4184,(R Z7743 u98 98),Z784⟩,⟨(R u93 Z1528 93),(R Z5030 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2356 109),Z6262,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3451,Z7181,(R u84 Z183 84)⟩,⟨(R u84 Z1040 84),Z4584,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1830,Z5533,Z1830,Z1830⟩,⟨(R u49 Z2530 49),Z6468,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z486,Z3651,(R Z7399 u80 80),Z486⟩,⟨Z1201,(R (R Z4778 u8 8) u72 72),Z1201,Z1201⟩,⟨(R Z2053 u8 8),(R Z5778 u127 127),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2777,Z6701,Z2777,Z2777⟩⟩,⟨⟨Z578,Z3882,Z7546,Z578⟩,⟨Z1395,(R (R Z4863 u8 8) u72 72),Z1395,Z1395⟩,⟨Z2243,Z6075,Z2243,Z2243⟩,⟨(R u113 Z2921 113),Z6861,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 Z3268 64),Z7032,(R u65 Z32 65)⟩,⟨Z901,Z4328,Z7808,Z901⟩,⟨(R u29 Z1568 29),(R Z5147 u127 127),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2396 45),(R Z6306 u80 80),(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨(R Z270 u8 8),Z3491,Z7235,(R Z270 u8 8)⟩,⟨Z1108,(R Z4692 u127 127),Z1108,Z1108⟩,⟨(R u45 Z1873 45),Z5601,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 (R u35 Z2589 35) 49),Z6514,(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩⟩,⟨⟨Z508,Z3715,(R (R Z7434 u80 80) u98 98),Z508⟩,⟨(R u84 Z1238 84),(R (R Z4811 u8 8) u72 72),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u109 Z2115 109),Z5899,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2805,Z6742,Z2805,Z2805⟩⟩,⟨⟨Z601,(R (R Z3998 u8 8) u72 72),Z7615,Z601⟩,⟨(R u60 Z1420 60),(R (R (R (R Z4882 u8 8) u72 72) u103 103) u127 127),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2259 60),Z6115,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z2989,Z6896,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3319,(R Z7078 u80 80),(R u65 Z66 65)⟩,⟨(R u84 Z968 84),(R Z4392 u103 103),Z7844,(R u84 Z968 84)⟩,⟨(R Z1654 u128 128),(R Z5312 u127 127),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2483 u80 80),(R Z6362 u98 98),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z317,Z3547,Z7285,Z317⟩,⟨Z1144,(R (R Z4742 u8 8) u72 72),Z1144,Z1144⟩,⟨Z1945,Z5666,Z1945,Z1945⟩,⟨(R u84 Z2670 84),(R Z6560 u98 98),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z541,Z3763,(R Z7472 u80 80),Z541⟩,⟨Z1309,(R (R Z4828 u8 8) u72 72),Z1309,Z1309⟩,⟨Z2160,Z5986,Z2160,Z2160⟩,⟨(R u64 Z2845 64),(R Z6782 u80 80),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4042 u8 8) u72 72),Z7669,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1468 29),Z4910,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2293 u124 124),Z6158,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3041,(R Z6934 u80 80),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3365,Z7116,(R u65 Z116 65)⟩,⟨(R u84 Z1024 84),Z4506,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u35 Z1783 35),Z5466,(R u35 Z1783 35),(R u35 Z1783 35)⟩,⟨(R u113 Z2512 113),Z6420,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z429,Z3595,Z7346,Z429⟩,⟨Z1177,(R (R (R Z4760 u8 8) u72 72) u103 103),Z1177,Z1177⟩,⟨(R u35 Z1983 35),(R (R Z5731 u103 103) u127 127),(R u35 Z1983 35),(R u35 Z1983 35)⟩,⟨Z2754,Z6658,Z2754,Z2754⟩⟩,⟨⟨Z562,Z3823,Z7509,Z562⟩,⟨Z1358,(R (R Z4845 u8 8) u72 72),Z1358,Z1358⟩,⟨(R u35 Z2198 35),Z6030,(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨Z2863,(R Z6829 u98 98),Z2863,Z2863⟩⟩,⟨⟨Z722,(R Z4118 u127 127),Z7709,Z722⟩,⟨(R u93 Z1494 93),Z4981,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2319 109),Z6208,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 Z3061 60),Z6954,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3183,(R Z6994 u98 98),(R u65 Z20 65)⟩,⟨Z793,Z4196,(R Z7749 u98 98),Z793⟩,⟨(R u93 Z1532 93),Z5036,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2361 109),Z6272,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3456,(R Z7195 u80 80),(R u1 Z195 1)⟩,⟨(R u93 Z1070 93),Z4608,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,(R Z5541 u127 127),Z1834,Z1834⟩,⟨(R u113 Z2550 113),Z6478,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z492,Z3675,(R Z7404 u80 80),Z492⟩,⟨Z1216,(R (R (R Z4783 u8 8) u72 72) u127 127),Z1216,Z1216⟩,⟨Z2070,(R (R Z5795 u103 103) u127 127),Z2070,Z2070⟩,⟨Z2781,Z6715,Z2781,Z2781⟩⟩,⟨⟨Z582,Z3886,Z7555,Z582⟩,⟨Z1404,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1404,Z1404⟩,⟨Z2247,Z6082,Z2247,Z2247⟩,⟨(R u113 Z2934 113),Z6866,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u64 Z3272 64),Z7061,(R u1 Z37 1)⟩,⟨(R Z907 u20 20),(R Z4338 u103 103),Z7818,(R Z907 u20 20)⟩,⟨(R u93 Z1582 93),(R Z5192 u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2412 109),(R Z6322 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z291,Z3500,Z7245,Z291⟩,⟨Z1119,(R Z4708 u127 127),Z1119,Z1119⟩,⟨(R u109 Z1917 109),Z5610,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2603 113),Z6524,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z512,Z3722,(R Z7442 u80 80),Z512⟩,⟨(R Z1251 u72 72),(R (R Z4815 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u109 Z2128 109),Z5954,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2817,(R Z6749 u80 80),Z2817,Z2817⟩⟩,⟨⟨Z611,(R (R Z4008 u8 8) u72 72),Z7630,Z611⟩,⟨(R u60 Z1432 60),(R (R (R Z4888 u8 8) u72 72) u127 127),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2264,Z6126,Z2264,Z2264⟩,⟨(R Z2994 u124 124),(R Z6902 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3328,Z7083,Z88⟩,⟨(R u84 Z972 84),Z4422,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5434,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6374,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨(R Z323 u8 8),Z3564,(R Z7304 u80 80),(R Z323 u8 8)⟩,⟨Z1149,(R (R Z4746 u8 8) u72 72),Z1149,Z1149⟩,⟨Z1954,Z5694,Z1954,Z1954⟩,⟨(R u49 Z2682 49),Z6610,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z545,Z3793,(R Z7486 u80 80),Z545⟩,⟨Z1322,(R (R Z4832 u8 8) u72 72),Z1322,Z1322⟩,⟨Z2174,Z5998,Z2174,Z2174⟩,⟨(R u64 Z2849 64),(R Z6787 u80 80),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z685,Z4050,Z7680,Z685⟩,⟨(R u29 Z1477 29),Z4926,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2299 45),Z6172,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6940 u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3373,Z7148,(R u65 Z128 65)⟩,⟨(R u84 Z1028 84),Z4520,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u35 (R Z1791 u33 33) 35),Z5474,(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨(R u113 Z2516 113),Z6430,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3615,(R Z7356 u98 98),(R u65 Z446 65)⟩,⟨Z1187,(R (R Z4764 u8 8) u72 72),Z1187,Z1187⟩,⟨(R u35 Z1990 35),Z5745,(R u35 Z1990 35),(R u35 Z1990 35)⟩,⟨Z2759,Z6666,Z2759,Z2759⟩⟩,⟨⟨Z566,Z3837,Z7516,Z566⟩,⟨Z1368,(R (R Z4850 u8 8) u72 72),Z1368,Z1368⟩,⟨Z2218,(R Z6044 u80 80),Z2218,Z2218⟩,⟨Z2872,Z6835,Z2872,Z2872⟩⟩,⟨⟨Z747,Z4132,Z7715,Z747⟩,⟨(R u93 Z1498 93),Z5002,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2323 109),Z6218,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u60 Z3066 60),(R Z6961 u98 98),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3207 u128 128),(R Z6999 u98 98),(R u65 Z24 65)⟩,⟨(R Z803 u8 8),Z4212,(R Z7754 u98 98),(R Z803 u8 8)⟩,⟨(R u93 Z1536 93),(R Z5072 u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2365 109),Z6284,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3463,(R Z7200 u80 80),(R u65 Z227 65)⟩,⟨(R u93 Z1083 93),(R Z4644 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1862,(R Z5550 u127 127),Z1862,Z1862⟩,⟨(R u113 Z2557 113),Z6486,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z500,Z3688,(R Z7411 u80 80),Z500⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R Z4802 u8 8) u72 72),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5824 u103 103),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2785,Z6719,Z2785,Z2785⟩⟩,⟨⟨Z588,(R (R Z3978 u8 8) u72 72),Z7575,Z588⟩,⟨Z1409,(R (R Z4872 u8 8) u72 72),Z1409,Z1409⟩,⟨Z2251,Z6092,Z2251,Z2251⟩,⟨Z2956,Z6874,Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u64 Z3278 64),(R Z7068 u80 80),(R u1 Z41 1)⟩,⟨(R u84 Z923 84),Z4364,Z7823,(R u84 Z923 84)⟩,⟨Z1606,Z5264,Z1606,Z1606⟩,⟨(R u64 Z2452 64),(R Z6334 u80 80),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R Z296 u72 72),Z3506,(R Z7252 u98 98),(R Z296 u72 72)⟩,⟨Z1133,(R (R Z4733 u8 8) u72 72),Z1133,Z1133⟩,⟨Z1931,Z5648,Z1931,Z1931⟩,⟨(R u113 Z2616 113),(R Z6544 u98 98),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z525,Z3735,(R (R Z7448 u80 80) u98 98),Z525⟩,⟨(R u29 Z1267 29),(R (R Z4819 u8 8) u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2145,Z5968,Z2145,Z2145⟩,⟨(R Z2836 u103 103),Z6757,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z616 u80 80),(R (R (R Z4018 u8 8) u72 72) u103 103),Z7640,(R Z616 u80 80)⟩,⟨(R u84 Z1444 84),(R (R (R Z4893 u8 8) u72 72) u127 127),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2275,(R Z6132 u98 98),Z2275,Z2275⟩,⟨(R Z2998 u124 124),Z6914,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3339,Z7088,(R u35 (R u1 Z92 1) 35)⟩,⟨(R u84 Z1016 84),Z4456,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1729,(R Z5442 u127 127),Z1729,Z1729⟩,⟨(R u49 Z2498 49),Z6390,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3574,(R Z7310 u98 98),(R Z347 u72 72)⟩,⟨Z1156,(R (R Z4751 u8 8) u72 72),Z1156,Z1156⟩,⟨Z1970,(R Z5709 u103 103),Z1970,Z1970⟩,⟨(R u113 Z2719 113),Z6630,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z550,Z3800,Z7493,Z550⟩,⟨Z1343,(R (R (R Z4837 u8 8) u72 72) u127 127),Z1343,Z1343⟩,⟨(R Z2183 u98 98),Z6008,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2853,Z6799,Z2853,Z2853⟩⟩,⟨⟨Z695,Z4065,(R Z7690 u98 98),Z695⟩,⟨(R u93 Z1486 93),Z4957,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2306 45),Z6184,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z6944 u80 80),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3408,Z7161,(R Z163 u8 8)⟩,⟨(R u84 Z1032 84),Z4536,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u35 Z1821 35),(R Z5493 u127 127),(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u113 Z2521 113),Z6440,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z466,Z3635,Z7375,Z466⟩,⟨Z1193,(R (R Z4770 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u35 Z1996 35),Z5754,(R u35 Z1996 35),(R u35 Z1996 35)⟩,⟨Z2768,Z6678,Z2768,Z2768⟩⟩,⟨⟨Z570,Z3866,(R Z7525 u98 98),Z570⟩,⟨Z1375,(R (R Z4854 u8 8) u72 72),Z1375,Z1375⟩,⟨Z2225,Z6054,Z2225,Z2225⟩,⟨Z2879,(R Z6841 u98 98),Z2879,Z2879⟩⟩,⟨⟨(R Z771 u80 80),Z4148,Z7721,(R Z771 u80 80)⟩,⟨(R u29 Z1502 29),(R Z5013 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2330 45),(R Z6234 u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 (R u60 Z3070 60) 64),Z6971,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3237,Z7022,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4250 u127 127),(R Z7761 u98 98),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1564 29),Z5117,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2386 45),(R Z6294 u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z247,Z3471,Z7207,Z247⟩,⟨Z1096,(R Z4670 u127 127),Z1096,Z1096⟩,⟨(R (R Z1867 u98 98) u99 99),Z5573,(R (R Z1867 u98 98) u99 99),(R (R Z1867 u98 98) u99 99)⟩,⟨(R u49 (R u35 Z2578 35) 49),Z6502,(R u49 (R u35 Z2578 35) 49),(R u49 (R u35 Z2578 35) 49)⟩⟩,⟨⟨Z504,Z3696,(R Z7428 u80 80),Z504⟩,⟨Z1231,(R (R Z4806 u8 8) u72 72),Z1231,Z1231⟩,⟨(R u45 Z2084 45),(R Z5859 u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2796,Z6725,Z2796,Z2796⟩⟩,⟨⟨Z594,(R (R Z3990 u8 8) u72 72),(R Z7595 u98 98),Z594⟩,⟨Z1413,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1413,Z1413⟩,⟨Z2255,Z6106,Z2255,Z2255⟩,⟨Z2965,Z6887,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u64 (R u60 Z3283 60) 64),(R (R Z7072 u80 80) u98 98),(R u1 Z45 1)⟩,⟨(R Z959 u20 20),Z4382,Z7830,(R Z959 u20 20)⟩,⟨(R u64 Z1625 64),(R Z5276 u127 127),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2457,(R Z6344 u80 80),Z2457,Z2457⟩⟩,⟨⟨Z300,Z3540,Z7275,Z300⟩,⟨Z1139,(R (R Z4738 u8 8) u72 72),Z1139,Z1139⟩,⟨Z1937,(R Z5655 u103 103),Z1937,Z1937⟩,⟨(R Z2651 u20 20),(R Z6552 u98 98),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z533,Z3741,(R Z7463 u80 80),Z533⟩,⟨(R u93 Z1293 93),(R (R Z4824 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2156,Z5978,Z2156,Z2156⟩,⟨Z2840,Z6766,Z2840,Z2840⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4032 u8 8) u72 72),(R Z7650 u98 98),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1451,(R (R Z4899 u8 8) u72 72),Z1451,Z1451⟩,⟨Z2283,Z6148,Z2283,Z2283⟩,⟨(R u60 Z3006 60),Z6926,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3353,Z7093,(R u1 Z102 1)⟩,⟨(R u84 Z1020 84),Z4476,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1736 u33 33),(R Z5456 u103 103),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2508 113),Z6408,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3586,Z7329,(R (R Z351 u72 72) u103 103)⟩,⟨Z1167,(R (R Z4756 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1974,(R Z5717 u103 103),Z1974,Z1974⟩,⟨Z2734,Z6644,Z2734,Z2734⟩⟩,⟨⟨Z557,Z3816,(R Z7502 u98 98),Z557⟩,⟨Z1353,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1353,Z1353⟩,⟨(R Z2188 u98 98),Z6018,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u64 Z2857 64),(R Z6819 u98 98),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z718 u80 80),Z4104,(R Z7695 u98 98),(R Z718 u80 80)⟩,⟨(R u93 Z1490 93),(R Z4971 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2315 109),Z6192,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 (R u60 Z3057 60) 64),(R Z6949 u98 98),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3427,Z7168,(R (R Z167 u8 8) u20 20)⟩,⟨(R u84 Z1036 84),Z4556,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u35 Z1825 35),Z5526,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u49 Z2525 49),(R Z6454 u98 98),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z477,Z3644,Z7390,Z477⟩,⟨Z1197,(R (R Z4774 u8 8) u72 72),Z1197,Z1197⟩,⟨Z2032,Z5772,Z2032,Z2032⟩,⟨Z2773,Z6683,Z2773,Z2773⟩⟩,⟨⟨Z574,Z3878,Z7541,Z574⟩,⟨Z1383,(R (R Z4859 u8 8) u72 72),Z1383,Z1383⟩,⟨(R Z2239 u99 99),(R Z6062 u98 98),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R Z2891 u128 128),(R Z6846 u98 98),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z778,Z4168,Z7728,Z778⟩,⟨(R u29 Z1508 29),Z5019,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2336 45),Z6248,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6977,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u109 (R u93 Z3151 93) 109),Z6986,(R u1 Z8 1)⟩,⟨Z787,(R Z4186 u127 127),(R Z7745 u98 98),Z787⟩,⟨(R u93 Z1529 93),(R Z5032 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2357 109),Z6266,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3452,(R Z7188 u80 80),(R u84 Z187 84)⟩,⟨(R u84 Z1041 84),(R Z4588 u127 127),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1831,Z5535,Z1831,Z1831⟩,⟨(R u49 Z2531 49),Z6470,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z488,Z3665,(R Z7400 u80 80),Z488⟩,⟨Z1203,(R (R Z4779 u8 8) u72 72),Z1203,Z1203⟩,⟨(R Z2055 u8 8),Z5781,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2778,Z6704,Z2778,Z2778⟩⟩,⟨⟨Z579,Z3883,Z7547,Z579⟩,⟨Z1396,(R (R Z4864 u8 8) u72 72),Z1396,Z1396⟩,⟨Z2244,Z6078,Z2244,Z2244⟩,⟨(R u113 Z2927 113),Z6863,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 (R u60 Z3269 60) 64),Z7039,(R u65 Z34 65)⟩,⟨(R Z904 u20 20),Z4332,Z7810,(R Z904 u20 20)⟩,⟨(R u29 Z1569 29),Z5148,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2397 45),(R (R Z6310 u80 80) u98 98),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z281,Z3495,(R Z7238 u98 98),Z281⟩,⟨Z1111,Z4702,Z1111,Z1111⟩,⟨(R u45 Z1886 45),Z5606,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2590 49),Z6516,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z509,Z3716,(R Z7437 u80 80),Z509⟩,⟨(R u84 Z1240 84),(R (R (R Z4812 u8 8) u72 72) u127 127),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u109 Z2116 109),Z5935,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2807,Z6744,Z2807,Z2807⟩⟩,⟨⟨Z605,(R (R Z4002 u8 8) u72 72),Z7621,Z605⟩,⟨(R u60 Z1423 60),(R (R Z4884 u8 8) u72 72),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2260,Z6118,Z2260,Z2260⟩,⟨Z2990,Z6897,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3320,(R Z7079 u80 80),(R u65 Z67 65)⟩,⟨(R u84 Z969 84),Z4408,Z7846,(R u84 Z969 84)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5422,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6369,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z320,Z3550,(R Z7296 u80 80),Z320⟩,⟨Z1145,(R (R (R Z4743 u8 8) u72 72) u103 103),Z1145,Z1145⟩,⟨Z1946,Z5668,Z1946,Z1946⟩,⟨(R u84 Z2673 84),(R Z6562 u98 98),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z542,Z3765,(R Z7477 u80 80),Z542⟩,⟨Z1315,(R (R Z4829 u8 8) u72 72),Z1315,Z1315⟩,⟨Z2162,Z5988,Z2162,Z2162⟩,⟨Z2846,(R (R Z6783 u80 80) u98 98),Z2846,Z2846⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4044 u8 8) u72 72),Z7670,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1469 29),Z4911,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2294 u124 124),Z6162,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3045,(R (R Z6936 u80 80) u98 98),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3366,(R Z7130 u98 98),(R u65 Z117 65)⟩,⟨(R u84 Z1025 84),(R Z4510 u127 127),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u35 (R Z1787 u33 33) 35),Z5467,(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,⟨(R u113 Z2513 113),Z6424,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3596,Z7351,(R u65 Z434 65)⟩,⟨Z1180,(R (R Z4761 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u35 Z1984 35),Z5736,(R u35 Z1984 35),(R u35 Z1984 35)⟩,⟨Z2755,Z6660,Z2755,Z2755⟩⟩,⟨⟨Z563,Z3825,(R Z7512 u98 98),Z563⟩,⟨Z1360,(R (R Z4847 u8 8) u72 72),Z1360,Z1360⟩,⟨(R u35 Z2204 35),Z6034,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨Z2867,Z6832,Z2867,Z2867⟩⟩,⟨⟨Z724,(R Z4120 u127 127),Z7712,Z724⟩,⟨(R u93 Z1495 93),Z4991,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2320 109),Z6210,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 (R u60 Z3063 60) 64),Z6956,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3202,(R Z6995 u98 98),(R u65 Z21 65)⟩,⟨Z796,Z4198,(R Z7750 u98 98),Z796⟩,⟨(R u93 Z1533 93),(R Z5041 u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2362 109),Z6274,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z218,Z3458,(R Z7196 u80 80),Z218⟩,⟨(R u93 Z1076 93),(R Z4618 u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1837,(R Z5543 u103 103),Z1837,Z1837⟩,⟨(R u113 Z2552 113),Z6482,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z496,Z3679,(R Z7405 u80 80),Z496⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z4799 u8 8) u72 72),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2073,(R Z5810 u127 127),Z2073,Z2073⟩,⟨Z2782,(R Z6716 u80 80),Z2782,Z2782⟩⟩,⟨⟨Z583,Z3892,Z7557,Z583⟩,⟨Z1406,(R (R Z4869 u8 8) u72 72),Z1406,Z1406⟩,⟨(R u60 Z2248 60),Z6086,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z2942,Z6867,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u64 (R u60 Z3275 60) 64),Z7064,(R u1 Z38 1)⟩,⟨(R u84 Z920 84),(R Z4340 u103 103),Z7819,(R u84 Z920 84)⟩,⟨(R u93 Z1590 93),Z5213,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2421 109),(R Z6326 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z293,Z3501,(R Z7249 u98 98),Z293⟩,⟨Z1122,(R Z4720 u127 127),Z1122,Z1122⟩,⟨(R Z1920 u103 103),Z5615,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2605 113),Z6528,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z518,Z3724,(R (R Z7445 u80 80) u98 98),Z518⟩,⟨Z1254,(R (R Z4816 u8 8) u72 72),Z1254,Z1254⟩,⟨Z2133,Z5958,Z2133,Z2133⟩,⟨Z2820,Z6753,Z2820,Z2820⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4010 u8 8) u72 72),(R Z7633 u98 98),(R Z612 u80 80)⟩,⟨(R Z1434 u20 20),(R (R Z4889 u8 8) u72 72),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2269,Z6128,Z2269,Z2269⟩,⟨(R Z2995 u124 124),Z6905,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3333,Z7084,(R u1 Z89 1)⟩,⟨Z979,Z4436,Z979,Z979⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5436,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2490 49),Z6378,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z325 u8 8),Z3566,(R Z7305 u80 80),(R Z325 u8 8)⟩,⟨Z1153,(R (R Z4747 u8 8) u72 72),Z1153,Z1153⟩,⟨Z1960,(R Z5697 u127 127),Z1960,Z1960⟩,⟨(R u113 Z2708 113),Z6614,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z546,Z3794,Z7489,Z546⟩,⟨Z1323,(R (R Z4833 u8 8) u72 72),Z1323,Z1323⟩,⟨Z2175,Z6002,Z2175,Z2175⟩,⟨Z2850,(R Z6788 u80 80),Z2850,Z2850⟩⟩,⟨⟨Z686,Z4052,Z7683,Z686⟩,⟨(R u29 Z1483 29),Z4927,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2302 45),(R Z6174 u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3049 u124 124),(R Z6941 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3375,Z7152,(R Z139 u99 99)⟩,⟨(R u84 Z1029 84),(R Z4524 u103 103),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1818,Z5476,Z1818,Z1818⟩,⟨(R u113 Z2517 113),Z6434,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3620,(R Z7360 u98 98),(R u65 Z447 65)⟩,⟨Z1190,(R (R Z4766 u8 8) u72 72),Z1190,Z1190⟩,⟨Z1993,(R Z5746 u127 127),Z1993,Z1993⟩,⟨Z2760,Z6668,Z2760,Z2760⟩⟩,⟨⟨Z567,Z3840,Z7517,Z567⟩,⟨Z1369,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1369,Z1369⟩,⟨Z2219,Z6046,Z2219,Z2219⟩,⟨Z2873,Z6836,Z2873,Z2873⟩⟩,⟨⟨Z748,Z4134,Z7716,Z748⟩,⟨(R u93 Z1499 93),Z5010,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2324 109),Z6222,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u60 Z3067 60),Z6964,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3208 u128 128),Z7016,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4220,(R Z7756 u98 98),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1553,Z5092,Z1553,Z1553⟩,⟨Z2382,Z6286,Z2382,Z2382⟩⟩,⟨⟨(R u65 Z232 65),Z3464,Z7202,(R u65 Z232 65)⟩,⟨(R u93 Z1088 93),(R (R Z4648 u103 103) u127 127),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1863,(R Z5560 u103 103),Z1863,Z1863⟩,⟨(R Z2574 u98 98),Z6488,(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨Z501,Z3689,(R Z7419 u80 80),Z501⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R Z4803 u8 8) u72 72),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z5827 u103 103) u127 127),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2786,Z6720,Z2786,Z2786⟩⟩,⟨⟨Z590,(R (R Z3980 u8 8) u72 72),Z7576,Z590⟩,⟨Z1410,(R (R Z4874 u8 8) u72 72),Z1410,Z1410⟩,⟨(R u60 Z2252 60),Z6094,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z2958 60),Z6876,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u64 Z3279 64),(R Z7069 u80 80),(R u1 Z42 1)⟩,⟨Z934,(R Z4368 u127 127),Z7824,Z934⟩,⟨Z1620,Z5266,Z1620,Z1620⟩,⟨Z2453,(R Z6340 u80 80),Z2453,Z2453⟩⟩,⟨⟨(R Z297 u72 72),Z3527,(R Z7254 u98 98),(R Z297 u72 72)⟩,⟨Z1134,(R (R Z4734 u8 8) u72 72),Z1134,Z1134⟩,⟨Z1934,(R Z5649 u127 127),Z1934,Z1934⟩,⟨(R Z2626 u99 99),(R Z6546 u98 98),(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z528,Z3737,(R (R Z7449 u80 80) u98 98),Z528⟩,⟨(R u93 Z1281 93),(R (R Z4820 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2150,(R Z5970 u80 80),Z2150,Z2150⟩,⟨(R (R Z2837 u103 103) u127 127),Z6758,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R Z617 u80 80),(R (R (R Z4020 u8 8) u72 72) u103 103),(R Z7645 u98 98),(R Z617 u80 80)⟩,⟨Z1445,(R (R Z4894 u8 8) u72 72),Z1445,Z1445⟩,⟨Z2277,Z6138,Z2277,Z2277⟩,⟨Z2999,Z6915,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3341,Z7089,(R u1 Z99 1)⟩,⟨(R u84 Z1017 84),Z4462,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1730,Z5445,Z1730,Z1730⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6402,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3575,Z7312,(R (R Z348 u72 72) u103 103)⟩,⟨Z1158,(R (R Z4753 u8 8) u72 72),Z1158,Z1158⟩,⟨(R Z1971 u98 98),Z5713,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u113 Z2720 113),Z6632,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z551,Z3810,Z7494,Z551⟩,⟨Z1347,(R (R Z4838 u8 8) u72 72),Z1347,Z1347⟩,⟨(R Z2184 u98 98),Z6010,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u64 Z2854 64),Z6811,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z696,Z4070,(R Z7691 u98 98),Z696⟩,⟨(R u93 Z1487 93),(R Z4965 u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2312 45),Z6186,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u60 Z3054 60),Z6946,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3410,Z7163,(R (R Z164 u8 8) u20 20)⟩,⟨(R u84 Z1033 84),Z4540,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u35 Z1822 35),Z5504,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨Z2522,Z6444,Z2522,Z2522⟩⟩,⟨⟨Z471,Z3639,Z7377,Z471⟩,⟨Z1194,(R (R Z4771 u8 8) u72 72),Z1194,Z1194⟩,⟨Z2001,Z5759,Z2001,Z2001⟩,⟨Z2769,Z6680,Z2769,Z2769⟩⟩,⟨⟨Z571,Z3868,(R Z7529 u98 98),Z571⟩,⟨Z1377,(R (R Z4855 u8 8) u72 72),Z1377,Z1377⟩,⟨(R Z2236 u99 99),Z6055,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z2882,(R Z6842 u98 98),Z2882,Z2882⟩⟩,⟨⟨(R Z772 u80 80),Z4152,Z7723,(R Z772 u80 80)⟩,⟨(R u29 Z1503 29),Z5014,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2331 45),Z6242,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 (R u60 Z3071 60) 64),(R Z6972 u98 98),(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u64 (R u60 Z3265 60) 64),Z7023,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4252 u127 127),Z7797,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1565 29),Z5118,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2393 45),(R Z6298 u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z255,Z3475,Z7209,Z255⟩,⟨Z1101,(R Z4672 u127 127),Z1101,Z1101⟩,⟨(R (R Z1868 u98 98) u99 99),(R Z5576 u127 127),(R (R Z1868 u98 98) u99 99),(R (R Z1868 u98 98) u99 99)⟩,⟨(R u49 Z2579 49),Z6508,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z505,Z3707,(R Z7429 u80 80),Z505⟩,⟨(R u84 Z1232 84),(R (R Z4807 u8 8) u72 72),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u45 Z2089 45),(R Z5868 u127 127),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2797,Z6726,Z2797,Z2797⟩⟩,⟨⟨Z595,(R (R Z3992 u8 8) u72 72),Z7612,Z595⟩,⟨Z1414,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1414,Z1414⟩,⟨(R u60 Z2256 60),(R Z6110 u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z2978,Z6889,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u64 Z3288 64),(R Z7074 u80 80),(R u65 Z62 65)⟩,⟨(R Z960 u20 20),Z4384,Z7835,(R Z960 u20 20)⟩,⟨(R u64 Z1626 64),(R Z5302 u127 127),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2466,Z6350,Z2466,Z2466⟩⟩,⟨⟨Z314,Z3542,Z7278,Z314⟩,⟨Z1140,(R (R Z4739 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1940,Z5656,Z1940,Z1940⟩,⟨(R u84 Z2661 84),(R Z6554 u98 98),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z534,Z3756,(R Z7464 u80 80),Z534⟩,⟨(R u93 Z1299 93),(R (R (R Z4825 u8 8) u72 72) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2157,Z5980,Z2157,Z2157⟩,⟨Z2841,Z6768,Z2841,Z2841⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4033 u8 8) u72 72),Z7660,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u84 Z1453 84),(R (R (R Z4900 u8 8) u72 72) u127 127),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2286,Z6150,Z2286,Z2286⟩,⟨(R u60 Z3009 60),Z6930,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3355,Z7100,(R u35 (R u1 Z103 1) 35)⟩,⟨(R u84 Z1021 84),Z4492,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1737 u33 33),Z5457,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u113 Z2509 113),(R Z6410 u98 98),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3589,Z7330,(R Z352 u103 103)⟩,⟨Z1170,(R (R Z4757 u8 8) u72 72),Z1170,Z1170⟩,⟨(R Z1975 u98 98),Z5720,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2748,Z6648,Z2748,Z2748⟩⟩,⟨⟨Z559,Z3818,Z7504,Z559⟩,⟨Z1354,(R (R Z4842 u8 8) u72 72),Z1354,Z1354⟩,⟨Z2189,Z6020,Z2189,Z2189⟩,⟨(R u64 Z2858 64),Z6822,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z719 u80 80),Z4108,Z7705,(R Z719 u80 80)⟩,⟨(R u93 Z1491 93),(R Z4978 u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2316 109),(R Z6194 u98 98),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 (R u60 Z3058 60) 64),Z6951,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3432,Z7170,(R u84 Z175 84)⟩,⟨(R u84 Z1037 84),(R Z4558 u103 103),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u35 Z1826 35),Z5528,(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨(R u49 Z2526 49),(R Z6456 u98 98),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z478,Z3645,Z7393,Z478⟩,⟨Z1198,(R (R Z4775 u8 8) u72 72),Z1198,Z1198⟩,⟨Z2033,(R Z5773 u127 127),Z2033,Z2033⟩,⟨Z2774,Z6684,Z2774,Z2774⟩⟩,⟨⟨Z575,Z3879,Z7542,Z575⟩,⟨Z1386,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1386,Z1386⟩,⟨(R Z2240 u99 99),(R Z6064 u98 98),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R Z2892 u128 128),Z6856,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z780,Z4170,Z7730,Z780⟩,⟨(R u29 Z1509 29),(R Z5020 u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2337 45),Z6252,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6979,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3158,Z6987,(R (R u1 Z18 1) u33 33)⟩,⟨Z789,(R Z4188 u127 127),(R Z7746 u98 98),Z789⟩,⟨(R u93 Z1530 93),(R Z5034 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2358 109),Z6268,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3454,(R Z7190 u80 80),(R Z189 u72 72)⟩,⟨(R u29 Z1044 29),(R Z4590 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1832,Z5536,Z1832,Z1832⟩,⟨(R u49 Z2532 49),Z6472,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z489,Z3672,(R (R Z7401 u80 80) u98 98),Z489⟩,⟨Z1205,(R (R Z4780 u8 8) u72 72),Z1205,Z1205⟩,⟨(R Z2056 u8 8),Z5784,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2779,Z6713,Z2779,Z2779⟩⟩,⟨⟨Z580,Z3884,Z7548,Z580⟩,⟨Z1400,(R (R Z4866 u8 8) u72 72),Z1400,Z1400⟩,⟨(R u60 Z2245 60),Z6080,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u113 Z2928 113),Z6864,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨Z35,(R u64 (R u60 Z3270 60) 64),Z7054,Z35⟩,⟨(R Z905 u20 20),Z4334,Z7813,(R Z905 u20 20)⟩,⟨(R u93 Z1580 93),Z5150,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2398 45),(R (R Z6312 u80 80) u98 98),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z282,Z3496,Z7241,Z282⟩,⟨Z1112,Z4704,Z1112,Z1112⟩,⟨(R Z1894 u33 33),(R Z5607 u127 127),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u49 (R u35 Z2591 35) 49),Z6518,(R u49 (R u35 Z2591 35) 49),(R u49 (R u35 Z2591 35) 49)⟩⟩,⟨⟨Z510,Z3718,(R Z7438 u80 80),Z510⟩,⟨Z1242,(R (R Z4813 u8 8) u72 72),Z1242,Z1242⟩,⟨(R u109 Z2121 109),Z5939,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2809,Z6745,Z2809,Z2809⟩⟩,⟨⟨Z606,(R (R Z4004 u8 8) u72 72),Z7625,Z606⟩,⟨(R u60 Z1426 60),(R (R Z4885 u8 8) u72 72),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2261 60),Z6120,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z2991,Z6899,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3321,(R Z7080 u80 80),(R u65 Z69 65)⟩,⟨(R u84 Z970 84),Z4416,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5423 u103 103),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6370,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R Z321 u8 8),Z3551,(R (R Z7297 u80 80) u98 98),(R Z321 u8 8)⟩,⟨Z1147,(R (R Z4744 u8 8) u72 72),Z1147,Z1147⟩,⟨Z1948,(R Z5671 u127 127),Z1948,Z1948⟩,⟨(R Z2675 u124 124),(R Z6564 u98 98),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z543,Z3767,(R Z7481 u80 80),Z543⟩,⟨Z1318,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1318,Z1318⟩,⟨Z2165,(R Z5990 u98 98),Z2165,Z2165⟩,⟨Z2847,(R Z6785 u80 80),Z2847,Z2847⟩⟩,⟨⟨Z671,(R (R (R Z4046 u8 8) u72 72) u127 127),Z7671,Z671⟩,⟨(R u29 Z1470 29),(R Z4920 u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2297 45),Z6164,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6938 u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3368,(R Z7133 u98 98),(R u65 Z125 65)⟩,⟨(R u84 Z1026 84),(R Z4512 u127 127),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u35 (R Z1788 u33 33) 35),Z5471,(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,⟨(R u113 Z2514 113),Z6426,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3613,(R Z7354 u98 98),(R u65 Z440 65)⟩,⟨Z1184,(R (R Z4762 u8 8) u72 72),Z1184,Z1184⟩,⟨Z1987,(R Z5737 u127 127),Z1987,Z1987⟩,⟨Z2756,Z6662,Z2756,Z2756⟩⟩,⟨⟨Z564,Z3826,Z7514,Z564⟩,⟨Z1362,(R (R (R Z4848 u8 8) u72 72) u127 127),Z1362,Z1362⟩,⟨(R u35 Z2209 35),Z6038,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z2869,Z6833,Z2869,Z2869⟩⟩,⟨⟨Z729,Z4122,Z7713,Z729⟩,⟨(R u93 Z1496 93),Z4992,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2321 109),Z6212,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 (R u60 Z3064 60) 64),Z6959,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3205 u128 128),(R Z6996 u98 98),(R u65 Z22 65)⟩,⟨(R Z798 u8 8),Z4202,(R Z7751 u98 98),(R Z798 u8 8)⟩,⟨(R u93 Z1534 93),(R Z5056 u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2363 109),Z6278,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3460,(R Z7197 u80 80),(R u65 Z221 65)⟩,⟨(R u93 Z1077 93),(R Z4620 u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1838,Z5547,Z1838,Z1838⟩,⟨(R u113 Z2553 113),Z6484,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z497,Z3682,(R Z7406 u80 80),Z497⟩,⟨(R Z1223 u20 20),(R (R Z4800 u8 8) u72 72),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5816 u127 127),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2783,Z6717,Z2783,Z2783⟩⟩,⟨⟨Z584,(R (R Z3974 u8 8) u72 72),Z7559,Z584⟩,⟨Z1407,(R (R Z4870 u8 8) u72 72),Z1407,Z1407⟩,⟨Z2249,Z6088,Z2249,Z2249⟩,⟨Z2946,Z6869,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u64 (R u60 Z3276 60) 64),Z7065,(R u1 Z39 1)⟩,⟨(R u84 Z921 84),Z4350,Z7820,(R u84 Z921 84)⟩,⟨(R u93 Z1591 93),(R Z5227 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2435,(R Z6328 u80 80),Z2435,Z2435⟩⟩,⟨⟨(R Z294 u72 72),Z3503,(R Z7250 u98 98),(R Z294 u72 72)⟩,⟨Z1125,(R Z4730 u127 127),Z1125,Z1125⟩,⟨Z1924,(R Z5616 u127 127),Z1924,Z1924⟩,⟨(R u113 Z2612 113),(R Z6538 u98 98),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z519,Z3726,(R (R Z7446 u80 80) u98 98),Z519⟩,⟨(R u29 Z1255 29),(R (R Z4817 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2136,Z5962,Z2136,Z2136⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z6754 u98 98),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4012 u8 8) u72 72),Z7635,(R Z613 u80 80)⟩,⟨Z1440,(R (R Z4890 u8 8) u72 72),Z1440,Z1440⟩,⟨Z2270,(R Z6130 u98 98),Z2270,Z2270⟩,⟨(R Z2996 u124 124),Z6910,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3335,(R Z7085 u98 98),(R u1 Z90 1)⟩,⟨Z980,Z4442,Z980,Z980⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5439,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2491 49),Z6382,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z340,Z3570,Z7307,Z340⟩,⟨Z1154,(R (R Z4749 u8 8) u72 72),Z1154,Z1154⟩,⟨Z1964,(R Z5704 u127 127),Z1964,Z1964⟩,⟨(R u113 Z2713 113),Z6622,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z547,Z3795,Z7490,Z547⟩,⟨Z1327,(R (R Z4834 u8 8) u72 72),Z1327,Z1327⟩,⟨Z2178,Z6004,Z2178,Z2178⟩,⟨(R u64 Z2851 64),(R Z6791 u80 80),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z693,Z4054,Z7685,Z693⟩,⟨(R u93 Z1484 93),Z4928,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2303 45),Z6178,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6942 u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z141,Z3378,Z7154,Z141⟩,⟨(R u84 Z1030 84),Z4528,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u35 Z1819 35),Z5477,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u113 Z2518 113),Z6436,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z455,Z3632,Z7371,Z455⟩,⟨Z1191,(R (R (R Z4767 u8 8) u72 72) u127 127),Z1191,Z1191⟩,⟨(R u35 Z1994 35),Z5748,(R u35 Z1994 35),(R u35 Z1994 35)⟩,⟨Z2762,Z6674,Z2762,Z2762⟩⟩,⟨⟨Z568,Z3854,(R Z7523 u98 98),Z568⟩,⟨Z1370,(R (R Z4852 u8 8) u72 72),Z1370,Z1370⟩,⟨Z2221,Z6050,Z2221,Z2221⟩,⟨Z2876,Z6837,Z2876,Z2876⟩⟩,⟨⟨Z750,Z4136,Z7719,Z750⟩,⟨Z1500,(R Z5011 u127 127),Z1500,Z1500⟩,⟨(R u109 Z2326 109),Z6224,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u60 Z3068 60),Z6965,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3209,Z7017,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4240,(R Z7757 u98 98),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1555 29),Z5093,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2383 45),Z6287,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3465,Z7203,(R u65 Z233 65)⟩,⟨Z1091,Z4654,Z1091,Z1091⟩,⟨Z1864,(R (R Z5565 u103 103) u127 127),Z1864,Z1864⟩,⟨Z2575,(R Z6494 u98 98),Z2575,Z2575⟩⟩,⟨⟨Z502,Z3690,(R Z7421 u80 80),Z502⟩,⟨(R u84 Z1228 84),(R (R Z4804 u8 8) u72 72),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z2082 u72 72),(R Z5833 u103 103),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2787,(R Z6721 u98 98),Z2787,Z2787⟩⟩,⟨⟨Z591,(R (R Z3982 u8 8) u72 72),Z7581,Z591⟩,⟨Z1411,(R (R (R Z4875 u8 8) u72 72) u127 127),Z1411,Z1411⟩,⟨Z2253,Z6096,Z2253,Z2253⟩,⟨(R u60 Z2959 60),Z6879,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u64 (R u60 Z3281 60) 64),(R Z7070 u80 80),(R u1 Z43 1)⟩,⟨Z936,Z4378,Z7825,Z936⟩,⟨Z1623,(R Z5267 u127 127),Z1623,Z1623⟩,⟨(R u64 Z2454 64),(R Z6341 u80 80),(R u64 Z2454 64),(R u64 Z2454 64)⟩⟩,⟨⟨Z298,Z3530,(R Z7255 u98 98),Z298⟩,⟨Z1137,(R (R Z4736 u8 8) u72 72),Z1137,Z1137⟩,⟨Z1935,(R Z5652 u127 127),Z1935,Z1935⟩,⟨Z2628,(R Z6548 u98 98),Z2628,Z2628⟩⟩,⟨⟨Z529,Z3738,(R (R Z7451 u80 80) u98 98),Z529⟩,⟨(R u93 Z1287 93),(R (R Z4821 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2151,(R Z5972 u80 80),Z2151,Z2151⟩,⟨(R (R Z2838 u103 103) u127 127),Z6759,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z618,(R (R Z4024 u8 8) u72 72),(R Z7646 u98 98),Z618⟩,⟨(R u84 Z1447 84),(R (R Z4896 u8 8) u72 72),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2279,Z6142,Z2279,Z2279⟩,⟨(R u60 Z3003 60),Z6920,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3351,Z7091,(R u1 Z100 1)⟩,⟨(R u84 Z1018 84),(R Z4466 u127 127),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1734 u33 33),Z5454,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2506 113),Z6404,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3578,Z7313,(R (R Z349 u72 72) u103 103)⟩,⟨Z1160,(R (R Z4754 u8 8) u72 72),Z1160,Z1160⟩,⟨(R Z1972 u98 98),Z5715,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u113 Z2726 113),Z6634,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z555,Z3811,Z7495,Z555⟩,⟨Z1348,(R (R Z4839 u8 8) u72 72),Z1348,Z1348⟩,⟨(R Z2186 u98 98),Z6014,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u64 Z2855 64),Z6813,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z714,Z4080,(R Z7692 u98 98),Z714⟩,⟨(R u93 Z1488 93),Z4969,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2313 109),Z6188,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u60 Z3055 60),Z6947,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3413,Z7165,(R Z165 u20 20)⟩,⟨(R u84 Z1034 84),(R Z4552 u127 127),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u35 Z1823 35),(R Z5508 u127 127),(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨(R u49 Z2523 49),Z6450,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z472,Z3641,Z7381,Z472⟩,⟨Z1195,(R (R Z4772 u8 8) u72 72),Z1195,Z1195⟩,⟨Z2030,(R Z5766 u103 103),Z2030,Z2030⟩,⟨Z2770,Z6681,Z2770,Z2770⟩⟩,⟨⟨Z572,Z3875,Z7539,Z572⟩,⟨Z1380,(R (R Z4857 u8 8) u72 72),Z1380,Z1380⟩,⟨(R Z2237 u99 99),Z6058,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z2885,(R Z6843 u98 98),Z2885,Z2885⟩⟩,⟨⟨(R Z773 u80 80),Z4156,Z7725,(R Z773 u80 80)⟩,⟨(R u29 Z1505 29),Z5015,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2334 45),Z6244,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u60 Z3072 60),Z6975,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u64 Z3266 64),Z7025,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4314,Z7805,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1566 29),Z5138,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2394 45),(R Z6300 u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z267,Z3488,Z7212,Z267⟩,⟨Z1106,Z4680,Z1106,Z1106⟩,⟨(R Z1869 u99 99),Z5587,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u49 (R u35 Z2587 35) 49),Z6510,(R u49 (R u35 Z2587 35) 49),(R u49 (R u35 Z2587 35) 49)⟩⟩,⟨⟨Z506,Z3708,(R Z7430 u80 80),Z506⟩,⟨(R u84 Z1234 84),(R (R Z4808 u8 8) u72 72),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u45 Z2090 45),(R Z5871 u127 127),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2802,(R Z6733 u80 80),Z2802,Z2802⟩⟩,⟨⟨Z599,(R (R Z3994 u8 8) u72 72),Z7613,Z599⟩,⟨Z1416,(R (R (R Z4879 u8 8) u72 72) u103 103),Z1416,Z1416⟩,⟨Z2257,Z6113,Z2257,Z2257⟩,⟨Z2979,(R Z6891 u98 98),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3317,(R Z7076 u80 80),(R u65 Z63 65)⟩,⟨Z962,Z4386,Z7838,Z962⟩,⟨Z1627,Z5308,Z1627,Z1627⟩,⟨Z2472,Z6354,Z2472,Z2472⟩⟩,⟨⟨Z315,Z3545,Z7281,Z315⟩,⟨Z1142,(R (R Z4740 u8 8) u72 72),Z1142,Z1142⟩,⟨Z1942,Z5661,Z1942,Z1942⟩,⟨(R u84 Z2664 84),(R Z6556 u98 98),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z536,Z3758,(R Z7466 u80 80),Z536⟩,⟨Z1304,(R (R Z4826 u8 8) u72 72),Z1304,Z1304⟩,⟨Z2158,Z5982,Z2158,Z2158⟩,⟨(R u64 Z2842 64),Z6772,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4034 u8 8) u72 72),Z7667,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u84 Z1456 84),(R (R (R Z4903 u8 8) u72 72) u127 127),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R Z2291 u124 124),Z6154,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3015,(R Z6932 u80 80),Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3357,Z7111,(R u35 (R u1 Z104 1) 35)⟩,⟨(R u84 Z1022 84),Z4494,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u35 Z1770 35),Z5464,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u113 Z2510 113),(R Z6412 u98 98),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z406,Z3591,Z7340,Z406⟩,⟨Z1172,(R (R Z4758 u8 8) u72 72),Z1172,Z1172⟩,⟨(R Z1976 u98 98),(R Z5725 u103 103),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2749,Z6654,Z2749,Z2749⟩⟩,⟨⟨Z560,Z3820,Z7505,Z560⟩,⟨Z1355,(R (R Z4843 u8 8) u72 72),Z1355,Z1355⟩,⟨(R u35 Z2191 35),Z6022,(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨Z2859,Z6823,Z2859,Z2859⟩⟩,⟨⟨(R Z720 u80 80),Z4114,Z7706,(R Z720 u80 80)⟩,⟨(R u93 Z1492 93),Z4979,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2317 109),(R Z6196 u98 98),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 (R u60 Z3059 60) 64),Z6952,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3433,(R Z7173 u80 80),(R u84 Z177 84)⟩,⟨(R u84 Z1038 84),(R Z4560 u103 103),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u35 Z1827 35),Z5530,(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨(R u49 Z2528 49),Z6462,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z481,Z3647,Z7395,Z481⟩,⟨Z1199,(R (R (R Z4776 u8 8) u72 72) u103 103),Z1199,Z1199⟩,⟨Z2036,Z5774,Z2036,Z2036⟩,⟨Z2775,Z6692,Z2775,Z2775⟩⟩,⟨⟨Z576,Z3880,Z7543,Z576⟩,⟨Z1389,(R (R Z4861 u8 8) u72 72),Z1389,Z1389⟩,⟨(R Z2241 u99 99),Z6070,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z2893,Z6857,Z2893,Z2893⟩⟩,⟨⟨Z781,Z4172,(R Z7741 u98 98),Z781⟩,⟨(R u29 Z1510 29),(R Z5021 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2338 45),(R Z6254 u98 98),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6980,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36210 ok36210)
