import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s21299 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1835104) (lf 57349) (lf 57349)) (node (lf 8781505959783715651750) (lf 1130531061630828592) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 64327135043605) (lf 16577880243)) (node (node (lf 3020136461) (lf 131953610063926) (lf 3020136461) (lf 3020136461)) (node (lf 101717107957911) (lf 1130538762373087342) (lf 101717107957911) (lf 101717107957911)) (lf 2056395) (lf 8523751521)) (node (node (lf 118209782145171) (lf 972862740790706184) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685058205) (lf 8707908114877520871436) (lf 12685058205) (lf 12685058205)) (lf 6778560549) (lf 3162439)) (node (node (lf 3825606693) (lf 1130531059751780372) (lf 3825606693) (lf 3825606693)) (node (lf 57730333745223) (lf 8560172052492199690288) (lf 57730333745223) (lf 57730333745223)) (lf 139104127639757) (lf 138548935098396))) (node (node (node (lf 4630814725) (lf 7084333437505344225310) (lf 4630814725) (lf 4630814725)) (node (lf 62126769446957) (lf 1130533261190987832) (lf 62126769446957) (lf 62126769446957)) (lf 65426915254295) (lf 1135041812513980628)) (node (node (lf 1171471) (lf 9371909869724328706120) (lf 1171471) (lf 1171471)) (node (lf 9076653868811560468630) (lf 7969669054559328321544) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16980353237) (lf 3375377)) (node (node (lf 10478164998020038606868) (lf 1130485979237498892) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953575599) (lf 8781713106670514438158) (lf 12953575599) (lf 12953575599)) (lf 7047274535) (lf 3359067)) (node (node (lf 15772016811) (lf 1130522263792844822) (lf 15772016811) (lf 15772016811)) (node (lf 13490495625) (lf 8560181070686570725444) (lf 13490495625) (lf 13490495625)) (lf 9298226494919463764140) (lf 138550008840236))) (node (node (node (lf 2617434119) (lf 9371729710346070769708) (lf 2617434119) (lf 2617434119)) (node (lf 12148170899) (lf 1130538759554515012) (lf 12148170899) (lf 12148170899)) (lf 9076798002144061571222) (lf 1144050111280365782)) (node (node (lf 1225005487863463944) (lf 9372026969911710318676) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 516139) (lf 9076545756577952743432) (lf 516139) (lf 516139)) (lf 15101321431) (lf 3440927)) (node (node (lf 15033680028) (lf 1130534357749841932) (lf 15033680028) (lf 15033680028)) (node (lf 12953559217) (lf 8707908120375079010326) (lf 12953559217) (lf 12953559217)) (lf 1908841) (lf 3228009)) (node (node (lf 130303739125901) (lf 972867689868099620) (lf 130303739125901) (lf 130303739125901)) (node (lf 12249124504285601153036) (lf 9076897092324469669996) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 1144046262788374758) (lf 116560447045686))) (node (node (node (lf 598025) (lf 8855301942174068244526) (lf 598025) (lf 598025)) (node (lf 103916265447573) (lf 1130538760896692312) (lf 103916265447573) (lf 103916265447573)) (lf 778333) (lf 1139548161054703836)) (node (node (lf 117110136283283) (lf 698139315229851656) (lf 117110136283283) (lf 117110136283283)) (node (lf 2056347) (lf 8560262102494514708488) (lf 2056347) (lf 2056347)) (lf 942187) (lf 3522863)) (node (node (lf 100617059360903) (lf 1062934733740933134) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026937276696404100) (lf 9076843009546522525732) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 16040943819) (lf 3277175)) (node (node (lf 61026184060967) (lf 1062940781927301158) (lf 61026184060967) (lf 61026184060967)) (lf 16175079629) (lf 132507192107241) (lf 1638472)))) (node (node (node (node (lf 1138821) (lf 139654083887216) (lf 1138821) (lf 1138821)) (node (lf 8781505959233624260750) (lf 1130537658700693552) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 134704738771141) (lf 68727329415253)) (node (node (lf 95118293049483) (lf 131954281152576) (lf 95118293049483) (lf 95118293049483)) (node (lf 101717107859607) (lf 8707493781512778776584) (lf 101717107859607) (lf 101717107859607)) (lf 6510321741) (lf 8389533761)) (node (node (lf 819742003734659206) (lf 1062934733338279944) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16980091037) (lf 7969669057857863204878) (lf 16980091037) (lf 16980091037)) (lf 15638241445) (lf 3342663)) (node (node (lf 7046897701) (lf 1130534358286712852) (lf 7046897701) (lf 7046897701)) (node (lf 48933166948361) (lf 8707836077074692112432) (lf 48933166948361) (lf 48933166948361)) (lf 132507057823917) (lf 105563719991326))) (node (node (node (lf 13221568645) (lf 95668115193886) (lf 13221568645) (lf 13221568645)) (node (lf 7583834161) (lf 1130538758749208632) (lf 7583834161) (lf 7583834161)) (lf 135804250415315) (lf 2023543)) (node (node (lf 3154370575) (lf 9298239987019668127816) (lf 3154370575) (lf 3154370575)) (node (lf 4362543159) (lf 6493992579054663139336) (lf 4362543159) (lf 4362543159)) (lf 16980353181) (lf 3522833)) (node (node (lf 8117414155484147122316) (lf 792718755963994124) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292319) (lf 8560117993903508357140) (lf 12819292319) (lf 12819292319)) (lf 7986798631) (lf 3375457)) (node (node (lf 59926672416805) (lf 1130533258909286422) (lf 59926672416805) (lf 59926672416805)) (node (lf 14564270217) (lf 9003056050843736145988) (lf 14564270217) (lf 14564270217)) (lf 69826572574767) (lf 105564793733166))) (node (node (node (lf 10134560903) (lf 105564659515436) (lf 10134560903) (lf 10134560903)) (node (lf 1089971177462849682) (lf 1062958374113345606) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 1777753) (lf 1144050110474928310)) (node (node (lf 149536802701320) (lf 138552827412566) (lf 149536802701320) (lf 149536802701320)) (node (lf 1548459) (lf 7969786148149640167432) (lf 1548459) (lf 1548459)) (lf 14967038111) (lf 3309861)) (node (node (lf 1351717) (lf 698140415144149006) (lf 1351717) (lf 1351717)) (node (lf 11953940565911115726917) (lf 7969741127546529169444) (lf 11953940565911115726917) (lf 11953940565911115726917)) (lf 132506789404873) (lf 3260781)) (node (node (lf 103915728511117) (lf 792724804284579878) (lf 103915728511117) (lf 103915728511117)) (lf 130305886871693) (lf 1144046262788341934) (lf 139650191573046))) (node (node (node (lf 109960357789828) (lf 9371846805035894243374) (lf 109960357789828) (lf 109960357789828)) (node (lf 134702591025301) (lf 1130534363923857512) (lf 134702591025301) (lf 134702591025301)) (lf 1827037) (lf 9335178535360133824700)) (node (node (lf 117110136283269) (lf 738675560167014408) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362575901) (lf 9003056017858387312648) (lf 4362575901) (lf 4362575901)) (lf 1990885) (lf 3391803)) (node (node (lf 126455515504774) (lf 1130485979774369812) (lf 126455515504774) (lf 126455515504774)) (node (lf 12027736550504451858438) (lf 8560081975002093977638) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 68726792478797) (lf 3219847)) (node (node (lf 91277957943850287122169870) (lf 1130537658029604902) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 16107962572) (lf 132507192074417) (lf 131955086458956)))) (node (node (node (node (lf 1204363) (lf 94568469331996) (lf 1204363) (lf 1204363)) (node (lf 3288719405) (lf 1130511270958104632) (lf 3288719405) (lf 3288719405)) (lf 9003002018649834406084) (lf 13724936101521842143284)) (node (node (lf 112710479093893) (lf 7822338331533634011208) (lf 112710479093893) (lf 112710479093893)) (node (lf 135801968418983) (lf 8559928836122088685576) (lf 135801968418983) (lf 135801968418983)) (lf 8389369933) (lf 3195139)) (node (node (lf 963870386419851398) (lf 1098963530357309448) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362592287) (lf 6494001589552452780046) (lf 4362592287) (lf 4362592287)) (lf 16443547845) (lf 3539277)) (node (node (lf 7046832137) (lf 747682760361295894) (lf 7046832137) (lf 7046832137)) (node (lf 128106595147973) (lf 8781695110963702595632) (lf 128106595147973) (lf 128106595147973)) (lf 139104127590605) (lf 138549069316126))) (node (node (node (lf 11074183301) (lf 112160789856286) (lf 11074183301) (lf 11074183301)) (node (lf 132504104607917) (lf 1130522266879852612) (lf 132504104607917) (lf 132504104607917)) (lf 135804250415255) (lf 13798700558169410289718)) (node (node (lf 95667109314694) (lf 117661435084876) (lf 95667109314694) (lf 95667109314694)) (node (lf 105565532897460) (lf 8707601867903835865096) (lf 105565532897460) (lf 105565532897460)) (lf 794719) (lf 3277079)) (node (node (lf 10671546511) (lf 891797947766325260) (lf 10671546511) (lf 10671546511)) (node (lf 17114325151) (lf 6493992586751244533782) (lf 17114325151) (lf 17114325151)) (lf 15638257863) (lf 3514795)) (node (node (lf 90673421238059478307651620) (lf 1130538756467507222) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663051) (lf 8707908146763358076998) (lf 1663051) (lf 1663051)) (lf 110621361578709332567834670) (lf 1425454))) (node (node (node (lf 11208351879) (lf 9371864818334892130348) (lf 11208351879) (lf 11208351879)) (node (lf 93091568025198314593337364) (lf 1130538759688732742) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1549287205854937160) (lf 2072827)) (node (node (lf 12013723795) (lf 138554572243056) (lf 12013723795) (lf 12013723795)) (node (lf 1564843) (lf 7305793433487435923464) (lf 1564843) (lf 1564843)) (lf 1585320401457348696) (lf 3326247)) (node (node (lf 125906229502117) (lf 828747553117241358) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747322053) (lf 7969786163542802956324) (lf 117111747322053) (lf 117111747322053)) (lf 1080992019110461640) (lf 3482023)) (node (node (lf 6936768500368374268044) (lf 882796796832153638) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 8707854107422429315212) (lf 7584211053) (lf 123158187999296))) (node (node (node (lf 9597722763) (lf 138550143057966) (lf 9597722763) (lf 9597722763)) (node (lf 9002857884217955877012) (lf 1130534364192292972) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1810587) (lf 1148555360443678942)) (node (node (lf 954862087049461892) (lf 792718755695558664) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4094009373) (lf 8707502790911056789516) (lf 4094009373) (lf 4094009373)) (lf 133056612319460) (lf 3440961)) (node (node (lf 2617548809) (lf 792718756500865044) (lf 2617548809) (lf 2617548809)) (node (lf 117661167575174) (lf 8560262118987189125158) (lf 117661167575174) (lf 117661167575174)) (lf 68726792233005) (lf 86871887822876)) (node (node (lf 97318524477583) (lf 882802294390292528) (lf 97318524477583) (lf 97318524477583)) (lf 16309199059) (lf 16175177905) (lf 117661971955796)))) (node (node (node (node (lf 4630585349) (lf 112160655638556) (lf 4630585349) (lf 4630585349)) (node (lf 7583703087) (lf 1130522266074546232) (lf 7583703087) (lf 7583703087)) (lf 1761367) (lf 139104664461525)) (node (node (lf 918820095354028164) (lf 9298113886230101524552) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9076653869361651925158) (lf 6051207670890045292552) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15101305037) (lf 3449251)) (node (node (lf 1302683) (lf 698136016963354636) (lf 1302683) (lf 1302683)) (node (lf 4228243487) (lf 8781442890692871716878) (lf 4228243487) (lf 4228243487)) (lf 1892455) (lf 3539285)) (node (node (lf 11745468587) (lf 828747553654112278) (lf 11745468587) (lf 11745468587)) (node (lf 13490512009) (lf 9076770962947600744504) (lf 13490512009) (lf 13490512009)) (lf 9298240007368016167116) (lf 112161729380396))) (node (node (node (lf 1543577607) (lf 7084333445201925619756) (lf 1543577607) (lf 1543577607)) (node (lf 131954281685166) (lf 1130533261996294212) (lf 131954281685166) (lf 131954281685166)) (lf 135804653068487) (lf 140204310323415)) (node (node (lf 1006739465) (lf 117661971955796) (lf 1006739465) (lf 1006739465)) (node (lf 12886417588) (lf 7305658325498614562824) (lf 12886417588) (lf 12886417588)) (lf 6376054815) (lf 3473693)) (node (node (lf 15100797085) (lf 1044920335097200652) (lf 15100797085) (lf 15100797085)) (node (lf 106115691389105) (lf 7305739397988488773654) (lf 106115691389105) (lf 106115691389105)) (lf 16040911015) (lf 3309923)) (node (node (lf 90673421238059478307602444) (lf 1130500274499485732) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128656552321162) (lf 9076861052532334362712) (lf 128656552321162) (lf 128656552321162)) (lf 132507192058031) (lf 1474612))) (node (node (node (lf 13356032135) (lf 7527091332868290822190) (lf 13356032135) (lf 13356032135)) (node (lf 99517816152213) (lf 1130533263338471512) (lf 99517816152213) (lf 99517816152213)) (lf 1008925627905638600) (lf 2072701)) (node (node (lf 46732801187861) (lf 698134917183275016) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466523) (lf 9076680864566774104072) (lf 1466523) (lf 1466523)) (lf 843877) (lf 3506477)) (node (node (lf 125356406513796) (lf 972862741193359374) (lf 125356406513796) (lf 125356406513796)) (node (lf 117111747289221) (lf 8707745998485074772004) (lf 117111747289221) (lf 117111747289221)) (lf 7449976939) (lf 3309941)) (node (node (lf 8707709974640019669132) (lf 972868789379727398) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1504262754990112782) (lf 7584210993) (lf 139650862661696))) (node (node (node (lf 13624270987) (lf 138550545711156) (lf 13624270987) (lf 13624270987)) (node (lf 65424767508503) (lf 1130538762238869612) (lf 65424767508503) (lf 65424767508503)) (lf 1826971) (lf 9408965512754617893054)) (node (node (lf 10256632915856606773254) (lf 882790748243132424) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953559213) (lf 8707691942095406694412) (lf 12953559213) (lf 12953559213)) (lf 7047258181) (lf 3195205)) (node (node (lf 7046832167) (lf 1130511268542185492) (lf 7046832167) (lf 7046832167)) (node (lf 1646665) (lf 9076861025044543668262) (lf 1646665) (lf 1646665)) (lf 110016824881924623630434348) (lf 112160655638556)) (node (node (lf 131403384971431) (lf 972874286937866288) (lf 131403384971431) (lf 131403384971431)) (lf 48933972369477) (lf 16577896691) (lf 139652204838996))))) (node (node (node (node (node (lf 155655) (lf 138553498501216) (lf 155655) (lf 155655)) (node (lf 8781442908838841073806) (lf 1062946279485440048) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 102762974726248130400632852) (lf 16309182643)) (node (node (lf 5167620109) (lf 138550679928886) (lf 5167620109) (lf 5167620109)) (node (lf 135802102669491) (lf 1130538762775740532) (lf 135802102669491) (lf 135802102669491)) (lf 1663131) (lf 8523751489)) (node (node (lf 118208171532423) (lf 1130522262853320712) (lf 118208171532423) (lf 118208171532423)) (node (lf 16980091061) (lf 8781695091172493295628) (lf 16980091061) (lf 16980091061)) (lf 15906709733) (lf 3211591)) (node (node (lf 3288637449) (lf 1062934734143586324) (lf 3288637449) (lf 3288637449)) (node (lf 48933166964745) (lf 7969885249331675054128) (lf 48933166964745) (lf 48933166964745)) (lf 139104127639725) (lf 139648446742556))) (node (node (node (lf 9463472261) (lf 7379481342685233922078) (lf 9463472261) (lf 9463472261)) (node (lf 7583703085) (lf 1071957876786708536) (lf 7583703085) (lf 7583703085)) (lf 65426780905495) (lf 1135041812513980596)) (node (node (lf 3154370575) (lf 8855446071655795523656) (lf 3154370575) (lf 3154370575)) (node (lf 1515577) (lf 8559964864919107715080) (lf 1515577) (lf 1515577)) (lf 14832803997) (lf 3408145)) (node (node (lf 10478164998020038606860) (lf 738675560435449868) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575583) (lf 9076861011850404134926) (lf 12953575583) (lf 12953575583)) (lf 7449927751) (lf 3473755)) (node (node (lf 1053937981860438154) (lf 1044920335768289302) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 128107668906181) (lf 8560262135479863541828) (lf 128107668906181) (lf 128107668906181)) (lf 9298240007367613317292) (lf 139649520484396))) (node (node (node (lf 4764917767) (lf 7822230229749414133804) (lf 4764917767) (lf 4764917767)) (node (lf 16308936883) (lf 1130522267014070342) (lf 16308936883) (lf 16308936883)) (lf 9076770979996205891734) (lf 1144050111280365750)) (node (node (lf 149534520999944) (lf 139652204838996) (lf 149534520999944) (lf 149534520999944)) (node (lf 94905178124558540946620442) (lf 6789194527430081380360) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 17114603743) (lf 3473695)) (node (node (lf 123158188507292) (lf 1098963530625744908) (lf 123158188507292) (lf 123158188507292)) (node (lf 12953526449) (lf 9076861016248450646038) (lf 12953526449) (lf 12953526449)) (lf 7047258185) (lf 3309929)) (node (node (lf 103915728511141) (lf 1044925283906158628) (lf 103915728511141) (lf 103915728511141)) (lf 13758980293) (lf 9372026984762366017710) (lf 117659958689846))) (node (node (node (lf 9195012228) (lf 7896107279136445759534) (lf 9195012228) (lf 9195012228)) (node (lf 134702859493557) (lf 1062977065811017832) (lf 134702859493557) (lf 134702859493557)) (lf 761931) (lf 1139548161054703804)) (node (node (lf 99516339626117) (lf 1130484879457419272) (lf 99516339626117) (lf 99516339626117)) (node (lf 9224227824150015983770) (lf 8707836055084459556872) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1594336947366314084) (lf 3391797)) (node (node (lf 127005875364007) (lf 1071941932995690510) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026937276964839556) (lf 9076861023945032040484) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 16040943787) (lf 3309943)) (node (node (lf 61026184060943) (lf 1130533259983028262) (lf 61026184060943) (lf 61026184060943)) (lf 16175079625) (lf 16175194349) (lf 138551887888456)))) (node (node (node (node (lf 1204357) (lf 2064508) (lf 1204357) (lf 1204357)) (node (lf 1450033) (lf 1107982275759226928) (lf 1450033) (lf 1450033)) (lf 119311307415701) (lf 13724936101522781798484)) (node (node (lf 112710479093899) (lf 9372026958916594040896) (lf 112710479093899) (lf 112710479093899)) (node (lf 135802102669479) (lf 6051171642093026263048) (lf 135802102669479) (lf 135802102669479)) (lf 8389402717) (lf 8389402689)) (node (node (lf 963857191810515078) (lf 1130533257969762312) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564735) (lf 6125057700878335901710) (lf 1564735) (lf 1564735)) (lf 16443613413) (lf 3391821)) (node (node (lf 7046733833) (lf 1130537656821645332) (lf 7046733833) (lf 7046733833)) (node (lf 57729259970569) (lf 9002983982254581809200) (lf 57729259970569) (lf 57729259970569)) (lf 139104396091597) (lf 112160789856286))) (node (node (node (lf 10000375941) (lf 7896026205547059920926) (lf 10000375941) (lf 10000375941)) (node (lf 106114751783085) (lf 891820488761327684) (lf 106114751783085) (lf 106114751783085)) (lf 122610110881991) (lf 69826975260759)) (node (node (lf 96217938911371) (lf 9372026963314640552008) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362543157) (lf 6789140484234552836104) (lf 4362543157) (lf 4362543157)) (lf 9298167940976408625308) (lf 3195157)) (node (node (lf 1302559) (lf 828747552983023628) (lf 1302559) (lf 1302559)) (node (lf 17114325175) (lf 8707908119275567382548) (lf 17114325175) (lf 17114325175)) (lf 6912794663) (lf 3408225)) (node (node (lf 59926672416781) (lf 1071941933532561430) (lf 59926672416781) (lf 59926672416781)) (node (lf 15638012041) (lf 9076861041537218084932) (lf 15638012041) (lf 15638012041)) (lf 7584210991) (lf 112161863598126))) (node (node (node (lf 11208302727) (lf 7822320301741961707564) (lf 11208302727) (lf 11208302727)) (node (lf 1482805) (lf 1130533262130511942) (lf 1482805) (lf 1482805)) (lf 53332287348821) (lf 9372058511608756486326)) (node (node (lf 1543675923) (lf 139652339056726) (lf 1543675923) (lf 1543675923)) (node (lf 1548443) (lf 8560081958509419560968) (lf 1548443) (lf 1548443)) (lf 17114587295) (lf 3162407)) (node (node (lf 3557138469) (lf 738675560569667598) (lf 3557138469) (lf 3557138469)) (node (lf 11953868503918762827780) (lf 8560036937906308562980) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 132506789388489) (lf 3309933)) (node (node (lf 130304007577741) (lf 1130500274633703462) (lf 130304007577741) (lf 130304007577741)) (lf 15906480325) (lf 1144045712696983726) (lf 109964048269376))) (node (node (node (lf 13422895238) (lf 7896161322331974303790) (lf 13422895238) (lf 13422895238)) (node (lf 134702322458773) (lf 1130537662458789992) (lf 134702322458773) (lf 134702322458773)) (lf 1810643) (lf 2089087)) (node (node (lf 810733704834072708) (lf 1130493675550572552) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8389140541) (lf 9076842994153359736840) (lf 8389140541) (lf 8389140541)) (lf 1925351) (lf 3350935)) (node (node (lf 126456052375686) (lf 738675560972320788) (lf 126456052375686) (lf 126456052375686)) (node (lf 118210990497927) (lf 8560118003799113007142) (lf 118210990497927) (lf 118210990497927)) (lf 68727060930637) (lf 3416479)) (node (node (lf 97318524510375) (lf 1130538757541249062) (lf 97318524510375) (lf 97318524510375)) (lf 16107962568) (lf 16175194289) (lf 1671244)))) (node (node (node (node (lf 80273610948740) (lf 7822230220953321111580) (lf 80273610948740) (lf 80273610948740)) (node (lf 62125695688749) (lf 891813891691561016) (lf 62125695688749) (lf 62125695688749)) (lf 8117540287063797563540) (lf 139104664576213)) (node (node (lf 112711552835717) (lf 9371864833728054919240) (lf 112711552835717) (lf 112711552835717)) (node (lf 135802505322663) (lf 7305577260705321746440) (lf 135802505322663) (lf 135802505322663)) (lf 6241755165) (lf 3219847)) (node (node (lf 237595) (lf 1130537656016338952) (lf 237595) (lf 237595)) (node (lf 8523358271) (lf 8560036925811680657422) (lf 8523358271) (lf 8523358271)) (lf 16443547813) (lf 3359055)) (node (node (lf 7046897673) (lf 1130494776001740822) (lf 7046897673) (lf 7046897673)) (node (lf 110514274869385) (lf 9076861030542101807152) (lf 110514274869385) (lf 110514274869385)) (lf 139104127590573) (lf 139648580960286))) (node (node (node (lf 13221666949) (lf 131951999451166) (lf 13221666949) (lf 13221666949)) (node (lf 105564995961004) (lf 1044942876092203076) (lf 105564995961004) (lf 105564995961004)) (lf 135804116164807) (lf 140204310421719)) (node (node (lf 95668115988618) (lf 131955086458956) (lf 95668115988618) (lf 95668115988618)) (node (lf 105565532897460) (lf 9076536749378697986056) (lf 105565532897460) (lf 105565532897460)) (lf 8523620447) (lf 3375389)) (node (node (lf 14966579343) (lf 1130512367516958732) (lf 14966579343) (lf 14966579343)) (node (lf 1581121) (lf 8560027923010472411158) (lf 1581121) (lf 1581121)) (lf 15638257831) (lf 3162467)) (node (node (lf 90673421184014633310388236) (lf 747687708499165220) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 630859) (lf 9076861042636729712710) (lf 630859) (lf 630859)) (lf 140203907735787) (lf 138550143057966))) (node (node (node (lf 13355835527) (lf 131952938975276) (lf 13355835527) (lf 13355835527)) (node (lf 101716973740197) (lf 1044953871208480856) (lf 101716973740197) (lf 101716973740197)) (lf 1549291054346960968) (lf 2089211)) (node (node (lf 14161436819) (lf 139654083887216) (lf 14161436819) (lf 14161436819)) (node (lf 1564827) (lf 7969876220142187741192) (lf 1564827) (lf 1564827)) (lf 15101321433) (lf 3375405)) (node (node (lf 98967590576260) (lf 1130504671069667342) (lf 98967590576260) (lf 98967590576260)) (node (lf 112713432342661) (lf 8560081973902582349860) (lf 112713432342661) (lf 112713432342661)) (lf 128108541542600) (lf 3178869)) (node (node (lf 8707709976289488486564) (lf 1130511269750145062) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7449665551) (lf 62129856946225) (lf 131954281152576))) (node (node (node (lf 11476770955) (lf 139649654702126) (lf 11476770955) (lf 11476770955)) (node (lf 1499191) (lf 1099008061853302892) (lf 1499191) (lf 1499191)) (lf 1827027) (lf 1148555360443678910)) (node (node (lf 954862087519248516) (lf 1130500272620437512) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8389107757) (lf 6493992581253686394892) (lf 8389107757) (lf 8389107757)) (lf 1876069) (lf 3473729)) (node (node (lf 7046750245) (lf 1130500273425743892) (lf 7046750245) (lf 7046750245)) (node (lf 126457260597382) (lf 8707836071577133973542) (lf 126457260597382) (lf 126457260597382)) (lf 110016824881924623630630988) (lf 94568469331996)) (node (node (lf 131403519221927) (lf 1130511270421233712) (lf 131403519221927) (lf 131403519221927)) (lf 16309215443) (lf 16175145137) (lf 123159530176596)))) (node (node (node (node (lf 1409392645) (lf 9298077833243826683932) (lf 1409392645) (lf 1409392645)) (node (lf 401453) (lf 1044936279022436408) (lf 401453) (lf 401453)) (lf 48934106587207) (lf 139104664461493)) (node (node (lf 918828891447050372) (lf 9371900862525073948744) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9076653869361651925142) (lf 6124994647185017716744) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16980386013) (lf 3482023)) (node (node (lf 1269907) (lf 1130481581190922252) (lf 1269907) (lf 1269907)) (node (lf 8523341871) (lf 9002983963562884136974) (lf 8523341871) (lf 8523341871)) (lf 7449944167) (lf 3424599)) (node (node (lf 11611234443) (lf 1130504671606538262) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147913) (lf 8707908139066776682552) (lf 128106595147913) (lf 128106595147913)) (lf 9298240007368016167084) (lf 117659287601196))) (node (node (node (lf 2617319431) (lf 7527055302971760164908) (lf 2617319431) (lf 2617319431)) (node (lf 131954281685164) (lf 1071964473856475204) (lf 131954281685164) (lf 131954281685164)) (lf 135804116066455) (lf 140204310323383)) (node (node (lf 3288457229) (lf 9298122900026426048596) (lf 3288457229) (lf 3288457229)) (node (lf 499755) (lf 7969741112153366380552) (lf 499755) (lf 499755)) (lf 1040479) (lf 3522845)) (node (node (lf 15101075615) (lf 1130531059214909452) (lf 15101075615) (lf 15101075615)) (node (lf 12953575609) (lf 7969822184643240591382) (lf 12953575609) (lf 12953575609)) (lf 16577781959) (lf 3342691)) (node (node (lf 97318390292645) (lf 828752501791981604) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 8781713156148537688168) (lf 1679437) (lf 1679437)) (lf 140203907735727) (lf 138550545711156))) (node (node (node (lf 7305658333200028598407) (lf 7896026214343152943150) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702322573477) (lf 1071975468972752984) (lf 134702322573477) (lf 134702322573477)) (lf 123159866687700) (lf 8389566573)) (node (node (lf 10182981059645083369476) (lf 1130480481410842632) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 2056371) (lf 7969885227341442498568) (lf 2056371) (lf 2056371)) (lf 876645) (lf 3359023)) (node (node (lf 1026919682631049348) (lf 1130522263255973902) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1026937276964864197) (lf 8560262117887677497380) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 16040960235) (lf 3162487)) (node (node (lf 8707709976289488437388) (lf 1130522264866586662) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1504262754990080014) (lf 7584194665) (lf 116561655005256))) (node (node (node (lf 13624500363) (lf 105565330604086) (lf 13624500363) (lf 13624500363)) (node (lf 65424633159703) (lf 1099009161364930670) (lf 65424633159703) (lf 65424633159703)) (lf 1728715) (lf 8523849841)) (node (node (lf 10256777044238822162438) (lf 1130511267736879112) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953559197) (lf 8707745985290935238668) (lf 12953559197) (lf 12953559197)) (lf 7852630117) (lf 3227973)) (node (node (lf 3825524745) (lf 1130512368053829652) (lf 3825524745) (lf 3825524745)) (node (lf 48933166964805) (lf 8560118009296671146032) (lf 48933166964805) (lf 48933166964805)) (lf 110016824881924623227781164) (lf 117658213859356)) (node (node (lf 131403384971407) (lf 972874284790382640) (lf 131403384971407) (lf 131403384971407)) (lf 64327403610181) (lf 16443662547) (lf 1753174))))) (node (node (node (node (node (lf 1161938600137375748) (lf 1966192) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 8781505959783715651726) (lf 1130533260654116912) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 134704470319301) (lf 9224480056519836713138)) (node (node (lf 5167751181) (lf 139650191573046) (lf 5167751181) (lf 5167751181)) (node (lf 105015777091751) (lf 6124949611188743929864) (lf 105015777091751) (lf 105015777091751)) (lf 9224371956932425629850) (lf 8523620417)) (node (node (lf 118209782210711) (lf 1044920334828765192) (lf 118209782210711) (lf 118209782210711)) (node (lf 12684992669) (lf 8781713105571002810380) (lf 12684992669) (lf 12684992669)) (lf 16443580645) (lf 3260743)) (node (node (lf 7046832165) (lf 1130533258775068692) (lf 7046832165) (lf 7046832165)) (node (lf 57729259986953) (lf 8560181059691454447664) (lf 57729259986953) (lf 57729259986953)) (lf 130307900154029) (lf 94568603549726))) (node (node (node (lf 10000343173) (lf 7895990176750040891422) (lf 10000343173) (lf 10000343173)) (node (lf 532529) (lf 1130534360702631992) (lf 532529) (lf 532529)) (lf 103367511432038939215151126) (lf 1103514964915290292)) (node (node (lf 253967) (lf 9298167929425630068808) (lf 253967) (lf 253967)) (node (lf 35737953558581) (lf 8707538817509052563464) (lf 35737953558581) (lf 35737953558581)) (lf 16980353229) (lf 3457297)) (node (node (lf 10537312397) (lf 747682759690207244) (lf 10537312397) (lf 10537312397)) (node (lf 17114341567) (lf 7231952420594004721684) (lf 17114341567) (lf 17114341567)) (lf 7449927719) (lf 3539291)) (node (node (lf 1417261) (lf 1130531059885998102) (lf 1417261) (lf 1417261)) (node (lf 128106595131529) (lf 8707836088069808390212) (lf 128106595131529) (lf 128106595131529)) (lf 1957999) (lf 98967723868206))) (node (node (node (lf 4765048839) (lf 8265006130714777223212) (lf 4765048839) (lf 4765048839)) (node (lf 12282388627) (lf 1044943975603830854) (lf 12282388627) (lf 12282388627)) (lf 9076798002144061472918) (lf 1144050111280234678)) (node (node (lf 149536802717708) (lf 9372081013107238862932) (lf 149536802717708) (lf 149536802717708)) (node (lf 1564861) (lf 7231916385199915925512) (lf 1564861) (lf 1564861)) (lf 15101321375) (lf 3490079)) (node (node (lf 15033958558) (lf 1130537656284774412) (lf 15033958558) (lf 15033958558)) (node (lf 869299194305118384) (lf 6494001601647080685604) (lf 869299194305118384) (lf 869299194305118384)) (lf 7584161865) (lf 3195245)) (node (node (lf 97318390243469) (lf 1062939682415673380) (lf 97318390243469) (lf 97318390243469)) (lf 15906480331) (lf 1080995317913796782) (lf 1490998))) (node (node (node (lf 109960357789828) (lf 8855337970971087274030) (lf 109960357789828) (lf 109960357789828)) (node (lf 101716973625493) (lf 1130533264412213352) (lf 101716973625493) (lf 101716973625493)) (lf 778315) (lf 1139548161054572732)) (node (node (lf 117108525670533) (lf 698140414741495816) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362575925) (lf 8707908112678497615880) (lf 4362575925) (lf 4362575925)) (lf 1892581) (lf 3424565)) (node (node (lf 100067236438150) (lf 1130534357884059662) (lf 100067236438150) (lf 100067236438150)) (node (lf 1630279) (lf 6789194543922755797030) (lf 1630279) (lf 1630279)) (lf 9224444023324234301610) (lf 3449251)) (node (node (lf 61026049777679) (lf 1071947981182058534) (lf 61026049777679) (lf 61026049777679)) (lf 15034056904) (lf 132507192107185) (lf 139651399532616)))) (node (node (node (node (lf 1138823) (lf 2080894) (lf 1138823) (lf 1138823)) (node (lf 3288719405) (lf 1130538758212337712) (lf 3288719405) (lf 3288719405)) (lf 134705007206597) (lf 13724936101522781667380)) (node (node (lf 112711552835723) (lf 138551351017536) (lf 112711552835723) (lf 112711552835723)) (node (lf 135802102669463) (lf 6124958618387998687240) (lf 135802102669463) (lf 135802102669463)) (lf 6510321693) (lf 7584096321)) (node (node (lf 963870386419851410) (lf 1071941932593037320) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362592311) (lf 6493992582353198022670) (lf 4362592311) (lf 4362592311)) (lf 15906676933) (lf 3457357)) (node (node (lf 3825606665) (lf 1130538756333289492) (lf 3825606665) (lf 3825606665)) (node (lf 57730333745161) (lf 9076770958549554233392) (lf 57730333745161) (lf 57730333745161)) (lf 139104396091565) (lf 131951999451166))) (node (node (node (lf 11074117765) (lf 100066161770526) (lf 11074117765) (lf 11074117765)) (node (lf 132503030849709) (lf 1130512371275055172) (lf 132503030849709) (lf 132503030849709)) (lf 135804250415303) (lf 69826975031351)) (node (node (lf 96217938911367) (lf 9372081006510169096264) (lf 96217938911367) (lf 96217938911367)) (node (lf 106115288719541) (lf 7969732104954111623176) (lf 106115288719541) (lf 106115288719541)) (lf 1826911) (lf 3293461)) (node (node (lf 10551960982613777399830) (lf 1130504670935449612) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819226783) (lf 9076861015148939018260) (lf 12819226783) (lf 12819226783)) (lf 16040927463) (lf 3473761)) (node (node (lf 59926403915789) (lf 1130534358420930582) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906121) (lf 8560262136579375169606) (lf 128107668906121) (lf 128107668906121)) (lf 8523735147) (lf 117659421818926))) (node (node (node (lf 13355786375) (lf 9371846803936382615596) (lf 13355786375) (lf 13355786375)) (node (lf 31339638464533) (lf 1130534361642156102) (lf 31339638464533) (lf 31339638464533)) (lf 53332287348809) (lf 1024123)) (node (node (lf 10134659219) (lf 138553498501216) (lf 10134659219) (lf 10134659219)) (node (lf 2056381) (lf 8560117987306438590472) (lf 2056381) (lf 2056381)) (lf 1843297) (lf 3211559)) (node (node (lf 10773348927599370608644) (lf 747682759824424974) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 11953940561512800755716) (lf 8707610890496253411364) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 1080992019110461640) (lf 3162479)) (node (node (lf 103915460010125) (lf 828753601303609382) (lf 103915460010125) (lf 103915460010125)) (lf 13758931085) (lf 1974385) (lf 112163071557696))) (node (node (node (lf 13422895236) (lf 8855392014166615818286) (lf 13422895236) (lf 13422895236)) (node (lf 6936804533563976614036) (lf 1130538761970434152) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1810635) (lf 8523800687)) (node (node (lf 954848892909928580) (lf 747682759421771784) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4094074925) (lf 8781713103371979554824) (lf 4094074925) (lf 4094074925)) (lf 1990887) (lf 3375425)) (node (node (lf 3288653861) (lf 747682760227078164) (lf 3288653861) (lf 3288653861)) (node (lf 127008023044231) (lf 8707691956389057855526) (lf 127008023044231) (lf 127008023044231)) (lf 68727060930605) (lf 3539325)) (node (node (lf 131403519221931) (lf 828759098861748272) (lf 131403519221931) (lf 131403519221931)) (lf 5839167571) (lf 16175177961) (lf 138552156323916)))) (node (node (node (node (lf 1089541) (lf 100066027552796) (lf 1089541) (lf 1089541)) (node (lf 401455) (lf 1130512370469748792) (lf 401455) (lf 401455)) (lf 9003002018649834406036) (lf 139104664576181)) (node (node (lf 112711552966797) (lf 7896161336625625464904) (lf 112711552966797) (lf 112711552966797)) (node (lf 135801968320663) (lf 7969660047360073564168) (lf 135801968320663) (lf 135801968320663)) (lf 8389369885) (lf 3285391)) (node (node (lf 253979) (lf 1107970729612066824) (lf 253979) (lf 253979)) (node (lf 4228309039) (lf 8560081961807954444302) (lf 4228309039) (lf 4228309039)) (lf 15369543845) (lf 3457359)) (node (node (lf 1400875) (lf 792718756635082774) (lf 1400875) (lf 1400875)) (node (lf 14564270279) (lf 7969885253729721565240) (lf 14564270279) (lf 14564270279)) (lf 130307497500845) (lf 95669054717996))) (node (node (node (lf 13221798021) (lf 138549069316126) (lf 13221798021) (lf 13221798021)) (node (lf 131953275027628) (lf 1130531062973005892) (lf 131953275027628) (lf 131953275027628)) (lf 118211661586583) (lf 140204310421687)) (node (node (lf 95668115988614) (lf 138552156323916) (lf 95668115988614) (lf 95668115988614)) (node (lf 12416630964) (lf 6494001586253917896712) (lf 12416630964) (lf 12416630964)) (lf 6510338079) (lf 3391773)) (node (node (lf 8191210140077751713934) (lf 972862741059141644) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362543153) (lf 7305658333195195957270) (lf 4362543153) (lf 4362543153)) (lf 16577847527) (lf 3195235)) (node (node (lf 90673421238059478307651596) (lf 1130494776941264932) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15772262603) (lf 8707908156658962727000) (lf 15772262603) (lf 15772262603)) (lf 132507192090799) (lf 139649654702126))) (node (node (node (lf 11208417415) (lf 138550008840236) (lf 11208417415) (lf 11208417415)) (node (lf 101716973740181) (lf 1130531064315183192) (lf 101716973740181) (lf 101716973740181)) (lf 123709622509781) (lf 2056435)) (node (node (lf 7748434236364146507923) (lf 9372081028500401651824) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2056383) (lf 8560172030501967134728) (lf 2056383) (lf 2056383)) (lf 1843423) (lf 3391789)) (node (node (lf 125356406571173) (lf 891797947900542990) (lf 125356406571173) (lf 125356406571173)) (node (lf 125908377215173) (lf 9076590807967389319204) (lf 125908377215173) (lf 125908377215173)) (lf 131957033582792) (lf 3195253)) (node (node (lf 8707655931444491223180) (lf 891803996086911014) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1504253957554880526) (lf 7584211049) (lf 1572928))) (node (node (node (lf 13624254603) (lf 9298113875234985246772) (lf 13624254603) (lf 13624254603)) (node (lf 31339772698647) (lf 1130537662727225452) (lf 31339772698647) (lf 31339772698647)) (lf 1827019) (lf 1148555360443547838)) (node (node (lf 1237015) (lf 828747552714588168) (lf 1237015) (lf 1237015)) (node (lf 8389107741) (lf 8560036924712169029644) (lf 8389107741) (lf 8389107741)) (lf 7315726437) (lf 3547567)) (node (node (lf 3825606695) (lf 828747553519894548) (lf 3825606695) (lf 3825606695)) (node (lf 1035945575462789254) (lf 8707908129171172032550) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 110016824881924623630630956) (lf 95667980976156)) (node (node (lf 105015240155279) (lf 891809493645049904) (lf 105015240155279) (lf 105015240155279)) (lf 14430134419) (lf 1085498367919587504) (lf 1736788)))) (node (node (node (node (lf 4630618117) (lf 131951865233436) (lf 4630618117) (lf 4630618117)) (node (lf 7583703085) (lf 1130531062167699512) (lf 7583703085) (lf 7583703085)) (lf 65426915254343) (lf 139104664330421)) (node (node (lf 918828892453707914) (lf 8265105225299742343240) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 9076626847213796245654) (lf 7231799291609604079624) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15101304989) (lf 3514795)) (node (node (lf 1269899) (lf 698139315498287116) (lf 1269899) (lf 1269899)) (node (lf 8523341855) (lf 8707908115977032499214) (lf 8523341855) (lf 8523341855)) (lf 7986815079) (lf 3211609)) (node (node (lf 15772000427) (lf 1130511268676403222) (lf 15772000427) (lf 15772000427)) (node (lf 14564270277) (lf 9076861034940148318264) (lf 14564270277) (lf 14564270277)) (lf 8855504637150434525356) (lf 131952938975276))) (node (node (node (lf 4764803079) (lf 7822203208151649861676) (lf 4764803079) (lf 4764803079)) (node (lf 3691421747) (lf 1130534361507938372) (lf 3691421747) (lf 3691421747)) (lf 9076798002144061571270) (lf 140204310192311)) (node (node (lf 3288457225) (lf 9371909876321398472788) (lf 3288457225) (lf 3288457225)) (node (lf 499739) (lf 8560036922513145774088) (lf 499739) (lf 499739)) (lf 778271) (lf 3359007)) (node (node (lf 15101075613) (lf 1062934733606715404) (lf 15101075613) (lf 15101075613)) (node (lf 12953575601) (lf 9076626829067826954262) (lf 12953575601) (lf 12953575601)) (lf 16577781927) (lf 3178857)) (node (node (lf 130304007577771) (lf 882795697320525860) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551661581) (lf 9076861061328427384936) (lf 59928551661581) (lf 59928551661581)) (lf 140203773485231) (lf 105565330604086))) (node (node (node (lf 1122313) (lf 9371765740242601426990) (lf 1122313) (lf 1122313)) (node (lf 134702322573461) (lf 1130534362850115672) (lf 134702322573461) (lf 134702322573461)) (lf 123159866687688) (lf 114852565098911132447113276)) (node (node (lf 99516339626131) (lf 698136016694919176) (lf 99516339626131) (lf 99516339626131)) (node (lf 1400987) (lf 8560181037701221892104) (lf 1400987) (lf 1400987)) (lf 942181) (lf 3457327)) (node (node (lf 3691372583) (lf 1044920335231418382) (lf 3691372583) (lf 3691372583)) (node (lf 954875284611965060) (lf 8707836070477622345764) (lf 954875284611965060) (lf 954875284611965060)) (lf 15906726091) (lf 3211639)) (node (node (lf 1433647) (lf 1044926383417786406) (lf 1433647) (lf 1433647)) (lf 15101173961) (lf 7584194609) (lf 117661166649416))) (node (node (node (lf 7453250302387237781643) (lf 8855401025763917086774) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93696104730989123407855638) (lf 1130537662861443182) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 2056403) (lf 8523849825)) (node (node (lf 10256777044239291965446) (lf 891797947497889800) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16980123837) (lf 8707836057283482812428) (lf 16980123837) (lf 16980123837)) (lf 7315693637) (lf 3260741)) (node (node (lf 7046897703) (lf 1130522263658627092) (lf 7046897703) (lf 7046897703)) (node (lf 57729259987013) (lf 7305793455477668479024) (lf 57729259987013) (lf 57729259987013)) (lf 139104396091627) (lf 131951865233436)) (node (node (lf 131403384938639) (lf 1130522265537675312) (lf 131403384938639) (lf 131403384938639)) (lf 48933972254741) (lf 16443662515) (lf 139652339056726))))) (node (node (node (node (node (lf 1106053) (lf 138554572243056) (lf 1106053) (lf 1106053)) (node (lf 8781505959783715618958) (lf 1130534360165761072) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 117112149942421) (lf 2007157)) (node (node (lf 42334217805837) (lf 112163071557696) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802505339063) (lf 8559919828922833928200) (lf 135802505339063) (lf 135802505339063)) (lf 6510321749) (lf 8389533793)) (node (node (lf 118209782145159) (lf 1130531058946473992) (lf 118209782145159) (lf 118209782145159)) (node (lf 16980091053) (lf 9076861010750892507148) (lf 16980091053) (lf 16980091053)) (lf 15638241477) (lf 3293511)) (node (node (lf 3825508361) (lf 1071941933398343700) (lf 3825508361) (lf 3825508361)) (node (lf 57730333745221) (lf 8560262124484747264048) (lf 57730333745221) (lf 57730333745221)) (lf 139104396091621) (lf 95668115193886))) (node (node (node (lf 11074084997) (lf 8855220868584682405918) (lf 11074084997) (lf 11074084997)) (node (lf 925745) (lf 1130537659237564472) (lf 925745) (lf 925745)) (lf 119311441748167) (lf 9298262528114529304756)) (node (node (lf 385039) (lf 131954818023496) (lf 385039) (lf 385039)) (node (lf 3825655861) (lf 6125057697579801018376) (lf 3825655861) (lf 3825655861)) (lf 14832738461) (lf 3490065)) (node (node (lf 14832345229) (lf 1130494775330652172) (lf 14832345229) (lf 14832345229)) (node (lf 12819292335) (lf 7305739396888977145876) (lf 12819292335) (lf 12819292335)) (lf 7986798663) (lf 3318163)) (node (node (lf 26941055082509) (lf 1062934734277804054) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638143177) (lf 8707908145663846449220) (lf 15638143177) (lf 15638143177)) (lf 8523751535) (lf 100067235512366))) (node (node (node (lf 9597689991) (lf 8855301941074556616748) (lf 9597689991) (lf 9597689991)) (node (lf 16308953267) (lf 1130531063107223622) (lf 16308953267) (lf 16308953267)) (lf 9076798001593970114710) (lf 1112522164304265398)) (node (node (lf 149536802717704) (lf 131955757547606) (lf 149536802717704) (lf 149536802717704)) (node (lf 1548467) (lf 7305703361494888349704) (lf 1548467) (lf 1548467)) (lf 17114587351) (lf 3522847)) (node (node (lf 15033958556) (lf 1130538755796418572) (lf 15033958556) (lf 15033958556)) (node (lf 1613893) (lf 6789149506826970382372) (lf 1613893) (lf 1613893)) (lf 13282160193960349040712) (lf 3244397)) (node (node (lf 130304007577765) (lf 1071946881670430756) (lf 130304007577765) (lf 130304007577765)) (lf 13758980237) (lf 1144046262788374702) (lf 138550679928886))) (node (node (node (lf 109960357789828) (lf 9298059828740921819182) (lf 109960357789828) (lf 109960357789828)) (node (lf 134702591025317) (lf 1071984265065775208) (lf 134702591025317) (lf 134702591025317)) (lf 104576584825608356753915930) (lf 1139548160517701820)) (node (node (lf 117110136348821) (lf 1130485978969063432) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362575917) (lf 8781695088973470040072) (lf 4362575917) (lf 4362575917)) (lf 1925349) (lf 3424567)) (node (node (lf 126456052433063) (lf 1130537656418992142) (lf 126456052433063) (lf 126456052433063)) (node (lf 5839069255) (lf 7969786164642314584102) (lf 5839069255) (lf 5839069255)) (lf 1941613) (lf 3187075)) (node (node (lf 91276186993368266130636814) (lf 1130534359494672422) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 16107798728) (lf 16175194345) (lf 117661435084876)))) (node (node (node (node (lf 1204359) (lf 139654889193596) (lf 1204359) (lf 1204359)) (node (lf 35737416622125) (lf 882806692436803640) (lf 35737416622125) (lf 35737416622125)) (lf 121510330671253) (lf 13724904574675183108148)) (node (node (lf 95118293049477) (lf 139650862661696) (lf 95118293049477) (lf 95118293049477)) (node (lf 100617327796375) (lf 6493893499862860808200) (lf 100617327796375) (lf 100617327796375)) (lf 6241820701) (lf 3187075)) (node (node (lf 963870385950048390) (lf 1130534357481406472) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362592303) (lf 8560027918612425900046) (lf 4362592303) (lf 4362592303)) (lf 15906676901) (lf 3490125)) (node (node (lf 7046897713) (lf 738675561106538518) (lf 7046897713) (lf 7046897713)) (node (lf 13490512069) (lf 8707908134668730171440) (lf 13490512069) (lf 13490512069)) (lf 132507057627309) (lf 1294366))) (node (node (node (lf 13221601413) (lf 105563719991326) (lf 13221601413) (lf 13221601413)) (node (lf 132504104607919) (lf 972885282054144068) (lf 132504104607919) (lf 132504104607919)) (lf 119311441649815) (lf 13798732086116386390102)) (node (node (lf 86871016292486) (lf 116561923440716) (lf 86871016292486) (lf 86871016292486)) (node (lf 105565532897460) (lf 8560027915313891016712) (lf 105565532897460) (lf 105565532897460)) (lf 6510338135) (lf 3162391)) (node (node (lf 10551960982613777399822) (lf 882790748511567884) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325167) (lf 6125057705276382412822) (lf 17114325167) (lf 17114325167)) (lf 16577798375) (lf 3490145)) (node (node (lf 90671650296583557193433100) (lf 1130537656955863062) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8560262138234951729288) (lf 8707836089169320017990) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 8523735087) (lf 131953073193006))) (node (node (node (lf 10134610055) (lf 112161729380396) (lf 10134610055) (lf 10134610055)) (node (lf 64324987297813) (lf 1130537660177088582) (lf 64324987297813) (lf 64324987297813)) (lf 12691792317210438565960) (lf 1040507)) (node (node (lf 12013707411) (lf 139653010145376) (lf 12013707411) (lf 12013707411)) (node (lf 1564851) (lf 8707691939896383438856) (lf 1564851) (lf 1564851)) (lf 6510338137) (lf 3260711)) (node (node (lf 99517413499013) (lf 792718756098211854) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953940565910847266820) (lf 7305703376888051138596) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 131957033582820) (lf 3285391)) (node (node (lf 130303739076749) (lf 1130504672680280102) (lf 130303739076749) (lf 130303739076749)) (lf 15906480269) (lf 62129856946281) (lf 116561118134336))) (node (node (node (lf 1006739467) (lf 131953073193006) (lf 1006739467) (lf 1006739467)) (node (lf 9002857885867424759956) (lf 1071986464089030764) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 2056413) (lf 140204310388959)) (node (node (lf 954862087519248530) (lf 1130494775062216712) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4094074909) (lf 9076861008551869251592) (lf 4094074909) (lf 4094074909)) (lf 1990891) (lf 3408193)) (node (node (lf 3825524773) (lf 1130494775867523092) (lf 3825524773) (lf 3825524773)) (node (lf 126458200129735) (lf 8707745999584586399782) (lf 126458200129735) (lf 126458200129735)) (lf 62129722466349) (lf 3383707)) (node (node (lf 105015240155303) (lf 1130504673351368752) (lf 105015240155303) (lf 105015240155303)) (lf 14430150867) (lf 132507057856689) (lf 139651667968076)))) (node (node (node (node (lf 872488965) (lf 7822320292945868685340) (lf 872488965) (lf 872488965)) (node (lf 4362477615) (lf 972878684984377400) (lf 4362477615) (lf 4362477615)) (lf 9003002017000365523092) (lf 134706483601589)) (node (node (lf 774704907278172292) (lf 116561655005256) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7010591510958326464662) (lf 8559955857719852957704) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15101305045) (lf 3318163)) (node (node (lf 1286299) (lf 1130538755527983112) (lf 1286299) (lf 1286299)) (node (lf 4228309023) (lf 8707655914397899292686) (lf 4228309023) (lf 4228309023)) (lf 9003074085041038983332) (lf 3539279)) (node (node (lf 3154485291) (lf 1130500273559961622) (lf 3154485291) (lf 3154485291)) (node (lf 15638012103) (lf 9076689898154307928120) (lf 15638012103) (lf 15638012103)) (lf 139104127393965) (lf 105564659515436))) (node (node (node (lf 1105927) (lf 139648580960286) (lf 1105927) (lf 1105927)) (node (lf 1080969475564880044) (lf 1062957274601717828) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 135804116164759) (lf 135805995245751)) (node (node (lf 783713206178758790) (lf 9372081008709192351820) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12886417590) (lf 6789149491433807593480) (lf 12886417590) (lf 12886417590)) (lf 778327) (lf 3440925)) (node (node (lf 12953313437) (lf 1130522263121756172) (lf 12953313437) (lf 12953313437)) (node (lf 11806208975238779568176) (lf 8560036930209727168534) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16040911047) (lf 3228003)) (node (node (lf 90673421238057828838834188) (lf 792723704772952100) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980235) (lf 9003056061838852423768) (lf 13758980235) (lf 13758980235)) (lf 140203907735783) (lf 105565196386356))) (node (node (node (lf 13355901063) (lf 139649520484396) (lf 13355901063) (lf 13355901063)) (node (lf 134702591025331) (lf 1062968269717995608) (lf 134702591025331) (lf 134702591025331)) (lf 119311441764553) (lf 2056427)) (node (node (lf 1220629) (lf 139654889193596) (lf 1220629) (lf 1220629)) (node (lf 1466539) (lf 8707745983091911983112) (lf 1466539) (lf 1466539)) (lf 1843417) (lf 3457325)) (node (node (lf 125355869642884) (lf 1130512367651176462) (lf 125355869642884) (lf 125355869642884)) (node (lf 125908377247941) (lf 8560118002699601379364) (lf 125908377247941) (lf 125908377247941)) (lf 131957033566408) (lf 3277173)) (node (node (lf 8707709976289488486540) (lf 1130512369261789222) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1504262753647902734) (lf 62129856913457) (lf 138551351017536))) (node (node (node (lf 11476787339) (lf 131953475846196) (lf 11476787339) (lf 11476787339)) (node (lf 65424767508519) (lf 1108015261108060268) (lf 65424767508519) (lf 65424767508519)) (lf 2056415) (lf 1148555359906676926)) (node (node (lf 47832447049751) (lf 1130504670667014152) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953559221) (lf 8707655913298387664908) (lf 12953559221) (lf 12953559221)) (lf 7852597349) (lf 3178821)) (node (node (lf 3288653833) (lf 1130504671472320532) (lf 3288653833) (lf 3288653833)) (node (lf 126458200121478) (lf 9076843010646034153510) (lf 126458200121478) (lf 126458200121478)) (lf 110016382146554406048989228) (lf 105563585773596)) (node (node (lf 131403519221903) (lf 1130512369932877872) (lf 131403519221903) (lf 131403519221903)) (lf 1744981) (lf 7986913395) (lf 138552693194836)))) (node (node (node (node (lf 4630683653) (lf 138548935098396) (lf 4630683653) (lf 4630683653)) (node (lf 4362477613) (lf 1062950677531951160) (lf 4362477613) (lf 4362477613)) (lf 48934106488855) (lf 134705544077493)) (node (node (lf 918828892453707908) (lf 9298122893429356281928) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 9076653869361651826838) (lf 7305586267904576503816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14832804045) (lf 3547567)) (node (node (lf 1286173) (lf 698140415009931276) (lf 1286173) (lf 1286173)) (node (lf 12953575607) (lf 8781695092272004923406) (lf 12953575607) (lf 12953575607)) (lf 7047274567) (lf 3277145)) (node (node (lf 11745452171) (lf 891797948437413910) (lf 11745452171) (lf 11745452171)) (node (lf 15638012101) (lf 7969885260326791331908) (lf 15638012101) (lf 15638012101)) (lf 9298240007368015970476) (lf 1409068))) (node (node (node (lf 1543626759) (lf 8855220876281263800364) (lf 1543626759) (lf 1543626759)) (node (lf 12282405043) (lf 1130537660042870852) (lf 12282405043) (lf 12282405043)) (lf 8191327264458147414166) (lf 135805189939383)) (node (node (lf 3288440841) (lf 131955623329876) (lf 3288440841) (lf 3288440841)) (node (lf 1007677) (lf 8707610875103090622472) (lf 1007677) (lf 1007677)) (lf 8523603999) (lf 3408159)) (node (node (lf 12886196380) (lf 1071941932861472780) (lf 12886196380) (lf 12886196380)) (node (lf 106115557171377) (lf 9076770944255903072278) (lf 106115557171377) (lf 106115557171377)) (lf 15503777959) (lf 3211625)) (node (node (lf 130303739125925) (lf 891802896575283236) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249052438445024641036) (lf 9076870070726705397868) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 140203773452463) (lf 109963377180726))) (node (node (node (lf 4899020805) (lf 8265006131814288850990) (lf 4899020805) (lf 4899020805)) (node (lf 103916265447589) (lf 1130537661385048152) (lf 103916265447589) (lf 103916265447589)) (lf 123159866671304) (lf 139104664527037)) (node (node (lf 117108525670547) (lf 1130481580922486792) (lf 117108525670547) (lf 117108525670547)) (node (lf 2056363) (lf 8707754990291166740488) (lf 2056363) (lf 2056363)) (lf 942183) (lf 3506479)) (node (node (lf 10847144912193109417990) (lf 1130531059349127182) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1026932878649892996) (lf 8707908128071660404772) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 15906726059) (lf 3252619)) (node (node (lf 26941189316623) (lf 1130531060959739942) (lf 26941189316623) (lf 26941189316623)) (lf 16174915785) (lf 7584161841) (lf 123158724870216))) (node (node (node (lf 1155085) (lf 9371909859828724056118) (lf 1155085) (lf 1155085)) (node (lf 101717107957927) (lf 1108016360619688046) (lf 101717107957927) (lf 101717107957927)) (lf 1728667) (lf 8523849793)) (node (node (lf 118208171532435) (lf 1130512367248523272) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685058221) (lf 9076770938758344933388) (lf 12685058221) (lf 12685058221)) (lf 7852564549) (lf 3293509)) (node (node (lf 7046750217) (lf 1044920335634071572) (lf 7046750217) (lf 7046750217)) (node (lf 40136939708425) (lf 7969876242132420296752) (lf 40136939708425) (lf 40136939708425)) (lf 132507057873069) (lf 1277980)) (node (node (lf 7010555477762724118670) (lf 1044931880975925296) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 64327403610133) (lf 16577880275) (lf 131956428636256))))))
set_option maxRecDepth 524288 in
private def p21299 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4d2334c6510cd12ff602a8bfc887714ec21d4c9180aa3242654c051195131061958c40813f194c04f4bd5894a2f525f1c3cd06bd076e02581f102d107560ea82c903b5114e2228be308a533c609580ae99df173c2a346b5870e1ad2676c04d00c933ae00f86b499d30134673c53706e5339611c873304752f3e1938bce99c7175c2a346eb8096327a368c6eb0da1338613f82e299bf01240314cdd808e019266dc04719b3018c00480b099af012c0314069809601a25fec29517f93356002870299a70a2c668c53d02cd333e0b5816904fe07aa63cc53b18f11ad627c8c82881f1ad419b4407881e101a666c41f06d1332e145871a99930a2438d4cc780a60dda64fc53d193d07060e082e2886710e42194cc58da2138c375873a8877015c21d83749987127c20a47698a5a17a42a847458ed21d12660c4ff0802183a65fc1ab09fa0ef42bb4cbd868608ea06dc3fd003e036a65dc3ff08a103f605180fc889f19f42274cb9804a019265bc4e70b8932d6297854e996711ec23a843c99630b5c0ff4767804a018a3b1c54f09e206842da82048e3b008c03146af8046019226cc7670d5d098626e84d908460a7c13c87070ec618c212ac26104aa0b8a37cc6f907fa1da438e84528aef15642bb4caf84e60ada07dc0cb01f532b6092813e995704c40574ca983e2308a219c4330909329e092802b013101de03b81a2988f00f464742938bfa0b8a148c29105260b8a39ac7690e6a138a32fc5990b3a197c62347638e4e1d8a3acc01907f6111430586ff8eb21bfa3adc7670eb5329629883910a0e154a651c071016132862ad859c993f0a2c0b54c9d80320d3a64dc55b0b8932662f0852d0b89325e35386be992b06841714c9380321112648c533184d323e293841d06d132361bc806a99172fac3814c8989de172a643c7010e79111627f83fb069d110e221847308892ffe02c8bfe990b0fbc2204c8387fa0d3a3eec343027d0b3e20f87dc853f149c2118368853b0a74167829e9903002c003810898ff001c08546b18e9e1ac263ec3ad00d531ee02983728e37016438d4c79885a0dba317c4e30c5e1cd43b4875c98ef0e7c283854c98eb11bc234832b0ce904460118063001a026a086c111001e0432155c2ab0f71168e01681528b3f168c273859e8daf1d4436b4c73832e07a2203c407090931c6038809698df0a1c14182e298db03340854c6b819a03c2634c0e704dd200e1718601049119262fc86248c8b191427686488ecb0c8440146e78eca1b9a633c1d303b6066c04c4c658c86190414a843e98c70a3421f4c6180e2026262fc11d022e02621f8c3f10c09317638187558ed21d5262dc071015d31660cd801298af01141b447578e9e1d5a62ac23f05c5314e29c84f098a306640ff4c4f89e219542ff8484989b14b42a747018ece1c02625c04900c917ee32a85fa989317140cc82e2988f06f417145fb8bf61212622c61d0cc9310e06680ec8cef0ecc24483be813f132c1988676813b0274004809e9883194c263863d0ce930fe339828b040d30f608a8319015204ba61dc6190c2613c2333c653064a130c33a853505fa126c3338c398ab630ca61bc4c30d31200e0cc822b04091a6632983250ced109621286990d811ffe3ff88030d121f4261ac4a50ccd30ce32886650cce17e428584f081e708bc2fa40ef81de002c0794c31804e1a4e289806d84ce0562035c06d000e01aa348c03306b9001600286930d2130be2b083b8985b015c21d853b06ed30ae1978678985314242a84c27851205aa612c32b0ce51ab629f81688d2f1a5c356440d8bd602d2202c405081a1212611c53302d1308612382e28e3f08fc14c46958d2a1c7c22846798ca619e24b2c1f118311aae01a801280070fbc242400180060004355474d8ece1d323acc6970eb1258e4b289630909307e28a803506bd307639386fe983717cc11c46ab81b61aac2284c19826202ca60bc5f90c8d10be217839506e130561cb8c138a620dca608c42f072a0dd2607c3fd0fb5303606782e280fb047403e41eb83de07ac1714c0b8e9e1c7a604c079015d301e29b8c058a7e08025fac32106891af65fa86bc98071a6c3614c018ca619da5ffc53f06e52ff629e816a97f703440844bf9819a04225fbc78902721dda389c71317eb1dbc3944bf3893e104a5f8c13b027a1dc25f4c53f06ed1d7e5f487928e8f1dbc38946e58ebe1d1a355c6e50d552fbe24d830317db19443334beb8ed21be238dc53f02d51c56353872a8d371a6c38a46d58ed61b5234cc6990e352fa609b878297cf0be45ec4be588a22f8e37c86e58ed21c7235bc6e50eca1ada339c6530ce52f8637c87690e7d2f7e08c811d015d2f7629a85c08aaf066410045558aaa13942ab4bdb89da13bc2e046a989ca139c2e0469f8a6a190a231c4630d520f6434f871697b306640eb4bd7876e12125eac651060e165c33445c9861a1722377c0a10d361a9406246b58dde1a9e3b586b48d3b1a7435346e38ed61b8a5e9c2f3092a2f125e8c093029e07625e7c23f0e67066417f82e28d9708e40eb45c9847a09f22e3c7670d9502d62e384eb0b9102ce059800d01691b8634f86e08d1f1a3c39984e28dbb1d4436e46db8ede1b6a5e6c3ef08292f2e02380ae97931bb45e3c76f0d791b1639886c4978b044c0408123018a2f0e35a876b0d45) (ReplayFast.packedGroup 6 0x29dc69a8bbd0326062c5ce8b63050a09fc6914d35989a03e2696c4ef09ce1892678c1f10469333e066826501e130660ee8c18995700c41358d28885700d41b044278856109c2424ca383e2328a654c4d718370d0c0a34be3871e2c1a5dfc04f19552d0e26b8458965b141c1cf8b07805e2f8a367c41906ed1496284833f84ca056219cc531195107361da85648393135c1f540f9977e03f45778a7914ee07340038d35177a03e4583802d16c605c40c1818716f22e4c5ce8533199e0cfc0e48d2c850314242a940f981fa2bbc07c80bf172503e669a8bbd06722de429280f883eb0e9c2aa40f981fa2bbc0b88b6300622cb4284817b173a00ec003800b001229e453b80b916460d0c2f98c1b047607740fa8199029e070c171854f09da0924139828102be2d0c36780cb0d6233c407c4ca9872e31ea19cc0fd15de32a419c4d35800e002407e8aef02fe06440c58b7917262d8c0168b0701fa2bbc05c8b2303e202c219cc0b9164507360e68339160d34ce29985529a6317cc2aa4d2f8be631da693c1c304be054a19cc0fd15de29e453b80b916460ce45de817f032606440c58b79173a2e4c5b1805103e205940b4827f050a1394691c15902ae097c5d9c1bb05c50ce607e8aef14f229dc5d98b9319522de40b8817b16c62e74284815902ae070c0dd825305c607d419c8c1a976703f45778a7914ee05dc0c18b7916c6014469341cd977e03f45778a7914ee07345b1818b02e2060c0c38bbd16f22e4c5ce8ca90a662c8c5d981c9199e01646914bb381fa2bbc0e68b6303062e4c0c58bbd030e2ecc5ce4d2d8be608ea695c4cd028d2ece2f98cbc839b03f45778d2b173a07345bc817f02ee2eca695c0fd15de06340c98bb397262ef40e28baa839b2efc07e8aef14f229dc0e68b9303222ef4693805900a22ecc1e98b22839b07340e281570b4613942738253199e07ac006816703460a1417141cd84be073207ec7c301f934a628981588edf012c3b74d1b89ca0dca5dcc2ff17b12eae284815681fb2eac07e8b9317722d8c5e0c02719bd2ee60c2816d03022ef45bc8c91173907360e6815297572eac5d9804d1782346a5d5cd29177201ac07e8b9307562ef45d5817916f12eae1bc8b43083e2c8c01f83ab177a147c1b4870317d6012c1d08bab0dea1d9c5964d2997822c1c692c0230e712f065e0806a9a0f009c0324c87804e07525e0cbc107322eca5e0cbb91686349459183790086107c1d58bbd0a3e2f0464383689783011c07e8b93031e05e40c28b9d16f22d8c0fe8c31177e2f042eb8d069a4f14cc284816b02d205645e781569a4b03f405d8b929a3314540ac4cd985a2075a07ec0fd16f233645918cbf177e3464691c3d3176534862f985509a3f012c38e4d19873201aa07ec0fd177a33561d5806a995f07140ab40fd8f862ee464680fd165a14840be8173173a2d8c618802717820ffc6578bb319be2d0c5edcccd083e1a5634a87048037032c037801b17b532be0268d1897b7335466647c3875201aa07ec06b01fa0ea45dc40fd804a03f466f8b4281fb009466b8b7901fa2ecc0268065073634645de40fd804a335c5bc852b0f8601ac1bc8ccd0e121b441a18cd9164600fc07e8caf02be07741f1823881fb009466b8b790a561f0c0358379199a1c24368834319b22c8c0a280fd195e00fc0af81e50bd62efa3e1c44901ea0d94221841f16f22e7414e82750f8503f607a802519ae2de4295841f19b22c8c01f8a7914ee1d9c035800f06f2333438287090d621b4407e8b9d068608e40a3823b03ba0cb40cc8305024a057c09a820903b20b8c13984cb17b609941244cd9808e018c66c8b7900d6009c5b1817307562ef266cc04703e2336268ec01101e1346e38e8b069a3305cc5b1876f804e018a0fec1fd0edd33360218ccc852b14f414a8c169a2f17dc22286310e6e1bf268ac31f0689344e0d084f09a231cfc2a340738ac601cc0d14be197c2151a5fbc53517ed178629685030bc2153a687c3fd08a134362f48c4c9a170cac171411f823e342626681409a0f13dc2a340fd84ea03f40af4d0584d2104237cc6f90de9340e24b84129a0304941fb80ee99ff13fc1a74b5588422d5267ec2c5054133ee27d865b0c2133e6297855299db00a46764ceb84820352645cc8b06d132fe0258bc498cb01341b84c458c8e19041948c3f899604d203ec3b700f92fde5ed8640978b07cc3b7c53902d10dd629f83748ed714c41ba465f8a16197a3b0c53d18c91d661c487588ea30cac61f474f85e22f1239dc383059d098602182608e73011c03145d38ba632fa398c6511889199e3338c368e5f2fc45fb412182260482097c115025d1976326865c8247044c09145c9854a1722096c11502591bd61c38cea8d8f1bd436346bb8dea1aea393c7310e5d1c3e398870e8e0f1c9c383470d8ea21c32352c7510d490b0e3b582c28e171dac38546e98ede1ba239bc74f0ec1138e39d84e28e4b1ce427147238e6e138a233c72508cd1c8639184668dd31c8423342c38dd20b0a67bc53706dd33d6024871c988f0e0c62343f18caa0fc261ac651186933ce25e8c3c885f015c2174c2780aa309a608c057182130a62998c2881ab046c06a46058caa1812338c6530ce119d632986748253045c09445658cae1592332c6510cc9198e32886628cc3194433041358232)) (q (ReplayFast.packedGroup 6 0xd4c4fa853f089211e423f8c9f08820dda1a9c995089227fc08b847908fe0d9428f8381083e333421f870317d624ac478873b0ef60ebc1a9892f81061f9a495c029004a27c437a89709247210c4fc476b8a1a0e743acc3cb06bd06b60d68d8a8d63140c1c8c5ed0a9d06b60d38929035a23c42f685030a9e0b74169852d0a6608041c843ad89fe1d620d6c1ad034e1ac44fc83ad0bda1552358c9f1004a25c4238847f08920ff420984490a0611e423f85ed07561544298852f13ea282c21e837b083a22521d1c5ed0aa106b60d38503006a00a401989b711e206b44b84391823a046405c8d92835b11e423f818702e227b44e48c9f192214cc0b58a0b132a09cc01c81ad13f2110421080fb0d621c1462389f507221daa0d6c3a30aa5069e16e82cb03ae362c0d38a031252248c4f88035005226dc47881ad031605c44ff89c90a0e0e8c69941ad805223c44fc8035136e06b423c847f0316061c0b889ff13da272464f8c911416110464089949247069c4948a03090611c41a383bd07a2248c08b80810ef1248e2388483068e0f440d3892914060b2c16e81d712c5069e0d3893d01761d8a48ec37b1077210c52b476397be25820d5c39519cd069e6c582cb05ba075c241847110761d8c0d3892300520f440d5891d18460eac0c28a32835711c4014848307a2069c0d589630052308c0c28a330bce0f9a491cd8b10761d8c16582dd03ae069c5ef80bb11b9210e08b8119108524760d589629087135c0a041a791b200a40138025034e248c0c28939108614b41d585e71255210e48e8923125e0b2c23882d908fe250c1388417108524ae282854c8ec702fc41d8bdf032224e4296893905960b740eb82d302ee060c0c68925124624ac0b485090ec536660c189c29b2f0ef41c5834c8ec713bc3b14c8188421e6a60ec2d908fe327c640492b85b211fc4918939125614242998c9f1b2d1d2e3a58c1d0699365e2788c819b121812421c401049e210a611cc23006a00a44744c2391f2009c4de483b85ba0b4c41d893f97be0812428c289190120ee49f883b10a223a46c7819102d214cc4e14851907624fc6c78183030a05a42998904907724fc41d8923030a05b449c8c23124920ee23884831b1600a41e882cb05ba075c49f8d97034e00a46cc89bd077a20ec0f0885113653666014818502da36641de8a33184627426ccc2151075365e4e3818502da365a4b1c3bd0f3124fe6c5802712c624fc05f890c9b2f27946118a6692c711c4241811d02361aac1e88d8b004e0b2c16e81d712c623640bb892502d214cc0c8893892c7047408c81ab12c60ef441d8851016e078a428c83b08f20b4c0b4853d0cf216bc428496391f205dc4e881690a66064451941a9885a0a6a0d3c1a7035224f20d3c1a7035627120f1c96303c6077c4f24963890611e4238847f129a07844b14d95823a046405b4d93816e253a6c8c17111e1363e6c7816d030623b26c7c9b302ee23a26c6cd8d030a05e44d94d8d938605b44ee4d8b8236047400941a98352248a398c4a106061cc234ac41d0d2a323a6c4c26702a934fe04381228de3122404381231a7e3602373c6e70de1361e32b85618ac212126c2c0ff0206004a6c1c443088e0fbc22f4d8189120f026bfc5870afa13c26bec6150c3613c26bdc4ed09ca18926bcc48d1ae935de10d8061019102460488128837311ec23a8440836706e415d81b29aeb0bc404081229943178c6504d59861219925cecb9d09092d7e2548d58969b0b9c1078d7495632ac45af817f1699081e26386748407081c16882029aeb065c0da4d7387da1ba26b8c5bb1ad935be2618d6d865e30026b5c49b17d935a61fa80d49acf0bf45f64d6580a205926b1c4c70d31358628781568dc307a437083d89abf18045de46c58d8a07a236fc50f02a91b1636286de9abb144c28786689ab7065c10981b49ab30c245f643c187660f026abc50b1941355626186788aff16242bf84f09a8f0c1c6a346c18dce1b026a3c49b1a8d059e29c81669aa705c45b447198d761c626a8c1d11a9f143c0ac4d4d87de10fa6a5c3b307b1352602880129a8f16345f64d4598060f626a1c53b06dd350613882d703a51c5e23283c08dc31b8438b4d3f8e1a1ae269ec3b90909054e01881529a6b14240aa4d0d80ae0dc267fc0850146084459ac12f1573031454fc6a50d85010659a8041008a010c54d4041966a2ae40208a9e966b00e401d803d16692f961fe801f17ca0d3a5dec0cf04912e4e69a82e296f30cc4265867496c7130c33a423383ee08ca577c05319cd17a62008cfe81fb14541ce8b0681f317a407c80fd15de07f45bc817117262d8a0fec05103f92e4e07c80fd15de05fc0bb8bbd172614246864d3b900a202c33d880c9a73145401a81569a6f00b40ab4b238a5a15422f4c0fd15de17a45bc8b2302fe2ef2215c5150855349e1a184d702892c8e2f48b7901fa2bbc591817116c52c8e07c8509164634345c94b238bd22de407e817715dd149601885248bfb0b8c2fe82488bd303f457785e9172602f45914d23805e0d721b1c515006a0d8a5cec075185d29e61ca83728bd303e429c80fd15de29e453b81f302d2059c00680071a4617a45de819303162e745b1828504fe349c17181bb1a6b158c0d14d2381f207cc29c8cb701f207cc29c8169000e059c07e8aef14f2) (q (ReplayFast.packedGroup 6 0xe7c531851f073a295c1bc811b023a02f44e286ab0286260c3d6805100aa258400d89a6828702f44e28515006a01b41d08909073e298c0c9815904ca287a05ec06d074224241cf882a805f00bc49e406d80da01ac484406d80da077c531406d817a28dc3578007022e11c423f81190316064c0c889c5143e280c28a815900da0d0c1b082650286135c20a41df817a28dc3578007165a34c416e82cb1406075c0c18bab138902f635782cf1406077c028804b12c202f448441df859e077c50189e102ee24220efc9e1059e280c40b86af05ba11e4169847f008e0134024884312c207fc52489a714ae10fc0ef841f10c50b3e40b86af08f211fc41d8909009a01244218a49134e295c21f82ce9077046408b8841107627840c9818714c627142f98c28907720ec41ec119022e1f7241dc17b143d205e3578007102e24241c5837f14c6292443589e112221abc003886b13c214c441e85091a41205e357804d123a2922357c91f14c624bc51b86af070e20ea357c6af127a2f7c4b088170172242240bc931125e28dc23884830d5e0f4449e82dd0596045c23f8843004a009c52b8413130607641fe88171122021c425493197be2584357893d01720194484492f823a046c009811d02361aac4e2891f14c600a40c589088d5f247c5318117023a24bc4988097038a27140c586ae9263008c016890903162712017c02f079a317a497ca03123e298c0c886af8d5e2422492c2dd0596045c08e8099013a00b40e9491f982a29245ef896107a629bc2f38554923317cc0fa491182e2271246cc209046921ae08d811d00b2004a420c7dd143d20f60bb8a029057062c5314825897e04ba3d6c9e102fe298a3acc47905a6300239dc0590d591be608b8119027d0e461c889c9032227721c8c17702fe27fa13ac11702320502084c10904ea0e4405d80bd11b10e4613a8109016e0e4446c891900a205dc492439184ea042405b8037022e046405f88dd00a6014402788fd11da2394295814109ae240420f86f90e121b4410a839102be09ec48a46f991da14ac16e82d302320da41bc838106f602cc48288f90402141c2a8c5e716450e4613a88ed021202dc00382dd0596363c0bc89050a122eac297839103ad09d608480b7009201340238551108609d449880bb12a9154648f80bb129109d608480b7008e154420f80b7009211e423f804d087e09d22a8c9350176256213ac2d3016e011c16e804b03fe042410a87ac821302dc16e847905a611fc08c89290212253c05c88f10092012c0268843132a07fc4fa89f9087e107c13a80a7104909d605187ac834f27244ca82d305b204644f6829704ea20ac051885a8213011c029804f11e226544fa811708f211fc08c8141108627e421f841f0e761dec1ee892e816f069c05b810903c7143401483a10eb1042605b886b004a009c2a881e30212045c08c8185107a25ac42088431382050426686f89083363441e818510820e1c29f8a79138121ae03180b69083061441e837d137d15460f1893902122f7c05d895c83c702dc08481a705ba0b2c23c82d30a0617b41d585510a5a14cc2978d8b040219e40138d9503a2078c16e82d30402086c420883f0b4e271c0b689e4907b28cc0c289bc86a7156c64c421d947606ac51185e91b1229ea0d5c9c7144614944c340b786a60b74169893f0356087449c8109023a046405d80b712b908761a98109034e0b7416585030bda08740e8883d0a9e243408e811b0d560b7416985330a6214bc6c588ed040200c40f081f511c2245447e88f908f211c423f8901087a104c1fe841d10d520f60848bdf122214cc41e491182122f7c16e835305a608140b4883d82ee249405d894c843b069c41e821d17be282c084486d8bb2219241ec5ed0a060f2c2ce84eb18ed08760848353034e23e448685ed0a060b74169847108fe250c60e88ed040207846408d890a4a24444708417080220f410e886c9903140c2f68c1d11da078447a82cb05a60d142ec833510c13076299854e928717b4281854f0a66363a1a9c1a70bc60d4c2818c4c86a7069c1a981ab0212250c4824c059afa19924a1c55b02ee060c0c689dd1386286c29c850f183a13c21a9c1ab02120d4c4a180bf127128ae33a89638a5a17024a1c52d034e178c16582dd03a2143c2a743538356069c2f182cb05ba07442878c4d120906ae0d382dd02360b2c08e835312c606ac35581d1128506ae1bc8ce714560e341c58385035528ae47e837d11f1258e084819112c627c4084496386a60de408482dd02360b4c08e86ab12c623e41be88fd145608140bc86ad11d928ae16e82d3023a046405b8c0518f50d4e084819106a506ae51781ab1455250e2868942941702f405f891886a70d4c421890086a7042408d811d06a6258c47c86ab13e306144744963832204224a1c3cb19410d4e1a98108925700f41b4435383220d4a076c11b022e00c40764353831e13e446c88f5003a06140bc88e911da0d4c37a844511c232ac4884353993e245428e844908f211fc37b8beb0e021cfc2a385d7121a14e461388e5088233341bb88fc835b156c629410982120b2c08b82d302320d1409f4109835a27fc08d811906a6042414489c91256362a491c11b022e11c423f80ed1a0a03aa1a9cd8b124606b44ff892906a62724495c17302fe26dc01388f086a7) (ReplayFast.packedGroup 6 0x19d4338830b0b4a351409743a3866230fa15fc5590b610af615f82bd0e410e6e27c8be119250e5e27a8cee859f0b3c1cb819102fe2c421cbcb1502ee2c4a167ca8d151e05e4548426b951a05b4545421d961a2c440b88a8e83c7046c08e815483bf001c1b941cf8a0614c41d141ab80a2316a0aac02d0025052627c834c80370e3c1e58c1e802b008400a8149003605540d589ff031626da0d5c1911b31006e0a4801b021223c4482802f13e105260a48155821200be016802e8293006c01f85330d6100fe6c789c91b2226da00ac021002a00fa0a1c41d0cda232a00ac1cf002a006c41e8180802b050c00a85a5039e071c05e80070bde0b741698bdf11b1050e2f78503196900562f7847905a600542ad8a2a802b073c0a48503108627940a18a5b14fe05c40bd80bd038e053451181ab002a055451d8d8904960e2453d821d0bee069a0a4c5030bde307400d814911ca23b442189010bde140c23c82d305b211fc65a84410542245413d842110fa178448686790b4e21fa0a4c01b0292077c0c080310179077e42185ef0a06046c23c847f023232d40ef8923000e042c21e85310a9d05262f7814903bf0e7c2aa414d806a02f20a4c01b11c2210c48085ef08e211fc20988f907fa006c480850308f20b4c23f8cb5122a153c2f08531121a19e447e843d083a19b445e403f807e008207dc7570c1d00fe41e803e808f179407d403f80360524023803f0299011e47a80471209052600d80db1086052405e81c70062001c01a8bc50be233c40ef8c2311ba23844868905120213e41c38be508320f4c5f488fc83bf077c23f8471082611e41698c0103c6064c4ba8a0f142e0ff4126c5d5117d078e23f84710826294c519897f07fa230c2d388be81b7036c48288ed02fa23d20efca230326299a0e7c5030bde30720c0c18111d223b40b788f4828727940b889c681db050c0768904834f1bfc66040fb8a7207cc64d40db81b603ea0c0c181030e05ec4d94181939a05c44dd414d9436062c4dd403f832600fa0a1c14313ba05c44e1414382fe062c4d940fb943605fc4e640ed91da05cc47440db832605ec4ee40478312064c474403f920a061c4e1402f8a1e073c0ab401b99aa00bc024801b0236046467a80b7021603b40a18bfd01b500be00d802f004a33540ef402f807e31f41d5801b01f600bc281806900ce011c026814d129a27540c0876907a627920c0c503139206044d98157039e04220a6c24d08f211fc21f801b05a60b740ba816f04d607fc0f1814d129e107c0d3426b8a0603b43b489bf12960f4c4e3424d932205d40b7899501da263a0f1c9f902ea27620a6c9d502ea27d2017c14d142e25d44cc847908e211fc1d2839b0826283c21f802f142505364cc8a1708f211fc033804d087e284c20f81e3142e25d4238847f0826283c1fe837b112903ee0038023016e17bc1d58554807f006c1358027007e036e06d8a1b138605bc4ee40db81b606240be89b281b726ec0b989cc807f008c0138029002a036c0a6899912ea00fc4218a16807f001c01180b7197e288c28d8029141e005435a83870dee1c0426c8ccd14261ab438d8be903e209cc20c8951007e03ea0a6c007004e01740c4898f12d6308c27c884313820e1c5f28419083e2fa44df40db85960b6413689a312fe286c4e18939019609344218a330a0225fc08b847108fe104c52980db07fa1a5c40986c901020532135c01b03bf09ac50d81df01da270c0b78cd713b9077e00d8a1b03be27fc0ba89dc84d7006c13581df059e27240be89ec859f063c0bc89cc83bf012c0ef426b803603b4135818902e6335c4e6426b937605f466b89b28037006c41e826b008e012c0268049132226544a4899f02f2268c2f083d3135509ae41e81df8e3a02da0a1c47908fe01ac1cc83a9087903b601380bc8037006c01180070df20d0c05b406d8a6a171200dc1e301ea11e4238847f00d6018c1bc83a907560e6401b8047009610fc491841300da03b428780bd02ae073c00d8a3312fe29140178a52803714840bc894f125227e44fa801b12e103b623f8471082611e407a843f01da050c0ef802f138205cc52941df948a05cc4df4143937a05cc51940ed92fe05cc4b540bd838e3582036c47f08e2104c23c80f5087e27644ea89d112da00be20f83fd0fe1008608c806d06f200bc51b80bd138a008428080ed12120ea41d5839914ae298c524851f02e606244f08a1f0286269c666870317d6320c4c180251245050e4288cde81db02f44e281170232061c50f81830fba280a05ec0bd004e2424003802d127a02e43b140bd81da32ac0368379017a298c1d38a57072e29241d58909007a03b44c1802f146e0ff423f847108261424165869514ee17e45f6862081db01b405e8a63075624241cb8a49005e28dc1d38a570a120de408b811d14e6324c37b8701188e29dc297854f0be60f7c04c8108817b00bc036847108fe02f448483a902861044076806d017a24241d48a57005e28dc1cc8a490a3e13e41bc811b023a260c00f8c830dee1c0466689a70092004a0a1c06d017a24241cc8a490752295c0178a3709f20de46188a1f0286260c5f2817d083a107c4f08a7717fa269a0a1c11b022e09ac07540bd8a8202f4524886b0f5902f6036805d0a8200bc1b28843075d00be017806d071e29241d08909007a)))) (q (q (ReplayFast.packedGroup 6 0x31de2508c3b0cc931a6171827f03fd317e2548c328c47144c3114c4f8baa174458e4b93802209145c948cf8612233a2e4c30d0b9125660048958987f002400380ae97f7144c2784bf58a22189a13ec23d062e09f225dc4bb014e2fd249fc305127d24be02a8bfa818f028c063431b863624ba601cc031a95308e2648c84983b003c07846b7847a1ada60ac03103a1303e29d8c4e8587065c17682c290d7163c4354bf58b5e352a34ec69d03692fce0048d1c92eb25d44864be9860e0b8a5f2cbc30e39172615285c88d6f0bbc35b812093a327445f640b18022003c05849d18b0627425efc24705312f2610c80c48b5308642d44bb38d4e04822f0c3070bc12e7619182b506891ade06c86b696a717e43214b458ace359a591c2fd0cc9264619589908b530c642d449a78a6213c24acc00701610ca619489a68d6b356c4ac86b4962b065c0f44aa982c207fa553c1d3153f00b4547c50902b129fe55c890c8dcf14240ea45c98b921b9c19b412185de123c06c812090870c5c4214a7b89ca188a360c0351a3109f607b84b904fa1b040964a79845e2fd235bc6b704a1018e005800f00c5197624a82f50cba048a308c1d703a618360168d2884db00b4015826c89bb184426e860c91bb16f446e4a778a72170250dc125143529ce0068007013529be181861d094219a2412c31d104903a61ac80e917e528ee51d802704d9299e2ed890a937b0464193828903e226f40f54a639226196c485408b833e022c03e4a5b861a0cda4eac4bd014a275252bc4ef09d6191a422c21b108929266b68673098e14f43234a45860223940738a1a835708140d58200947709b450981568b37143c2cd4a378cae3252515c49f06a21042511c0a51572285a50fc2f717e9285e18b890c9263195449848cd840a07fc29c816a8007127c00147d18fa22332467c4a9142e2d7a048c4a7060202423e8c8cf0fa1286e5098d3704d9285e04f855b13a1284e136851304dd283e18d80a70b5e12ec1d986e0895b065c2564a0b814612b22d4c0a30b5224ba362c5a50d89280e0cb80a30b5e250a4ffca9f018127e61a28323028127d64ac81b493e31ae44f6c70d07812796264813493c305c40f349a78992041409a44ad8b56250a0f4c319178e1b6c09781e9095a269a0d7c959035d197635d865c93bb0c941a24189956e2a9c0c48abc93b311f4237841293471ae436b81b28e3b029c062442587da12e421240238e3a008c4d149cd939a2d4c6a98aca939b27340bf818b1689275618b80c68e831b943a049d196f2027c29a8c3290bf089410a885e8383194417f84a90d922d7c1348257038204a20dfc2ff04a606fa4e6caa902e62ad24e4c32104560d124cfc2ff029e267a4e3c5390b85271617f861b0b26198a4e1c58d0be9270617a8500937f06340c8817716d526f623b81349377131c6b649b78ab623f23b6c23f052d0226044808f002519763b6865c837f06fc17149b3923a23dc0c78906923b23cc4f78193140121064f789cb02f623ca357c2ff123a071413286ae8947128c42041698a7a01440b449ab8a9e31342978672934f169460049a3801a02624a4c32f12911cce1968732902f162440b499f811e0742467c67f119d239625188e49333029425e80c6932b0b5c13849918c7a19e22d4c5a90d8915ee0cc83030b1a08b4334826703a515e6181896c89b715ec26d8578929316fc2de8948931f163c0ea4987921a029455c49838e160f024bfc58d16bd25d664b850092e30b440ec496d8b1630d2174c2e90a0125ae188890c92c311ac23d83d0926b08b40cc832f0b76136449a853d0aad257632b819d05c524be25f892e927f025449f469d8d3a1b62071c11b04821cca055c0ad01550246071809092b31b5c35c4955824e02545ce495180aa05a24a7c62104dd253606e80e30025252e1808c68912b12442b888948c0b139465b40ab8156004a121c2430c09069e0d385e892931ccc12184f0928733cc18c86c4927f129c094493d805e09c2465c63b119524d61008935040924e668982e2926f00b45d5493580a205aa498c24305c524be051812e86ab0d5430f8516925313a4272864692470b8c0ce84f091fb0bfc47e491f97920cda48ec2ff04a62eca48ac011021d24461e783e8921b029425e812e9213053c0ea48fd83a623d612982e291d3132c198867891cb039c09448e185fe129c04a812904ca075246ec5bf09e1236612981d8919718d42784895810a0f02415c571105521f60ce81cc90d70c1404a81d690c716f40e648518b4a027a425c02d195d210e07b84b90259210617f80e7012a04a241ec4951ae920ee0ea81d9033208e2415c08503691c3e38786d8902f0bfc11681510332074a2dac5b50b7213c2409c31919fd0e6e1c6839a8fbb0eac03447ad8712303a378c2f10de10e5e28d83968ed3007c641476385e21ad2091c2f502451c860288ca28dff0e2464945e9803e17a214ac43105290a7e021829e8df30bf46b546c9895235621bac05906e91ad62498d3e881f124c2078d3e8d63130c195867485cf0b9c10f83368a03124c28046af88de04a2356c5bb013d1aae49b893509091096212812c818f04bc54f80c68d2f088c3a74071840208140388d488247125409145ef87620e922f0c597186916c626681448a03020c09144d9865e16ec33943a5897a) (ReplayFast.packedGroup 6 0x2cb401b83790aaa00e449b81c5059a2a7c2518c8d00360b54237847d19de105c13384d701f70d140a34039890211bc01c8d390bda0f4201cc2df059a163c2f981d6806f00e4646801b06f20b3416d8cb5120e291c69c86c1183e10ac1c184a310f600dc204840b195209ba01cc01b191a03ec1bc8c1f007213ec47f838109ae240a27dc385071a135c52140fb910a23fc1be88fa8073006c6468379059a0b6c07d88ff07020df4481803911f503ee00d8379059a0b6c1c58385071a28b452180399a721b042158037094610242058147068609ba01bc0fd1a71006e1bc801b168e00e200dc037039203ec51a85150d822b6c4ef85ad029a299400d84fb0c5629aa2d6c1c90a2a2b6c31789de803703ec0e48037146a145456d89df06f210ac60f86c1003618ac2d68a6a8c57099c2a145ad88fa181c66182650a8705ec50e401b81f6072401b8a350a2a0de4660853714d2006c532855908ee11bc32b848105c2303c536842b07ee1464360824b081229ac2fb860f0d1e1d4a07dc03706f2150c2a2819302fe03ec5ff89d281f70d9432b848105c211dc23780351a7214543608cc1183e10ac0d28adb181e092c29b83bb07ee341c4e789eb13ce1a4c2bb89e90e9217dc07d45219472166c4f940398392241c2a1803711f6145456d88ef198214dc487847708de195c24082e1181e245c28c8379006a0724483801b0072242c37285590e4617dc489869302fa23da01cccc10a6e243c60f83bb1a72069428a81c9120e0b7c166801b160e075c4858d050aed00de32b82df09021954170847705aa11bc32982db007213e41c5852115b6303c27885190a6e1b4401b805700a601341b688e70542082446f88ef122e243c13d81e510b621740af85ad0c563312368c0390716148456d8379070e2d1c47786550cae13c429b890f08ee11bc24082e1181e245c481851909f210bc1b888e7083209ec368817d11ee347448985f70c621d7439a85590b36242a368c8ef02f223ca290c039070e0e2c1bc84e38a26143c27284f918f6346c01b805700b2013447388ef1206242c48988df0a421dac487855903ca138c216891689c717dc13d84e30a531b440af4039839200e44838379168d072628489a680730e241bc8a551a9234742168a6b14da13fc2fb842f134a00e46a9871b13be09ec294876b14d2355c0298371039218be0bb8a008393106468e8a6b09fe07242fb85f114ca19b42ac862e8ed7195c32985370ed635662f585c09aaf257c4ef82df05aa194c534820903ca057c42e86cd0b5a1cd26a9c42d05aa0b6c5ff82a09a930de421781a9943a0b5416d81a91a8305ec4ef41a98e3606a41ba4adb8cae195456d4d3f8ad21cd25b4c42b08162da269bc6550ca614f43204d338062333a216c6550ca610b2694c37d0bd110b629d842d0c81348627c838b193903f601a82df059a03f268ec6550ca2099c311476b8cae0b7c16a86530a6e2bbc0ff85ca81fb03f43b581d684ef0d1413b49a78cae19544d3459b8be2166a00bc01709ea365a685c3bd0699341e4e989d70036278a2cdc6570ca2166a682c6570ca217342e7890b0b37071c2cd4885870a0e2c516487b94aa0e14481427784ee1944329887b110619fc4424cff922e29441bf8a4099e323bc4eb837f13a533be677890314860dfc5184cef99de23ec1c18a2c99df0dec1c488fe88b30fdc22c4cd7942a01144e74cc18cae195428a84f0996f147c29089d6996b291c51a837f120d32be27c84f7147d328e21583dd06c52a160bc8a848097012c68346bb8d762702650c5111759326620e85270c61096612c8bbc992f09942d144ad815212b24a4c6531291325619286749927006427e834e92a300b40e2815709ca2542306c2670c1910e621c8d429907071469c4c71883e114262bc1c5126d1d2e2958c568ba70ef400e874b0ba52f7e23d846d08212f3624f841088a70fec2294bad892e11545e648d985fe0b5c46c4ba385fa25b25cfc32f0ce52dee298836e839b16040e64b6b815235124e1c2311385218e0d08862956f0b7400a85670596075a207c2f1081d2ab65568ab696d310241374097801a001c04b4adb8a7e13c2569cacd15a62b6c5704669860619a204dc0110016026a5b2c4a90cd126ce0bf89ca923b26cc48e49bf84da31c2472c30111c91d3e246874e936726cc0c68191143926564df8994959b2b345d1837f17592b6e1be8ada959b0e141c58b9e957b141c1b04abb860635f43344ab796a22d9c0b88ac8937f26fc55d8179031e2ada55dc9bf157a05d45664aad96ca2aec0b68aac96cb060c0bb8b489037122c24684891035248e17f892296af0bfc6a0435b8a1a0d6a5a5c32b0c6a2f7a5a3c04d1a0d04b635e812c9557009c66e48f584be23d20c4c653047e342a06ac13101a905be0b78b47155605cc0c58188968f05bc0c9817d03112aae555817f168d05be5a58b5702de061c0c44b5796d605c45664b4b96ae2d2c0bd8aae95872b0c5b2817303162aea5b2caad02fe2d22561cb5b15c205c45b84ab58ff6112c3fa49958eda2d945b4819315691db63b68acb02fa2b0a3b6c17f02f62dea015c5090a0a319c0ea81d300562652027c04f00a21db2509c7fb089a1f824a7ca13129d245600689149347021c2b789a30ec51ad6043856f0d6932063648d5716bd31f62388b450029)) (q (ReplayFast.packedGroup 6 0x5fc2cd85eb0292273c5108a25077a0afc49681dd12a1150e2e68527006e006c0be8193031e151c39e87010e9a0a7c2a1891d11ce10242f5890f07a60afc60c88de84ef13e42e68527003615b40be81930a8e1cf4380829f0a8624742f582768adb13e42e68527003619b42a38a250e7a17ac380891d053e0a644cd45438532150a2a7c037146a28c4508819302fa23ec03489d28a8701a44c9433f93a605f45084261804e28c427c8527003611bc23e8c310822297c2a3873f0e7a2fac3808d29053e25f466789a081f703ec01b833f146a2954534826114ca153c500852113be15b41d489070b32196c5358d1d0a851666328880a8adb299400d86510ca616642b688ad0d02135c452456d8036120423786530cf615b42b5884d112607141e845998036194432988ab115219f426b88a28a9f00dc51a826114ca195c329854f14ee277a2a7c0370bba006c328817702ea241c50e83a91a3a22a432d8a6a84c3006c32b8651005e143c2cd8599127628041dd801d04c20d342a789df017607f44af4261803613fc5358d1d143a09844d282991239153e2cd8a0100361bdc380829f02ee269414c8906867f03ec293801b0cae194419f8a5d147a13e42a78a71005e143c2cd85991282281c1dd801d0bbe2f841a6454f89f2149c00d85db0a8e1cfc39e8beb0e020a7c4d68299121e006400b8191069a250450383bb038a0fa411d813d0139148632b865303e6271a19fc5270036195c32980b50d5217040ee8539067e1cf429089d309f2151c2ed85df13c6166c4e545218a4e006c16f82d502f20d2c2a385db02fe102422f89fd03fe0ea4555445f8b361f0c52c44099216166c479434b89f213d4290433f806e006c380829f067e13e427a8caf1462274c4ce8a391a3a05e414c859b0ed90cfe00d8701053e171c293833f008a05e40be817f02be1d2c316834b004e1f0c66f89a08697120423786510ca623ec47988f70b36212c68e890b07a2236c53183bd116d0cfe00d89db13a6264c14c88ef0322272c2cd884b13c6249c2ed8be1002d0a6601383a9189503ee07d85d505310cd6018833e8533194c3368808831b28840c9890a80d3009c1d4806881f700dc52a801b0ca619b40c68a6b01f62994017859b127628042ec88ab075202fc48340fb8cda174407d418d8cda194c68e818d0b3629942e88808831b287416682d50ca628041a285d9066a222a07dc6510ca6196c46a403982fe27a201bc0fb074e00dc284801b081200e41378299069628c452f845f12fa14940c68a1888bf17a437b8701053e153a1a5c0fb074e102401c80370a1209bc14c801b083a311c381870517d6302c0c6834b0dfe32ec508852512f10d2e01b803901f60e9c31484090a1209bc14c818d188e1c0c5f5801b147e289c1a5852507fa262a1a5c01919260d2c39183bb08bd0a6623e846f082211dc1b28629087a27cc4fe82991411153e4d08177031a276c6488a188073142420486570caa00e42848037141a13ec299817713d5102607d83a7006e1424237847d0b3617cc626854f0a5e1aac13784110e461b442048a41150629841fd88be881311dc1b2847d0a5e10f439a840914bd1cd620e88c68e4711f4237841108ee0d9421e8a751472296414c80f88da303ec1d38509006e166c2f98c4d0a9e14bc2e886aa84df19543288cab04dd1aae00d8a3d14ba29c4540801909fa311c3818beb088a1da453e8cab131118ae1de86aa8817290407c83bd128d03ee01b840b0c5617cc07d83e68c5715542f6805d0b5a14cc297862b140a210450684091a3a2822315c52f0a6605dc0c689e313d6273c2048d1d13d116b628484fb8cae1954278440b8a12154401b86570caa34c450381770816279a0fac5ab0b5e22aa01bccd5006e17b42cd86570ca607d41d389630a12243c2a7890306ca11dc329847d0a5e245c21e814283eb23cc284801b05be0b5432886530aa230a448788ef0402078443488650cf6219a01bccd5121614241b2847708de11f447d803703ea244c2aa854f074e14bc2088903087a245c14cc3fb0503107445c42778cda243a0fac5090caa194465581f504df2764310403791f613f4284801b0cae19542f985e711e6243c2e988db153e00dc48b80398a5e13c201bc8fb08de1944329847d0cda00dc2928267082e238c4898a630802231201bc8f3059a0b5432988f7068a0cd4447401b859a0b5416d83790036323401b85090072307c6778cf919fe1544140853319e209bc487845f1216102448981f51a3a17cc14c827711ed117e32b86510bda1662204c66d08bd09be64683790072307c2048037003614242a88cf919fe195c328837f147a19b41378a3f0b5a166427d45ad8bda13ee22f8a3884df32341bc8039183e102401b801b19de07d468e85f304dd117e32886530cb6235a140c379050200da204c0370a12195c32a8409081714cc2784409991a0de401c8c1f003600dc67788ff19e224640bb89f684df0dfc4f9818d142103ee240846f0b36315c1e84039991a006c1bc8039085633bc26b845e8073323400d803919de09bc01b8031151e0b6c2928cab129614240ab82cd09ae03ec0e289f9028d03ee646801b007233bc26b826f006e00c454782db0a4a32ac4a58481059a0b5423783d1017a03ea01cc03706f20f3401c855484df00dc1bc85550072) (q (ReplayFast.packedGroup 6 0x9dc14a8d3713361064021836884ef147c1b2801b05aa194c16d8cd7139e0da40bf841911ee09863228299052d09360c9817d049a1f0c477424d8a26195c32a8069122e07d629e84f0808b289c0c9817d122601a44f4404181f600dc13b8d1d008229ac541827913d205fc3e18912808309dc07d8041006e29b428f8a411a3a11bc328865308fa135c022898d082e10043fc87f70cfa1fca022c7c3122e3474657801b066a09940a9850f034a03e42ed80f91482196c2a3873f0e8a2fac26d8c9d1a02102a020c2771a3a00dc00d81f5049a01140208980808b28d413c89df008a14ac237865308fa035c20085e9082e1bdc2e3870105121d2c29a841914d21914139815f0b5e230a126c2790b9a347400d851f195e09344e9804104c225ba13cc6550ca614f41458642849b173468e8caf0a3e006c020817f049a09e45f08d2884f31f0c47d424d8f86238a0fac2771a3a00dc00d86570caa11bc329847d0082105c13c851f049a19043218419086209cc145829f008a07d43a585c30e120774294429f93a625bc4c985e90086322a126c01b006e09dc020846f08fa347420b82790a7a14d414f89d312de279c200824c853f14d413b8d1d003600dc020846f08fa105c13c8caf0a3e194c0fa82730c8a10643a587070e860a7a0facd1d03ea32bc28f801b0b8e1cf414fc54702f2176c2ea8a710b36281a0fac04504ee3474657851f0036057c0bf8179053e151c39f8beb03ea229c2f483a911f507d632988e313120ea40fa429f8b56243c50385db08bd09e63298a35130217a420086f70b8e1c0414485190a7a14d44ef8a69008a1d2c20c82790c890a2632a86530c82190c20c828b0e96277a020c03700361954329833504ca054c27984e50a1e0ad4320828d051610643e18041146a241c53289df00321d2c0bb870314022fac0e2834d077a24ea020c51f0ca61954320841906ca01041b487070e86151c533817f0bb6278a13bc0fb006e0d9400d865508ee11bc329847d14aa28c4530851f1a3a104452f8277051225f419a84e50c82318c321428986ca195423e865308ee1d844ed80450bd2100437b85c70e021d2c20c8bf70c8a297413cc27302be16bc2d588c084ef347452f8a3114aa006c13b8279051225f4481826502a605fc0c889db13fa08b466942899462006c237847d004e30c42088a5f04f225f465c8265183909e62e684f904c109de2e68a3114aa13e400d846f08fa0ebc618841114be018c4be826197c217a2031c02704ca018c07840fb806e0d9407d85cd04ee09e41448a5504c20eba144c27904ee03ec2e68527006e006c68e83a9057e0a24483891309f2151c39f873d17d61c04694829f11c6239c19a8d3307ee150a144c0fb04ee09e415f8527006e006c144833504ca13cc28784590c561cfc39e8beb0e02327414f83f71a6603bc4d48017024a248222cc3350a1e13cc13280190036299422c89a5053e1c0c5f58c9d069a0fdc1de80ef024a24ea22cc33509ca09940a98c2713be0ae4118862e851303ec13b8279057e34741f18527006e006c237847d082e0a2453589810bd21bdc380892b0832116a144cd1d0a4e006c27c862b0e7e1cf45f58701053e006c0bf81910a9e17a44d789e91412309c14480550a72166c272816514fa116453a454f832205fc4b4896f12e6309c14480550a72166c27281651312261422cc84b03e20f4c00b891a857f0ea468e85cd0a4e00dc00d8a3511f632bc2a3873d0e021d3414f899d02fe06444e989f3184e0a2402a85390b36059451e8a3903ba19b415f429b832227ca13cc27701f617342938037003611bc23e82791a3a0a6c51a8a3f195e151c2fb873f0e7a1d54380829f133a0a6447d892b0ada0fdc20b860b066a143c32d8a38853734742e68527006e006c14d829908b213e42a783f71a661764489862b0e7a1c042cc462b8b9a17ce00d85468b33149c2cc45d987ee13e42e685270802151c39e870111c61666495856d88322d0a2a7c459006e173414d82991a3a149c00d846f08fa150c19a84170fb5150e00d84e50a1e309c1a480398072244a1a4c4f90bee151c39f8beb0eaa34841a4860b1a7e242a22cc0370b9a0a6c14c8d1d003611bc23e8a6b120e13fc2fb84590dfa1d5c2a187db082e0cd42878a650cb6182a2a1c3f7080234cc4c0445989fe006c2f48c9d13020fdc699429b8c520d9400d84770ca2194c23e84470536269421184d7113e228433e889c853711dc00d862908fa0d94223852709f2151c39f873d17d61c0414f829b09ae1164690429b80d6239a13cc0fb0b9a149c01b801b14aa28c427c827913420a7c38387430a8d09e651880fb0b9a00dc52a827704c2240c00c84f90036064413c89fd069a166c2f58beb14b2297439f839684f3120423b846f08fa05fc0c889db13fa309c2cd84e514b2212c315427781f61734293803706ca006c2a7827714aa286427c817d0a8e276c39e8701053e268413c81930096240a13ccbc1075d09de07d8277006e05d42f5827914d105d650e8a01123a05d403489de84f300dc50e866d04f20a64483891d02f6150c4ef4279943a18a41b2847705aa194c16d847d134a111c14d842304f221fa2a1c03707a625944af42778a9e03ec2e68527006e006c27c82770a86151c39f873d17d61c043a6829f13360a6447b891d0032) (ReplayFast.packedGroup 6 0x11f429f871b00b23324145837306ee0e5422040bf805e146c00f85cf09ea159c00d85d3017e064446d860d12262f8428d801b0bd2238c19a81a707f60d2448b8179199623ba0d3c903072a138a05fc20b00c7150448e4039802e28b400d846f08fa30c452785e912f6018c3e18410805f005c00f801b09ea28b42e9893302f206444eb8d1f11fd007e00b801b007228b4525850f0b3627dc05f8a47034e23fc0138159049600bc52685d7031e28546188265149e007c4bd402f805e24cc05f8a470b3627dc05d895703fa05e44eb41a7817e291c2cd819113ed02fe2cd89f7005e24cc28785ed034e02fc47f41a793ee006c16f82d5004e0eac3ee855113ae293410081e110d900e60e4803914ca143c2cd8adb1402277c0bb80fb8082241a01cc6570caa194c07d853709e2170428785eb007205d65ff876a81f703ec2cd8a3914e2146c2cd80411216006400d86570caa0b3416d818d02fe278c39d853f0e36309c5fd8273137a0a2c4d48a7501f205d41ca8a590842345a0bac53f184e11dc23e83751a4e110207dc0fb15b6143c5ff8039873200e207dc043139605fc0208408808705e40c888ef00830e645a340378ad21a3a00fc4f90bd2069c5f584df1a21007600e8d0a802f007c224803706ca01041d78017146a241c0218cab13b21eb44c04043806e005c51a8041120e007c2248365075e006c237865108fa104453583fb0dfe226437b86fd0e02302c6238c7114da26945fe89df02ee28042cd865b14c9005e28f8041003e006c00b88fb02fe06444e989f304de166c51e8a39072e1cf43808c47199a29045fe899c802f010c28f8037003e11241b28041075e195432880fb002e144c655826713b2189a00bc037003e01042248365075e147c02180fb09f2006c32a846f08fa104400b85670a1e166c19a81751226102447181790bd223bc5f581ad0e7e338c48741758ca2194c0c88a0907f60e6c44c867b1135005e00f844908fa11bc208803700820d941d7801b002e05d44898191141105d60ba8039921606445024017803e112423e846f0822147c01b836500820ebc00d8653002e29d448583fb02fe0e6c44d89e304de169c5384017803e112423e846f082200dc0208365075e005c01c801b02eb19441fd865b1131005e00f844908fa11bc208803706ca0ebc00d865104de005c48983fb14c6226200bc01b02ea29f41cb873f17d6005c1e989450e42259a0bac51f0bb60e6a07dc91d11ee166c0bf818d139e03ec513839b0b9a173c2908a2481f7112400d848108de144c655884b13b225dc1e880fb1259010e01b801f08920d9402083af0036120423782a30326063c48e88fb0812166c02185131956212c4ec88e307a2236c07dc3fd077a2242021c8fb08920d941d7846f08fa104448983fb112d010600f8449049a0102000c41d00021a52020c01f089200dc237847d0822010451a8a6b00862f044d2404387f611241b2847708fa03d420f843f0fe1010600f844908fa11bc20880270036147c6578041147e010c6668cdf135d010e00d87030e0e2fac3a187691316018c513817d031e27a4504859b197e29d41cb8a7c808332bc28f801f089211f4237841106ca006c23b876f0086010407a841f199a10fc382870718161d0c2a380fb02ea177c328865313e60fec45e844f117505d600d8caf0a3e007c66687070e86151c3828c0b083e112423e846f0822166c03185db1472343c4c240fb803e006c28f8ccd0e0e1d0c23e836508ee112407a843f0caa0b5432982db052e192c29a80fb02fa05e451289ef072e166c51040fb93a60fec5ed404180861dbc00f8caf089211f42378411004e010466f899302fa266a020c51f004e007c00d86570ca603ec5e0899302f2010403189690dea2fac39f8547072e17345ee89ac81f7337c4ce40438ede007c224847d08de104402180fb07f60ffc4ce89791a660cfa07dc76f008611dc1b2801f089211f421e846f0822009c1408cdf1361010e23b8365003e112423e843d0a3e11bc208801b083e3334382873700860fec45c40439482274c2fb827b193101064cb859b1351007e07d80410086007c50c8a61032605f40c7890313b627f429e8cbf03b629741e9895a803f05d41d4801f008613dc28f8041006e006c328891d0b36063432d85db0a8e234439f83df17d622d40fa88f711f605f447783bb077a236c0e2872114e6237c5e283d3121d07d600f804309ee010400d819302fe28444e78019002e0d3449683bb038a1c845398953178a0f4c512417589ae006c328865300d31f943f1867d0fbd010e07d803714da295451a801f0082195416a865305b607d4272850f0c82190c53284190862269414b804300d2241a021c175008629a4137c5eb0a41010e00c804309fe006c32885230ab20da4381870717d60d3c3928609101507d607d803714da010452a86570caa07d450e89df02f61f0c4834261920e011629e8d40803f010407d80370036195416a86510ca60b6c0228a3514aa28745358a6d0a2632ac4c08621003e0fdc1378a6509fa0d3c37b870104ee277c0bd874b120e106413042778a26195432b81f484df166c0ba40458082011427c834b031e2842022c04514be0936289826e808b01040228cab0a26147c02080fb00361954328824d145228444bb801f0c420fdc1a786f70e02))))) (q (q (q (ReplayFast.packedGroup 6 0x3dc21241fd8e1636020fac3331a55078634d872d09a1076e0538d4a83931af4268403d855a00f20d4ccf307662daa063c319018d069e2c58b5e831f0c1c2c68662831b048438c8402830b02a44a14175894205362c68d6682930c240944143855a345207ec23f055a0c7c14b40fb9a961d1c35940bf84562f9a034c18502da2dc2033c4c1087d018e1908c50808b2b341c1838d07122e82021c4c7090901061bd838115a900f617b89dc80730e1c56e403789aa1212017c22d1771009e0528824803f0a14670401d89ca13ac2ce401b8bce313200bc49b1645000600b802700360e3c000401b808600bc2a080170d820074133814d12390006021802f0072007c00b86c1003a099c6558cc11a72069428a801b0cae0b7c32a82cd00020d8c1dd83cd03ae06340c9817d09ea23bc629890f1a0a0e5c3a085768003092c1fb819302fa238c47f88ef000214f448b402f802e00f401c80170d8200741338cc10a2a00bc02081c915b600da020c8ff0082291a017c0170d8200741338cab0caa0b3432882db129e00e400f80170d8200746558cc10496006c1fb8027073e26044838001005d00e600f80170d8200741338cc10036010c47b8039143a07242978533073e01045148cd708560fdc34a4043802e00f61d0806a8073005c360801d04ce145447b803d142a2b6c01c403d803a005c360826711ee007c28a801b0cae195401e80431452311c34a870707ee1d0c1b1817f0796273c0c68c53072e2892021c01d002e1b041338043198100be0228a6c803f005c00f801b00c600bc1ee83cb07c229642aa8a550bb6229a031c01700c6006c033802f803a007c00b86c104ce28640178c1e80cf1944329835100d1018e00f80170d8200741338a19085600be1d0839f1206064c52a401d802e34e400f801d0a2a0cd4237847d082a328c1b1893f079a0f2c16f82cd1836075a00ec01f002e330428a801d08560e841cf838f005e28744838d41148e295432b865508ee194c23e8c530a7a29a421e814314d900be00b8d39003a0d8c1e682df059a0f2c0eb842b07be0e3c1d0801f1982145432b865508ee11f401788f7120623fc0be88ef18a614f4487843d122e341439a402f802e330400f801d08560e3c1b183cb07be064c23b847d143228545108043145210f420e85db118d007600f801719821b04125801b07ee009c1d0839f071e00bc47b8a1d1432289c50a84f7007a007451480438a7a00e60bf89ce805f005c013839f07423304017853d0072064c0be88ee8073005c1308cc0806f3504483402f802e009c1c7839f0742007c01b802f123900de23b847d087a29545238a6d083a1fea017c20b002e009c1a8838f07420fdc0c98477003e11f421e801719821464360824b0ca210244898917120623fc27a85f7083a183c45888c9006e1d4a013c01b0fc1007e00b86c1059a0b6c00f839d16d1007e00b8d3901fa005c36082e105aa34e43578ca8803b17dc6478c5d0c1d005e00b801d003e009c07d8a46804f14240e488ff075615440138a4c803f007400f80170036195c32a802f145a291c27e85090072149468e897b149e17a437b84f10a3214b42978a4d14a215642fb868e8073005c50a80390b59010650a80398a6605ec4eb402f803a072451a802f143a05ec4ef853f0072072456d851314d6016429f801b0dfe0fec37e8c0b0d9e1142017c01f039200740178a690ab228d427e8d1d14d6010452a86ff07f61bec37e86e50eae174432d85730aea13741de81a50496168c49d40418392006c1ca842d085e29b44d28d530e36277c13d87be807329541ca8c11035100be00e81c9146a006400f84fd0036195c32a86530a6e012c27881750b82280428983950b9a29ac52a865b088a0eb437d84e104361b942ba401d802e00740178a2d147a0104025829b11f500be00e802f003e176c2a080170072010c5268a15031e05f403140438082243c025891c807300e4020890f009623cc0ed80428073007c27a8017003623fc01c8beb0e7e151c28e8cb70dd62942017c01d002e00bc526819102fe018e4fb826f13ad00be00e801f003600bc68e806314fa176c27a806702fe279a033c71b04e60a2c540851d0bee151c1cd873d14ba1d6c1ca863108320dd2031c04b03b606444d9402f803a00bc02581931449012e32b86530a6e3562017c05d00c500762a0802f0096078448e801f005e02fc0f085cf0a36012c0d381f517d6064c00f84f500360b3416d8a11003200740a48067125907d628d85cf09ea006c68841a7803e13d400d8d1111f6007c27a856700362fac3aa801d11b6071442585a30a26069c125891307f6298c26e41e1817e012c28d801f0b9e13d400d81e10e7e2fac0fa8d1d03b6093447d8913003a17a446d81fd11c5093668e8beb003e13d400d817f13a627a400e85e9124e25bc0fec1c5192d07d647981db1365078600f84f50be502fe025851b003e173c27a8017003628b44fb88ff017e2f8400d801d1266071430685a3149e09942f4897a817f064c50a40678776071404e8a1b0b45012e00f84f5002e006c0208a2d13ee009c1d48a43072e1cfc5f58755003a1bd4499897b038a32ac2d18a4f04960fec67d4027804e169400d82df08ee0b540258cdd00ce275c4ab82090092079409a80a5104500be0178041017e064447d41db88ee) (ReplayFast.packedGroup 6 0x5442a583548c3f187c339443d87de10f402b8c848dd7099c41d46e5894a2aea1eac4b107660f52370c8dd039915762ae8c328da318f414e465f860e11ac1f986650cbe2fb2367c02d18c101f603e808d002510be3298199085d1af631986530d7a09244ae83968d7b139427484e70492312228dc5831a5a146a35dc06d180115b62b687c48d6f041c08080128d6b0924276816a8d5f0c1408b82e312ba06642e546ab847e0a8234ac5950b0a13c203ec07d00251a3e06e80b28ce70d5c5e6407d98b201f2338cbff15de155a337c01107ea34f2336c00901e20522227c0dd089d197e2c986248c97066411681d08c9315fc1324643906e19f441a4461966a1184062401f803e17c42da82008c63232c26c462f801e001c078462b872a028c4ff425d92220522023c3d3008e0a6a0dec4a9022e0bf43288d670d92142c2c181bd0cbe0a4c12e86248c4f02044c34027814a12f401385a71805072e0e5814881a303440ff462189620ecc2cd461d8106183e5f282e88c1b16941e9460b8b26160c278460989620bd442880fa88c7029423145fb8132316a231c69708c60fea2fbc0a5040907a635086a303d21a9c15d85008be701ac0b745f18caa308212cc32f0ca6066449f8095060a045c12c81d909d224c4018815884b3045c1828095127e0b8c12c81d888fb12441e086bb0e21111604180c4873b159c1e042f3814a03ea120c23113b9038e108819705e500be19681190b1e0bfc0cc822d102e00bc4988273012616d4071839c840b2ae441240c58146031435086a3178e1c2c38b8c3c81bb08b422240d5845a0664182832d0232205c498899f0b6a08141ce80dd01c6090423e80d48bd702544c7434992620d222f4c5f116bd1766254814c835312f42d581a8821f0ecc67980a90b5e3512068c0d100aa043a2ebc199065e16ec11684d90aae06ac300853d0afe147222bc39708ad158626383ef094219443308bed0c320b14165846d0ac230022e9c4a1187619821f8c4a10cca198416385910b02232c1e983f111b9173e1f982428abb15745f642c98b660b222e6c4c91b0a04d22e4c39708da0da419785370b89171e5af86c90afa30ec2e1c5b70779115e26383ef0662361447481351846111c22b8aee81ff0fd407f80dd19d5116625084588b5b132c22845a38456050a220c4c10881167629d8c7a8b37029c3704599893a045c26086c916be142c2be8397053216dc6bf8d7d0bf60cfc1dc8bf30291162e1978362830f0bdc62a40c9844602042b789a30ec62bdc35c83430d4a2be40c380c88aef029c052882687fb049460a80f0848b1f44122868b0d0a235a122c7d1048a2232034c06907f915d61948c448ae729bc30e893c848b19f4447415583320b1c12281d302aa14721dfc31502ba08540f3412f876604bc35f86c30e161a9434d83bf01860dfc1ea456d8f720a943ea4569814a20ca1adc49b06b62fb433082c5060614443248b6286b70f2c1ad45658b1e02fa2acc1970422283a2a8c211032e225438782f288a30c9417e84a508a11076210841d1671153e0188a8e8a8f0664104454396722cf420e8b3a85270a4c3324533806a1a4a135c8cf0289060e135817703062c2a295cab10a562dd40b88ae48a57062c0b98abe8a530c0c312452785fe0622220c3ef08aa1102291c16719a219c2290c2451ad1147e28a8334871f0e3c63d446789220ecc233407580ea0f1c617451d845a2f6228dc30916c913fe0058007021d13f6099814089f30464399404187060102256c21309590f2617c89c8852b0c7c14a426d892e09b219fc3c9067d09ce166827289ef161443e4399873233a227ac001136913ce00088ea89c700044dc44e1864e31a226fc11712a9137608d8b9289b70cbc524448f85ca17220e0c117038106fe00081be85e70bcc4154481810a35da23bc00111e911be18389d0839b131c61581cd072d11b626383970ce9117e263845985fa0c94228c34f0d31113e1848bd50b2e025449f8cab107511160cc886a886319445f4442f865e0b8a216c211014e1d3a212c4b51025105e177850088170e540518ab8881307642f881d0831b0fb40c644038b4a0612200c6b30ec50526254814887fb2d240bc8b5a87f7029406243f7898635c2164c57d07ee3004234847517da0b242b243f7858a0b445f6846d0ac90f4e4658c24877b18e41b443bb854a1ada0d6c205035a07fa1d6c09911990e860208ad0873b02ac1024099801a001c04c40fb81f614021cdc4b706ce0f6a0e6c1a103990d3e1a7867484ab095415a43978c7218cc2784395896a30f21bbc4c319290da6263867086c7130c24d8675069e30021a8cb6b19e5063624780d903190d3e29a8c3917d90d3602983708697156c29b84f0825b12d409684d08693191c0c48640867f157403a83b882db05b40c188ee85c300044e589b902e223ca136c3ef08aa1042027c327033208fc5e780e3023a2adc1368013009e2aa216fc66f0c810afe01a8d39177234620f1c14b036502de0f180b6853f002c63f429b9696237214cc4c30ce10a5e1958c00852b0ab438f4261864a0982144c3210456155a142c3250ce509ce16f827282870bdc0a142818436052c5794279982e19d213bc4b109a109ce00081d284df0bc435a426580020b7c166822b03a5098617e834480c708ac031424d862e)) (q (ReplayFast.packedGroup 6 0x46011807d004617840ed86e70022179c6b1867c8023076c01180c3002201ac05984cd099204dc17c85c902d21784373858f0bea2bbc6c1853500ea02d40a18c410dfd02d629a82f9173a1a7c0a886330b6613c203ec3df0169004601180110bc20f7c373401183b6008c06181010b1e004426681410b1e09cc17c886b127e17ac16b82d1068a23842928335056a17d42728c410d5d004617c84c906460ca409a8011173a040c03e80931211040626683ea8187076c01185e104621b9a05ac02300d31784373402383b6008c6b18069099a050438280b18bb219f2034c7070d1e076c01182f909920c8c09b83450e0a02c409880b500d2050c6b28cdb12b2318406185ed0672152c2a483a711b210fc1f982731245030e03a81bf0be902d626683e480d30be41918345173a00444ac8c6100d217d45478c6680d316246a7806908120b5c62c8051054102c638281db0646132409a81030652059417c8707173a0d1434780231ac613341f280b10a1e08540538b19162216bc0ae87c8816319440c789c3138a185412b8549124501a631b863f05d1016e05380a5105100ae149860a8047076c01180b312b200ac02d80b505f204dc63080690286178c0eb8c67033a056427285ca80d313340ed82f9004602cc0158959026e318419185c900b602d41a280b1014216945ce869f0bc6075c6338c5904ce014c0c78443103611243f584b103c1016e09b83230992046417c8c410cea18cc31c8711173a15fc2d98c6702a21c3a015c02303b602cc19184c90232256405882f9046202d41038c410cea06742ad895d0d7a04dc63081d904b6198c37340238e0e076c17c802306a614b401581431882172c0ce86f68057008c29683530e0e1a3c2d281db05f2016c01585cb033a074c0eb8a9f00ca076c19184cd01860502032c27305f223f41a2402b85f20c944ee85b308da140c2848505056a2d5c092802a80b71a3c38840238e0e076c17c84cd0046310418f85ef016a0d1402d806b0732178c1d48273053a110c31f82830d5d016e0118c41016a076c26682f90e0e17bc2ec831f068a0f942f1827300ca0404083836b00b614e413f86ae80cb09cc0eb82d70d5e14e42b440238e0e1a3c2d281db0e22019434f806900d60e6409380230bc60ea40ea8bc10885049e0ed8137018717643214069899a01a40a084cd0e0e076c17c806913f20ad434781670646030c0df80748187076c19184c9026a040c00884cd0e0e0be403489f9056a1a3c0b3827311fa31640a7807587761ec2034c06503b61c1c3478711026e1764385406583b61c1c347871102ce169417c84cd0ca6131c19289dd0cea16dc2d9846d056a18cc2bf89c502a223f40ea83e500ea0b5c0cd807f06aa329c1388511086e04dc26f81270852017403484cf0f1e019405280c30d422f1c3a38a171a96216221bc4c7028212ac09a84370085049e09384df086610a41d7471185f202d43298325068a081c15a819d136d1c3e192846c8d3f1a7c29a8c888e171694321c643096a143c3f580a718060e52384c31f0be119f6406867d10151c1e0ed82310e0b13341f44207816a01b4103470397da198c2508d7a8dcf202c34388048093058c02446cf8456066417c86ce8d1f0054084862b8ace2492174c28305d1010e32980428c13122424388ae8a07140c3734521898e2642209c0a70c110a7667a8c8719bd05a639d81691b05019610a862a809b25845e640498c7e0a72014c68f028100961f7802500920192012c029004a104a024c049009a3532083c10702030ca40a08089024a04042904701826a16e461346cf817e1b3c0e9406980d22d445b38173170d0046008800b0162173237fc3e50b1e17d42e584e7033a075c0e9809302b11bde55381d68cab195434a82728cbf08ac0cc82f91aa202fa2f7c3290281172609881408b27046c606440b842a102a2c1c48b09121fb22b4c2cf014e143a2aec4b503920e5228dca85150d143e3da867d0f650eee10a89cc86d3075c28781d0861b17c434a42e992ba13c20edc7d503b6178412241db83b61f520f0c1e11a95076e0ed82e90d0a09140c789c50c2a2034164839709e216dc1b442458d16202a0edc2e90a3613341228c4105d2131c6b887d50d16220c45a887910e20c3415282e5042e0eec19b88350dda027c3a385a50962076a28dc97f1a550eee18882170e050e961d980a907490ba617485e1067f1c1c346868b11a10ba626682e9067e1c1438384a108de051219fc2e907de1a34342868b11a6234432984c70942158423785830b2620cc236839705a60cbc24285770bdd0ba626682e9067e051c38389c50e0a131c08b88cf16be160c37b83970dfe221c384882e867f0ba43828707099a051c32f83071882131c3298117119e12a45af851b090a164c2e4839707720cfc223800d17f204a2174c4cd0d1a1a1434588bf1166234c46883b3090e0ba40a388d1138a234c263870116be15a44198583072e0e92174cc4111020c1c26383b3117e21dc32f855d103a0ba404183bb0d72181c386839d0cc515763298117119e12a43648569106612146bd855d07491c261d983a48e0f2224343888c8e0b223c34088888e07247c1ca470191a2233c46946ff814a029c41046fd898e35c237dc2ff17a11bde26385830b2625241cb8c2a8deb041c080807c86ab) (q (ReplayFast.packedGroup 6 0x27c2109c7eb027a0da204cc019013220141b582190f9a1ea43cb821304de15bc3bb83090442233c1b187890616021413042218f9a1ea41378777032e1f6409c85a90f1108663f5879f06d6088410c87b0844308841b580c9119e1ec40cb8a0b0f1d03d607a86f30dde0e8a1b5c0c90fd6162c18483698f3e09ac3bf856f0d72124c04389ec8133201404c87ea86ab0d340d443538b56169c3da433f95a601141d043358eee1f3c06c87b6835314dc5ff820281330264064c7d50d06203204cc019093611bc183858b004f1ec40d4878e803320043f582e90132167c01380190f3a04f413380c58d721c3444a40198cf604f404e80190f4603243c140198ad604f40fe813b09220ccc19a80190f620cfc062872e867f09bc3c284450f29006609e81fd013a15ac00c4335986e15ac09e81fd013a0ccc00c8af703ee2bc419a80a50e5d0cd62b5847c8033177c58084d707ce0eac57e8379073e2a2457d801908a619743bf421984de1dfa04cc0990fd507a609d878a81332014013867b027a02640edc13b0f1d02662b58491013207a40ed80830f0507a619287b103d21dfa04cc12b013220320edc7b50432031204cc13d079208ac03a819906420be43298c3706ee10bc2de85bf18de18042788369013217ec466402783b6203c40387ed0276009c3c841db900e1fb409e878109260cd43d081db044635d4178821d0d660b0409d8bc7121a1e4219ac7ed027a1e0419283350f6607a419ec13b0f2107a60518219010607a45e4433585f230dc2d283770ca61fb41e4822b033204ec03a8c6f0f220cd43e342e990160ba43ea43358766285c25e80a51a890ba6344880484c3028c230418983121f644048689101d06260c4867b0d061f5a0c4c7d30cfe201a039cb5f0b0e25fc25482c90612045c329832b02420cd4039407796f201dc323412185920484073c4e505d1018e073818900c60982061c635119635fc06142e98b6e0f4a0d1c6db18e502b626680ac80ef027c2d986ad16f20cc408c86530bf218040c782e3034601dc174424185f2090219cc94d025101ce1e985b709ba31dc6bf85f100e619b40d14335859218c42c38bec8647295c5cf40d1866203441d1431584462122174c91507450b7e03685c50a720a5214ec601085d06fe2eb842e81cf08fc07381bf11c90626364861b16be045c17b81890286157c00e85e507a50a3e32985bb13ba2e7c3ac8c6e809f19445e7804f08e215ea144c59301e1053e0b1828880231fac008814f04ff1f543468804829f00440a78029026e1e7c402856f0de21dfa03cc4a1168a1bc2008c0110dfa203403c86850fa901e601480110dfa053c09b827f00f2203432784b3091209ac0fe877f0fea0ecc35986b90d4e044c374870d0e5619dc1fc815484ff1bf433e40798ca2132408c84a100f2359c2be866e829f1e3c00884cd04fe131c197828f137619d40a786e6851f004437e827f901a00a43cf8085043617da135c79f0ec61dfa133c79d0ec61df20a7c5bd0b7e053c0a0426590ae1a14424425b90ae1a0442942438ece28ea00ec4a916be007409042078332192c55b83690002007a008c0110f61040e244848d1031004608180290022131c34c85a50486213c1088197030a081a12ac42d0efd090e081801100521e7c1088425032e131c34c85a5188210b412a8137048620b212ac81504870c54310401180221fbc0088103048610943af842d048700a43d1421d8ec6021c4fa410f90aa1a1c429401180520044081884f021e081e4188137085a2062087c211140501ee0878784802300442ac879e80f30bf432884c9064604641f7873109422fb433284850afa0ee403c807b065217f20fec085010620420f0c4a908bd076e2b5856f0f41072e3da8cf30f2506fe181857283071934233408d8306087203ec07d0119061e18f8186837b135427e41bb8a6a0b7a0cdc33f0ffd05a6147892e82cf00a43fd4165872633b20adc22b143d013e17f804e82ab1234268414f8612317a093c2c9060604846be846b0cc6161c6bf8397048504861818c0482071ec408187d5048a1a3434281210f261a1434688090fde33cc35f86c30d4e1a940a7897f024d053e34281db0f061d8c3d141318d0a2032090c78f098e1fac40282c919e60e9435f86390c660e5c3538d7f0ac22d7c06187f50efe04843dc41038faa040c34588710faa1a2c3428103101e1f54187868b0206027c45a85a509620ecc0ed8855032e083c2cd41038faa040c34287b50faa1a1408187ef0faa1a140818d2b03b62d7c2b387a3024e02140fe86a2824f04043d141258f2a1d8c3ba4107919e051a081c8cf1a55040604282110e39030e181861b0cc502d62ac8796816317a40a340ad84d6051a046c08d10c2088c41c408d84320844423407d8452085c10f883e805b056c018802d029101d600a862b156d01a62f0870480c7178419e8b5f037a072a017c1bb02a2200a014c1db099a0044034806300ea00a42c782650aca0234190822b03320be408c802f015a0b8c0aa8b9c80c7076c00880690dfa018c266807c80c7076c00880690dfa0f24264813700c61b3c2c6867c80c70c843b2870100c501f6058814080eb0f24190822b05f21d940318539184e19544f2819904ea05042708255127d01a60348704805719445af84a90055008e40686811009) (ReplayFast.packedGroup 6 0x11245158a1282bb133422d8ab5042a2e245b38b8b0cb605743e341f983f21c4c13b41f9814e0f620f1c13704aa1e7a0c3c2df0ac6061a036c3310232027c5bc806d0a6a06741a4407b80f6044c09b877e8227078c3ea407b83c6081c33e8731002212c4246802300f616bc05387eb0ff61fd41d984bb01f60fb434d82bc80f710b4008848d022613343f787fd0fb21fe43d183b303f208c413b845b0e5208544fd807a840f10b433e83030bc225b412d41f988961fe20fac35906ae115a0f4c7630f35078e12281f50d0a233c40641db84ee1c4c1cd41cd891a121c3c084a30fed064628d817703222bd20e5c6df1a6a17d20c9c17f161505f61638cfc82f7072c0bd817d03262afa0bdcb7502f62b920e5cb9b159e05fc5b6403380660d7a0dacae3176a05fc5b940eb88e211e41a787588187001c0754077810e0c0c04f80c30b6e01da0d9c269029106be0d483728347068c1f885810b22184c46e83d2835b06845ee41a390c60fc42e986190b7e0f4a097c12f0b02164437083970c2a173a097c4a50cd2218c372861b0b7e0732093c6190ce504962c085911195048e17181f9054104862c886e4820328dc00e40e399620a82016c3090952357401640c5859213646b884691865030e2e18126810f0b240908c750c76030a041c62d0f8901ee25b8d72804f0c0c1b14017802e2004013807b0fd604ec043813d0792040411881990642351c04187710f22124c0d740839a8e0be4118813b07ee0c8409e83c9018a0c743bf80e30106124c6a382f9046204ec1fb8321027a0f24062831d097e029409783e30fc50406118807503320c8417c82070e1217ec0d584e10b721922062c199101e1e0c25e80a505ea03ec4ba85a5062e06ac10387c8810f1fac118813b1a8e04f4043878f063a03143bf80e385ea25d2043c13b01c604045f880870f0d04066a3833c81c708c46a380c501c6040413789c082030bd409589c10d662f1c0e58c37188216943fd84b905e5038e3ba8783186e0ecc25e81a2818b12f43c087b3187a028c35f86c30d4e1b74280841705761eec0a183bf0f8d01ee3f5879f004e200403d81db027a0c743bf82f112e901ee0138801002e01ec09e81fd07ee1e0c17885010d721c34062813d07ee1e0c249839d0df1030603087e280f701ec3cc87ab032e084409e877901821fbc07186bf0359038e17880810d4e1b5441e81b50fda159c37c40c18422065c61b85a5030a07a203dc101027a01ec060813b0f09030603d833301c6030437c85670666065c39782f10431038e39787b105e2065c108821d0ae20cf2060c13b0f0d01ee09584bf00f612fc07181230df2159c06081250d662f1c13540c1863a12fc0fe80c0824712fc095807b063a12fc09180e38f6230f435f86a70daa1d8c0718780824707f432886f90ace030409287750d720bc463e821b0dae08740f18195030e1e92060c1970146084461e86bf0d861b5435286dd03662784060407b80f61e52080c101042e04f4130822103fa0c94133820f024609be3598bc719e609ae50b87a684cf1dcc3ba85510f010406080821684431e8c3da8783101e0bc42b88220842f0ccc09d813d0e5e1e143c3826105e208440cb87910ae20872080c31f027a07f41308101041e048c35c86d7042e1e8c07187b4842f31043fd84b9027a07f409186b3178e085a107c7a1041e1002130c6670df21e8c3da87830ace0bc4110c1970433084410e4217987a1ec2107c80f0f661e8410880a3162904063b987750f06065c61b820d0805009e4008017004e040410787d48427125c20a420f87ee351c0df41018fd61f544008017004e04043d88d47041e1ec440582eb042e0c4440684c3076612f44b58351178e16943768c01066e0cac15487c4841f083c10b861d0efd083e09c878e834716941a841019a8e068a013c801002e009c3f581010f2e086c0808797041e1ddc3b186b90d4a12041f187ca841f04043cb808507ee1f6409c85f70f1103164078783018a1d8a080c10107ee06fe40681a38cfe202a080c79f0936068c189810103fa1dfc135821f0d72103c38681bf0ace2fb418182aa837f124c1e0410182721e3c08081a387ee2032080c085043e17da05ac35506dd009e40080170fd61ec40808027016a1f62013c101004e15440df4027804e088408085591019009e09c810103461e8c0138784834704040cb820f0346283c3c941a3810a083c0cb81a316be159c5a686d3178e0c6c0e541a3941e203a080c7eb0f6204042a8879e8203068c3cb87a9042604043bb4213842202143eb88cf04261e243fd8319014612e459a41a38f62086404f85a50272068c110c1fd0ee6085c30741018ec62f0c08041a3841e0c3c08080a703461a8210cc79f041e0c3c3c78085014629fa109c5c70b3106fe33f87a2835f270404186b90e1a0f042b380bf0d9e0eb204cc2f9037d01960cc832104620be40a6858d031e11c40328610810f2704041821517c9009e18d86c30d3612ea00cc087035e1d8a00bc801003202641098017027a009c3f4877d0f5e199c40484930df2159c09d878d0636020c4c186be835b0c6c0f440278fd6084c00b813b004d005e00b86f90a160bf424d8651064208ac0cc83c900ea10c4149813b027a095c0d685fb187e197a109c2130f3a1fa437c8567010a04f43be82670926)))) (q (q (ReplayFast.packedGroup 6 0x1dc32981a30b02049431283d3048e048c14f8c6b04b901b63c7811f00c600a4036879f095a1ec2036c85310de20740cb842504221b245af88b3030a142c2c0860c80c71b9c014c063015a090412582b5015a00a4031824102ce027c2d28b79026e0a341d180a10efe0bbc24684af01f603dc3f583df0fc1018e01486ad0f6202b40f180298f1e092c056806300da00a45d18d0916be07843fd85670f8a210c3cf87eb0d7e12240428982805300a4068406d80c61334039814080c73424056824b022e0bec03184d90b761bf4117809914f2028c0368751010e18d4145828d0396331c61f8739034213c43fd824b099a1e7c10d814b139a2cc45a785410a96107c22e80aa814729e415187fb0c521e3c13e87c480c702cc05480c1188201b43fd84b10f1e1ec403184a7187a1b0c36e86bf0daa028c18c80ad05f6092c3cf82ed0436052c0cb8207166a031c0f381b10b4a01fc0bf85670d3204a423a815307a22c346978b0e818302a4258878f0f6230f407486be815302b405984cd02ce00a411884af0f1e016c3d88215018e018c2c7893f0bd60f7c58b8cab14261174060865b1635018e03187eb0aba02a440540ad815a035207bc44d03b503ce11685568153045467986c30d8e1a6c05440d385ca296a054c4af0152034a075c419156a1dfc0c687f480331dfc3cf80190f6103a608a87c50f6208f418b880b0f3e19341614019829608340cb801881cf04c43ea40d38306106c1ea40d1864a0bf40a6858d031e11a43818278818b26ec2de846c81572ab45478b8680330bc400c4087845e0a3a015c3050055020e17e8a7880ef0b2c075406d89d6039a031c583002d013e0698076805f0004017401f864e007a023c3fd01dd00ae08b802a807b0b5c603401d803a092c031803d0b4609fc116804f01a900f61258063003a01b42d884cd0642056c0a081c10cfa24d4373401d8496018c00e808309b218a46b8846908e616ec055801100da021c06a878f007a295c49485a101e614bc67c8c17073e0e9c208804701a1021e1258063003a020c6b884d90b760cbc33580ab00da19641818087018a14f43c780e901ee02c409640f788d20c0c332822f14f208041018269033e02bc0de8a730291020e00e80ab002201b412580630cfa04c4398808301ee1f52041c7fb099a116c55a878f0c8a0434041815d0f8903de117814281570074036824b00c6133407b85790cfa0354055804681ef0074036824b00c613342bc867d0f1e1bf426c862901aa00f405580d081ab09143ea403d845e00f2068c7f50ff609343e240ab815605041e788e4815716ec37e81f909b203cc1ef892919f1011e33e86fd156901160b186aa803b1b9c022806d0496018c266801d04fe08fc055401d808a008c0088731156a01b41258063008e00746408322808f040c3c784b509a21ca43958bc70d4e011c42187c481630c4418b87bc81570c84181814104ea0402023c0110fce07a43bd40458dce01b42668145060630d4055806d099a0d0c0a080911ac2092c0318321094a0c0c3328615186a160404e820b00da1e3c0118047008a26ac0b7805d13aa1f12055c4cd00da05040a282f70496018c19083450dce30d436483cf0365027627284e7024101160f984da8083044c0aa403995a60cfc0228041007101b6125806301561ab403687310cf901b6125806301561ab409887d5045e050c036824b00c602ac35680830832191433e8ab5099a116c04e8b8d045e02c204ec24b00c602ac35680d100da106455a80830c8a19f4266845b013a035409b87d5043e099204ec24b00c613340a38065013a086c57f81fd0f310346125806301561ab42bc867c8107020c40640ab815601b420c824b00c609fc17b8023065a046404f8b7903da0342055c0ab026e09fa055cd2b00da10641258063065a046417b80ab0266008c34c8b7903f603462df834881570bdc1258063028601b420c80230ca6132c34c8b79074602ac2df892909fe13e460b815704e2310c39886e681570b5c11f80d080db1fec03680ab00222e8c12580630d5a19f2055c0ab01d300443fd404387de046424f8043076a07d2055c6e700da16b4011406d8496018c26687fb002201b40a3408b87de03a2036c32d01fe0244055808b0b99018e08787b100da0734031878f004619f43988ba308322ad425783950c120722031c4cd0282018c472878f00fe102a031c06308322ad407b80870f1e061c245855c830f1fdc243855c80c713340a086e70e6203dc0c3806281ef1e3c20c8ab5099a116c086820f01ee157424387c080c70ab4031420f816602a458441f9855a08fc5228140830f0c9432982f7094a03ac6b38187024a0a12096c4190f1e202c406830312da021c39886090f8a2ad407b812c821f1fec0fc81cd0f62043c3d8820f00222e8c33e420f8052131c34c85a5063212d461e80a30d861b743cf8207842231ca087c0230022131c2288029063212d40878d63187a028c0cb82110d8907e6036878e839b01b42d8415d81ee2cfa089c7151af101b603687b080f713b453d40778c060922036c7b900f62de408981e30052027c29a82f700da090415686470bfe046409b8cd3182e08c403b85a50996194c0ae807710161dfc20987ea82bb059c25780290b1e057424f84850762081c10781cd03f1083e24581f8840f) (ReplayFast.packedGroup 6 0x35445ec40f381e616d42c4851c8203041c0ad810116f9031619780c482b7041c080811b158d055607f8b8481af035c3fd415380a6302209ec13d0059009e198802682a30fdc016414f833219c40ff414d98f60ef41a64145827200b20a1c65b101501360268804820f041c5c140a18866350a019c29900da1812006c033080e1394050800d06e504ee5998aa302e22cda090ccf71a8619e207ec0fd0242042c0888ae282432b7c07f8bae81fb2b945da810f176103de0638ae315ae044c57240c7818e2e9407f8ba6818f045408d8bb48143139c1ab83b8810b03f421d8294802b005c0938014809b169461b8352802b00b409d8805027a028404280150f42199c026880c810b0694016813b014220143fd84b7010a088c09e8667186e1e043c885a50102118a050c805027a1dfc3c78015092a029434b879e810f02840b682e0810b203409e804d8f1e1dfc3cf80a50446021a00cc13b0059005600b83dd002a00e409f8c3706ee14d43358c9b0031005601c813f186e0ddc29a82f90cd6005c04280190ace1a5400a829c807f06641938bcf051100e600b85e11a75006e115832103320be43b281ab003630fc5ec81d108ee353a00cc017101a03dc026813f05f21ac431d8c410ff6130c14b832b0ca60f8426b807500320f3401f822b0c0a01ac01c403f868a050c637828b00d600fa00cc2f9101a005c00c81d704161e3c3d884b7018d01363588635065617842618653022e24fc182809507c2135c03a852703b2164c311803101e201341e1840681ef04840a2813f002e0254182880d07c203da0a2c80d064a0be40a6834504161e3c0a287c4829b203409084c30686148c035801707c215540a4c0b3028f016c1674121901a005c12c813f09ae08ac0cc82f903a602fc1e48d6f0b7e218c1fb832f079a0ad4035815108da00e2083cac9020e2dfa080c10f02022b1208fc121023e040c0898b82828b01844ea4131837e1f52008c1310021010649f80168023005c0a48011028a051c02083ea82930f840a4414b844a086c3cb4149844e08944444141844e085410d883e81eb169407a413787ba00b2099c4c1000504c6042802c825b135c016407f8a8601fc5ca8423173101fe20f807e8253005c093c3e10059031e03080c6824b0bfc41d4123860e182c41d412197022e140808b86823f2dfc0858b7c82370e243f041198a8a1f8208ac38b0fc1044e1c387e080c301843f0405f80be1f82088c3850fc1043e1c187e082170e043f0410786fe1f82081c37d0fc104061bd87e081ff0e343f0407785a601da013c027005903ee0738668805f070c01740c3801e030a07bc0750d9503d61ed846507ad02e65f685290cc1026604c80f50ba2313c57280b9160103d65738b1f01722c0a04cc0990baa176c59080b9160903ae1128227042a218201cc7e10a9a0dbc01c40e988fe11ec21984350541039e24d802c81c7000460f842b0786000a06bc3670fc1010609b80dd0081035615f81d481a700e43f040d186020ce2060cac108422a6a05bc35f19420d72056c32f1aa902ae46b8c411105018e03180f5091d01061128040815307fc0d68202814713ec49c40a189ea138c0bb84f281370c9c07140838ca2020a04cc5db0baa2bb204bc09715222c4c0b88b0e812f025c54681731515025e0c5819281272d8c0c440838ca6062203fc41d172d01e6162897080eb130c1688199033a1aec5b1407187de0fd4078405185821a7200dc079002a159c16e811b05960c8403f8075156e074c0498d25016e01c4028803f02a2006c041407f823a04640578079022e025c0844079845608bc65e81f1045601e404c8483059611c416c80150ace01fc0038243030234e41e8801680ff1ce403f40998596045c16c89be80f308bc0f8822b00f1021e0408204810b0f7400b4079823a04645e58cbd00f100fe01f8085000e02da042c03f151e020e1c8890511da05e4478407f83022eac06d4079830234d406d4045864e18fc02240118022217a039c19b1ade062200bc011002d01b61978b6280cb0b1466c401f803e0c544444043879a348a020c011108900b60088800805302542278597017d008e26581190ca60fbc0018127076a0edc1cb804311d232cc5ef85371875007e114821f0f39007619786530c7a048c2904019864a00642df814e8033066411582f9017e2adc1864011803a1ee4008802900450046008802901cd004600c804100ca1e7c0208ba30fd60214176806d16be159c364850b00221fec09b824b0032019401684890962133413a82fd045e020c32882b5003e0654140814b043629cc04d8111036e042c2f686d9166227343938c9f16aa1342036c04117461fac244801109620064032877f082e1a9c39584d10f3e01e455a40699586108454c8b3302fe2cba031c2a501a5006601480e70f62010400c81750bb2063c0b3860701d500660318019026e1fac3c784250f3d006603180190fd5018e5d180418cfa00a60148041099a066c08385b1008301a4265813700c616b422c80110efe2ad4258806d0082059c3cd406d895e05543958bb30fe901a6031802900d21e3c036806300e634240f087fb0f8a1e7c11182ed0d92181c11e884314461afc03f86e30292035c153825080e700a4402406d80da3424014806304960c9417e84cd07d21b245af850b1882)) (q (ReplayFast.packedGroup 6 0x27405c823b010900d619380e4803f04a411c80eb005100165ff8c651a86343409687fb007e2b0c0658421022603fc56c4003994a000c00280d519ce001c67b804702ca2ffc00f805901c6036c349851f00cd007e1e6804b0252339c02b816517fe03b40b780a1197a0d0c41d82ff02fa0ac2002c00302ca2ffc002812d1586007c6a18d0d0ff6032c07f80c102e601a4559401f97fe0594076816f079a0f2c1e181290056011c65e80790686025441d82c7071e139416680ad090a0d84074816f055e1bec17f81991076256400c801180b6025a002c3c30006000402c8515006a1b040ab812d09ee13c429d8005008e02b421e8d8a800b00541a6812917fe08e404a832d079a239409f40038796007c0218165068e00145ff899502522f8c0018059006a055c349851f057e04b403280a300ce11cc1a68d0d059e04d407885768007010c5f183c3025205945ff808701da27340ea808d016a080c023800306c230fc00c8010811b05044e6404397fe0594272851518f627340468203025203ac00c805a803f2ffc0b2808701c2139c1ab851501da273429b8129008602842e081d500fe007a070cce7000e003c67b804717fe059404383610026000c5f1810881ab14341a540cd819a0622067c019187d032e561813b08422bac5bb817116c1030e5db8ae902362ea204cc0eb01aa052a042c0110052073c0804039802a00e42c285950e1d01ee0d38130807f2b0c01f80ff027501c65938b2902062c92026ca95152e042c549403f95422a740898aa2804b010409b80c700920134012812700e20fbc01f804700f60ed41db83c5078e0214061836d027a30ec037408f846e01f4014408b803e00a2042c04100920dcc29d808f19ce2efc04c880480f712143288083027a01ec0618372804b01c430b83ef008200fc070861f0116011c09b8127004a15540248bff0026031c242865709f6020c00c8c0f06da02145fc808e818f031c0658a53023628ca065c0ff022a28ba063c9051202044c47c4013876a0edc278836d0025025611d8547047100ee01d8021025a03f2037c017024e0ba202fc01505d100ee0028347004204b407b4021802e00360938554800b00340638bff01f600845ba803b02ee017c295817b171e10ac299851f1906019c5958b0106de34341a68cf71a8614645a08b1d019e03e413d80cb00de0012010c0fb002e0034079802116f6304c0038095157903ee5ff800d018e2e9c5b780fb0a62154a07dc50902e22d62079ca651472141c4d340c7801a2b5c57285070a62031c0ef835e818f141c485802116f6304c0038361012b0f0c056400d818e2b5c485802101e603e421c80a10a76350c0068373000e0252050c02b07860282079c12d15c615040108bff01e6011c071852a81e71fec68684211549031e07980c6801b003434840f381fe150409680f306ea06d2079c0ff025a008402380e303162d72063c541025a031a072c2b90d560ada06ec0e501b903c62e885dd0bb62e42072c0e5021e0552072cac702162b2a06fc651080a198206ecb87159204445c1402980522e045c3811b1595033e5ba8b1d03ca2eea002c0050d9a057a05bc02b023a2f5a026c3ef016d00b6026802c806700cc01640cd97de00b205bcd03005902b6099802c8147084c0164095816e00b203ac075005901b6036802c81270d6c016408f888200b2044cd6f005901fe1bb802c80e309b40164067975a00b202ccca30059015637c802c809f30dc0164047898200b2020c455005900fe24b802c806f130c0164031898a00b2015c499005900a60148b7f022a2b22014c0ff02262b12005c02d05fe03ec6a386ea8013010401680310016002409e83050272045c63682b9005600dc38d856d005100de0168037006200241828199022e0c9c14885930112011c5e280ad060a066401b83270b2600c40448047045a00e2015c02d006e04f401883050012066408b803f064e058c14885930112011c2698bc5045a30ac0158188807f00b401b813d027200c418280090332045c0b584ed177a07ac656808e806f00b409e8139060a045c16d865305aa32b401f403180120c1408b81610082005c06e8095007100a63fd8029012601fa005c041005a0024005800700b20154317807108aa019a005c02d00161304004813d060a04e408b8089006e011c5e2822d03de30ac0168037007e1ad4123816902c61104078803102460622023c3050332041c0728046807f066421882e30002013a01bc1990a7a05ac14880010c96020a005c009027a0c1408b800b001e0fd406780df019a00fc01b404f8c96062201fc02d098214f429f8446806f06640b583270be200fc05180830b1208b41394009802e037401c801700120c1408b8653085e09640278036818b03140c440d382a6121204ac02d00da024e6af842e811f0744018810680531fec086864500fd00260048029002d0026004804080930ebc0694037805a127408b83c5006d0026016811703320c9c18285f1027a04e415c80490012001c047803101e6076400b8595015e082414d8188809300b409e82b9002e0c1406e809500e6041c0fb8049064e024c016809501ba045c0cc8327060a17c409e853503761a54320883b07ba153c36084d700d604840694049805a037424e8117098201c46c386f500921b442e041078332) (q (ReplayFast.packedGroup 5 0x11ba004c047002a0022006c01b0791002e1118626801300240188037002e01ec09f4009806e000a003c001002d0016094805e800703244024001826e04a42aa812900020464402400180c20004001812d000a04a4003804907960f3400580090786241c4828add015a035a005c0490476002a004c04900b220ec17f830701de01840268335100a04640048bf515d10026570804900b22abc12783ff0d1221d2003c12d025200140018001004201241e583cd000e0164006823904760494004400d800604b4000802100920f341e58129000a002a003c003025a00040108049079a0f2c0948005000e002e04c80dc800f08e411d84a30011001609b800d000604b40008049079601541e681370252005400280bf1a72201411380dd068617cc0f9804f1a750016001812d000204dc0948805005a01241e583cd0232011c094804900c2089c573890501ba10340718341046a01d40ec4003826e01aa000c137004200140058001009e2d1c0948805101a04642d3806115cd0006005802117fe00145a38011132a04a406d8001000633dc673800f000e02f401d8055003a201408c80130a26050c0614013817a00ac425801307a100766738007001e33dc0158c79084e01fc35480128023002c1a1800b000a2d1c0108011000e033c5ff8019035e051a008c00b000a2d1c010801117fe0cec00c814f029100460028b470042000c6b0803b025204b401485dd1009002e096800300420014005801117fe2d1c4ca80db003e04a411d81290bc20624062807300660cbc620802f001e339a008cbff168e26541b88d4319ee0dbc096800709ca007c09480bd02b22e7c066400b800a2d1c010800300220dc46a18cf706de04b400384e5003e05640ab8129016a2e7c0e381c500160622008c047000a000415b82b9002210d408280b7027e024435b4011800a0ae412f8253056e2d1c000802100062ffc015812d018e007c0948035064e011400e859d0aea339401e4005825a000c010800517fe00ac03580ed02de00fc0948343010e00a400883210032010c219807f009631ec02980af033e301a025cbff0352080c0ff86a91a25010e5ff83c702a6064405d809680232ffc03580190166004201ecbff0086012c219809b054200f463d404b8372054c0544043808e015c21a80d3035d00fe0018021000a011c5ff802b01da05bc0948083003e010c01f8057086a02dc24283c7056e0ae408280d1027d010e094808317fe00ac29d859d08660ed41e284f10a2e010c143863d05060ae467280a8808704a404182b116a6095c131832f085e3394045403f806a0ac40238c85025200ac03681890bc2) (ReplayFast.packedGroup 4 0x1c20c801500160004002813e800300143bf8003001e2de43ea814b0c52009c00b879f0f72020403187c50c6a0002002c145025a007409e87d504521a0c004878f12d60c4436189990d36001400b4009814a1e3a002c05d000e106409b800500122032005c00708320012003c0130ff6006c00e800700321e3a003c0070f3e089c09e800d103e002c18e83170155003609e80a517a61dfa003c12b000e077405380b3001a005c09b802100d600ec2ed80611521003600f8016800f04ac00384e909da13bc3878011001a21c433d8872803701bc009c0250ff6005c00e812d019204dc0118029004217840a58013013e006c0498233023d00a60118329003a04dc0a280c90efe0084009802716f20e8c04987f5056603bc3dc856d185a03640384023803a005c001878f188202c42f0890d178e1bb43ea879f05ce12b42b6812f0f61002601085e10012024c011804901120d9407a4025803a005c2f0813d003201542b3877f0f3e1e3c11182f10102002c02883fa804704a404740038252000a00fc129007100760948804802304a42e04009801200ac03b801107960f0c06f401180d6007c0118b7b00220072011c12900120124047832f0241007e094855500490076094807d046e040200dcaef0299004e0208022802305442aa400f81ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21299 : (runProg 6 (evenMask 217) (s21299,get4 s21299 0) p21299).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h60 h64 h72 h76 h80 h84 h103 h104 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u17 := (R (R (R (R Z4109 u12 12) u60 60) u76 76) u124 124)
  have u81 := (R (R (R (R Z4110 u12 12) u60 60) u76 76) u124 124)
  have u33 := (R (R (R (R Z4111 u12 12) u60 60) u76 76) u124 124)
  have u97 := (R (R (R (R Z4112 u12 12) u60 60) u76 76) u124 124)
  have u8 := (R (R (R (R (R Z4748 u12 12) u60 60) u72 72) u76 76) u124 124)
  have u39 := (R (R (R (R (R Z5033 u12 12) u60 60) u76 76) u103 103) u124 124)
  have good : Claims4 f s21299 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R (R Z5048 u12 12) u60 60) u76 76) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1196,Z6472,Z1196,Z1196⟩,Z2156,(R u113 Z2934 113)⟩,⟨⟨(R u8 Z261 8),(R (R Z5702 u60 60) u124 124),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1389,Z6696,Z1389,Z1389⟩,(R u109 Z2325 109),(R u64 Z3272 64)⟩,⟨⟨Z554,Z6002,Z554,Z554⟩,⟨(R u93 Z1532 93),Z7022,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2532 49),Z3642⟩,⟨⟨(R u20 Z1000 20),Z6212,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1826,Z7646,Z1826,Z1826⟩,Z2768,(R (R Z4919 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5224,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1216,Z6516,Z1216,Z1216⟩,Z2199,(R Z2993 u124 124)⟩,⟨⟨Z300,Z5778,Z300,Z300⟩,⟨Z1412,Z6772,Z1412,Z1412⟩,(R u109 Z2361 109),Z3392⟩,⟨⟨(R Z694 u16 16),Z6040,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1581 93),Z7163,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2579 49),Z3733⟩,⟨⟨(R u93 Z1083 93),Z6268,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 Z1857 104),Z7735,(R u104 Z1857 104),(R u104 Z1857 104)⟩,Z2785,(R (R Z4964 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5430,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1286 93),Z6564,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2238,(R Z3046 u124 124)⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z5849,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R u29 Z1474 29),Z6816,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u109 Z2409 109),Z3463⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z6088,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u80 Z1646 80),Z7383,(R u80 Z1646 80),(R u80 Z1646 80)⟩,Z2628,Z3795⟩,⟨⟨Z1131,Z6374,Z1131,Z1131⟩,⟨(R Z1948 u40 40),Z7846,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R Z2834 u103 103),(R (R Z4995 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u20 (R u8 Z160 8) 20),Z5538,(R u20 (R u8 Z160 8) 20),(R u20 (R u8 Z160 8) 20)⟩,⟨Z1345,Z6648,Z1345,Z1345⟩,(R u45 Z2297 45),(R Z3205 u128 128)⟩,⟨⟨Z495,Z5962,Z495,Z495⟩,⟨(R u93 Z1498 93),Z6863,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u49 Z2499 49),Z3543⟩,⟨⟨Z979,Z6150,Z979,Z979⟩,⟨(R Z1762 u97 97),Z7555,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u113 Z2719 113),Z3855⟩,⟨⟨Z1155,Z6430,Z1155,Z1155⟩,(R u104 Z2070 104),Z2867,(R (R (R (R Z5018 u12 12) u60 60) u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5053 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1200,Z6484,Z1200,Z1200⟩,Z2176,Z2952⟩,⟨⟨Z281,(R (R Z5747 u60 60) u124 124),Z281,Z281⟩,⟨Z1394,Z6726,Z1394,Z1394⟩,(R u45 Z2331 45),(R u64 Z3279 64)⟩,⟨⟨(R Z559 u76 76),Z6010,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1536 93),Z7061,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2552 113),Z3651⟩,⟨⟨(R u20 Z1004 20),Z6220,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1833,Z7668,Z1833,Z1833⟩,Z2773,(R (R Z4926 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5232 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u8 Z1221 8),Z6528,(R u8 Z1221 8),(R u8 Z1221 8)⟩,Z2218,Z2999⟩,⟨⟨(R u39 Z320 39),Z5784,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u20 Z1418 20),Z6794,(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R u109 Z2365 109),Z3399⟩,⟨⟨Z722,Z6054,Z722,Z722⟩,⟨(R u93 Z1591 93),Z7242,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2590 49),Z3758⟩,⟨⟨Z1108,Z6276,Z1108,Z1108⟩,⟨(R u104 Z1862 104),Z7756,(R u104 Z1862 104),(R u104 Z1862 104)⟩,Z2796,(R (R Z4968 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5461 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1304 u81 81),Z6582,(R Z1304 u81 81),(R Z1304 u81 81)⟩,Z2242,(R Z3050 u124 124)⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R (R Z5860 u60 60) u124 124),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨(R u93 Z1486 93),Z6822,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2421 109),Z3495⟩,⟨⟨Z883,Z6106,Z883,Z883⟩,⟨(R Z1733 u33 33),Z7494,(R Z1733 u33 33),(R Z1733 u33 33)⟩,Z2660,Z3814⟩,⟨⟨Z1135,Z6402,Z1135,Z1135⟩,Z1960,(R Z2838 u103 103),(R (R Z5001 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z5550,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1349,Z6660,Z1349,Z1349⟩,(R u109 Z2313 109),Z3209⟩,⟨⟨Z505,Z5974,Z505,Z505⟩,⟨(R u29 Z1503 29),Z6871,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2508 113),Z3591⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z6172,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R Z1789 u33 33),Z7572,(R Z1789 u33 33),(R Z1789 u33 33)⟩,Z2742,Z3868⟩,⟨⟨Z1172,Z6440,Z1172,Z1172⟩,(R u104 (R (R Z2080 u72 72) u103 103) 104),Z2873,(R (R Z5025 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5099 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u8 Z1204 8),Z6496,(R u8 Z1204 8),(R u8 Z1204 8)⟩,Z2183,(R Z2972 u60 60)⟩,⟨⟨Z291,Z5754,Z291,Z291⟩,⟨Z1401,Z6742,Z1401,Z1401⟩,(R u45 Z2337 45),Z3319⟩,⟨⟨(R Z563 u76 76),Z6018,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1556 29),Z7095,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2556 113),Z3679⟩,⟨⟨(R u20 Z1008 20),Z6242,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1847,Z7674,Z1847,Z1847⟩,Z2777,(R (R Z4935 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5282 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1242,Z6544,Z1242,Z1242⟩,Z2225,(R Z3023 u60 60)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5804 u60 60) u124 124),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R Z1461 u84 84) u124 124),Z6801,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,(R u45 (R u39 Z2384 39) 45),Z3427⟩,⟨⟨(R u80 Z755 80),Z6066,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1595 93),Z7308,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2604 113),Z3763⟩,⟨⟨Z1117,Z6288,Z1117,Z1117⟩,⟨Z1871,Z7782,Z1871,Z1871⟩,Z2809,(R (R (R (R Z4976 u12 12) u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5480,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1330,Z6596,Z1330,Z1330⟩,(R (R Z2266 u12 12) u60 60),(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u65 Z446 65),(R (R Z5869 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1490 93),Z6839,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R Z2457 u16 16) u40 40),Z3506⟩,⟨⟨Z927,Z6126,Z927,Z927⟩,⟨Z1749,Z7505,Z1749,Z1749⟩,(R Z2677 u84 84),Z3830⟩,⟨⟨Z1142,Z6410,Z1142,Z1142⟩,Z1975,(R u64 Z2842 64),(R (R Z5007 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5584 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1358,Z6676,Z1358,Z1358⟩,(R u109 Z2317 109),(R Z3258 u128 128)⟩,⟨⟨(R Z509 u76 76),Z5982,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1508 29),Z6896,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3616⟩,⟨⟨(R u20 Z992 20),Z6186,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R (R Z1813 u97 97) u103 103),Z7612,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,Z2754,(R (R Z4904 u12 12) u76 76)⟩,⟨⟨Z1180,Z6454,Z1180,Z1180⟩,(R u109 Z2115 109),(R u104 Z2882 104),(R (R Z5036 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5162 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u8 Z1211 8),Z6508,(R u8 Z1211 8),(R u8 Z1211 8)⟩,Z2189,Z2989⟩,⟨⟨(R Z295 u72 72),Z5772,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1408,Z6765,Z1408,Z1408⟩,(R u109 Z2357 109),Z3333⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6030,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1567 29),Z7114,(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2575,Z3715⟩,⟨⟨(R u93 Z1070 93),Z6250,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u104 Z1851 104),Z7716,(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z2781,(R (R Z4957 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5420,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1252 u72 72) u84 84),Z6552,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,Z2232,Z3042⟩,⟨⟨(R u8 Z354 8),(R (R Z5840 u60 60) u124 124),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),Z6809,(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,(R u45 Z2395 45),Z3455⟩,⟨⟨(R u80 Z807 80),Z6078,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1637,Z7344,Z1637,Z1637⟩,(R u113 Z2614 113),Z3773⟩,⟨⟨Z1121,Z6356,Z1121,Z1121⟩,⟨(R (R Z1920 u97 97) u103 103),Z7825,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,Z2820,(R (R (R (R Z4988 u12 12) u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5523,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1341,Z6636,Z1341,Z1341⟩,(R Z2290 u76 76),Z3158⟩,⟨⟨Z478,Z5954,Z478,Z478⟩,⟨(R u93 Z1494 93),Z6846,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2490 49),Z3533⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z6142,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1756,Z7526,Z1756,Z1756⟩,(R u49 Z2682 49),Z3848⟩,⟨⟨Z1146,Z6422,Z1146,Z1146⟩,(R (R u39 Z2001 39) u40 40),(R u64 Z2849 64),(R (R Z5011 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5650 u60 60) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1370,Z6684,Z1370,Z1370⟩,(R u109 Z2321 109),Z3263⟩,⟨⟨(R Z533 u12 12),Z5990,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1528 93),Z6987,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2525 49),Z3633⟩,⟨⟨(R u20 Z996 20),Z6196,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1818,Z7625,Z1818,Z1818⟩,Z2758,(R (R Z4912 u12 12) u76 76)⟩,⟨⟨Z1187,Z6466,Z1187,Z1187⟩,Z2138,(R u113 Z2921 113),(R (R Z5041 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5049 u12 12) u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1197,Z6474,Z1197,Z1197⟩,Z2159,(R u113 Z2939 113)⟩,⟨⟨(R u8 Z262 8),(R (R Z5705 u60 60) u124 124),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1390,Z6704,Z1390,Z1390⟩,(R u109 Z2326 109),(R u64 Z3273 64)⟩,⟨⟨Z556,Z6004,Z556,Z556⟩,⟨(R u93 Z1533 93),Z7023,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2549 113),Z3644⟩,⟨⟨(R u20 Z1001 20),Z6214,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1827,Z7653,Z1827,Z1827⟩,Z2769,(R (R Z4920 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5225,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u8 Z1217 8),Z6518,(R u8 Z1217 8),(R u8 Z1217 8)⟩,Z2209,(R Z2994 u124 124)⟩,⟨⟨(R u8 Z308 8),Z5779,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1413,Z6773,Z1413,Z1413⟩,(R u109 Z2362 109),Z3393⟩,⟨⟨(R Z695 u16 16),Z6046,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1582 93),Z7165,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2587 49),Z3738⟩,⟨⟨(R Z1091 u81 81),Z6270,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1858,Z7748,Z1858,Z1858⟩,Z2786,(R (R Z4965 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5436,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1287 93),Z6576,(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2239,(R Z3047 u124 124)⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R (R Z5851 u60 60) u124 124),(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R u29 Z1483 29),Z6818,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u109 Z2411 109),Z3464⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z6090,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u80 Z1649 80),Z7390,(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u20 Z2644 20),Z3799⟩,⟨⟨Z1132,Z6378,Z1132,Z1132⟩,(R u104 Z1951 104),Z2835,(R (R Z4996 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z5545,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1346,Z6654,Z1346,Z1346⟩,(R u45 Z2299 45),(R Z3206 u128 128)⟩,⟨⟨Z502,Z5964,Z502,Z502⟩,⟨(R u93 Z1499 93),Z6864,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3564⟩,⟨⟨Z980,Z6154,Z980,Z980⟩,⟨(R Z1763 u97 97),Z7559,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u113 Z2720 113),Z3856⟩,⟨⟨Z1158,Z6432,Z1158,Z1158⟩,(R u104 Z2073 104),(R u104 Z2869 104),(R (R Z5019 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z5054 u12 12) u60 60) u76 76) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1201,Z6486,Z1201,Z1201⟩,Z2177,(R Z2967 u60 60)⟩,⟨⟨Z282,Z5749,Z282,Z282⟩,⟨Z1395,Z6734,Z1395,Z1395⟩,(R u45 Z2332 45),(R u64 Z3280 64)⟩,⟨⟨(R Z560 u76 76),Z6012,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1553,Z7082,Z1553,Z1553⟩,(R u113 Z2553 113),Z3672⟩,⟨⟨(R u20 Z1005 20),Z6224,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1834,Z7670,Z1834,Z1834⟩,Z2774,(R (R Z4928 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5252,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1229,Z6534,Z1229,Z1229⟩,Z2220,Z3011⟩,⟨⟨Z340,Z5785,Z340,Z340⟩,⟨(R u20 Z1424 20),Z6795,(R u20 Z1424 20),(R u20 Z1424 20)⟩,Z2381,Z3413⟩,⟨⟨Z724,Z6058,Z724,Z724⟩,⟨(R u93 Z1592 93),Z7278,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 Z2591 49),Z3759⟩,⟨⟨Z1111,Z6278,Z1111,Z1111⟩,⟨(R u104 Z1863 104),Z7761,(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R u39 Z2797 39),(R (R Z4970 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5466,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1307,Z6584,Z1307,Z1307⟩,Z2243,Z3051⟩,⟨⟨(R u1 Z408 1),(R (R Z5861 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1487 93),Z6823,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u109 Z2424 109),Z3498⟩,⟨⟨(R u20 Z894 20),Z6114,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1734 u33 33),Z7495,(R Z1734 u33 33),(R Z1734 u33 33)⟩,Z2666,Z3816⟩,⟨⟨Z1137,Z6404,Z1137,Z1137⟩,(R u104 Z1962 104),(R Z2839 u103 103),(R (R Z5002 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z5566,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1353,Z6664,Z1353,Z1353⟩,(R u109 Z2314 109),Z3211⟩,⟨⟨(R Z506 u76 76),Z5976,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1504 29),Z6872,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2511 113),Z3613⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z6178,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1800,Z7582,Z1800,Z1800⟩,Z2748,Z3875⟩,⟨⟨Z1175,Z6444,Z1175,Z1175⟩,(R u104 (R (R Z2081 u72 72) u103 103) 104),(R u104 Z2876 104),(R (R (R (R Z5026 u12 12) u60 60) u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5120,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1205,Z6498,Z1205,Z1205⟩,Z2184,Z2978⟩,⟨⟨Z292,Z5760,Z292,Z292⟩,⟨Z1404,Z6755,Z1404,Z1404⟩,(R u45 Z2338 45),Z3320⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6020,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1557 29),Z7101,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2557 113),Z3680⟩,⟨⟨(R u20 Z1009 20),Z6244,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1848,Z7680,Z1848,Z1848⟩,Z2778,(R (R Z4936 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5307 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z6546,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,Z2229,Z3037⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z5811 u60 60) u124 124),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R (R Z1462 u76 76) u124 124),Z6804,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,(R u45 Z2385 45),Z3451⟩,⟨⟨(R u80 Z759 80),Z6068,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1606,Z7314,Z1606,Z1606⟩,(R u113 Z2605 113),Z3765⟩,⟨⟨Z1118,Z6350,Z1118,Z1118⟩,⟨(R u45 (R u39 Z1873 39) 45),Z7789,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z2815,(R (R Z4977 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5503 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1335,Z6630,Z1335,Z1335⟩,(R (R Z2268 u12 12) u60 60),(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u65 Z452 65),(R (R Z5870 u60 60) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1491 93),Z6841,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u80 Z2468 80),Z3527⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z6128,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1751,Z7506,Z1751,Z1751⟩,(R (R Z2678 u84 84) u124 124),Z3842⟩,⟨⟨Z1143,Z6412,Z1143,Z1143⟩,(R u39 Z1996 39),Z2844,(R (R Z5008 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5585 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1360,Z6678,Z1360,Z1360⟩,(R u109 Z2318 109),(R Z3259 u128 128)⟩,⟨⟨(R Z511 u76 76),Z5984,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1509 29),Z6947,(R u29 Z1509 29),(R u29 Z1509 29)⟩,Z2522,Z3617⟩,⟨⟨(R u20 Z993 20),Z6188,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R (R Z1814 u97 97) u103 103),Z7613,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z2755,(R (R Z4906 u12 12) u76 76)⟩,⟨⟨Z1181,Z6456,Z1181,Z1181⟩,(R u109 Z2121 109),(R u104 Z2885 104),(R (R Z5037 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5163,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 (R u8 Z1213 8) 20),Z6510,(R u20 (R u8 Z1213 8) 20),(R u20 (R u8 Z1213 8) 20)⟩,Z2191,Z2990⟩,⟨⟨(R Z296 u72 72),Z5773,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1409,Z6766,Z1409,Z1409⟩,(R u109 Z2358 109),Z3335⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6032,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1568 29),Z7155,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2576 49),Z3719⟩,⟨⟨(R u93 Z1076 93),Z6252,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1854,Z7718,Z1854,Z1854⟩,Z2782,(R (R Z4960 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5422,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1253 u72 72) u84 84),Z6554,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,Z2235,Z3043⟩,⟨⟨(R u8 Z356 8),Z5841,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u29 Z1470 29),Z6811,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u45 (R u39 Z2396 39) 45),Z3458⟩,⟨⟨(R u80 Z813 80),Z6080,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u80 Z1638 80),Z7346,(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u113 Z2615 113),Z3774⟩,⟨⟨Z1122,Z6358,Z1122,Z1122⟩,⟨Z1924,Z7833,Z1924,Z1924⟩,Z2822,(R (R Z4989 u12 12) u76 76)⟩⟩,⟨⟨⟨Z139,Z5526,Z139,Z139⟩,⟨Z1342,Z6638,Z1342,Z1342⟩,(R (R Z2291 u76 76) u124 124),(R u64 Z3169 64)⟩,⟨⟨(R Z483 u12 12),Z5956,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1495 93),Z6849,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2491 49),Z3536⟩,⟨⟨(R Z934 u81 81),Z6144,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1759 u97 97),Z7546,(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u113 Z2708 113),Z3850⟩,⟨⟨Z1147,Z6424,Z1147,Z1147⟩,(R (R u39 Z2002 39) u40 40),(R u64 Z2851 64),(R (R Z5014 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5660 u60 60) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1380,Z6690,Z1380,Z1380⟩,(R u109 Z2322 109),(R u64 Z3266 64)⟩,⟨⟨(R Z536 u12 12),Z5992,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1529 93),Z6996,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2527 49),Z3635⟩,⟨⟨(R u20 Z997 20),Z6200,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1820,Z7637,Z1820,Z1820⟩,Z2760,(R (R Z4915 u12 12) u76 76)⟩,⟨⟨Z1190,Z6467,Z1190,Z1190⟩,Z2150,(R u113 Z2927 113),(R (R (R (R Z5044 u12 12) u60 60) u76 76) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R (R Z5051 u12 12) u60 60) u76 76) u124 124),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1198,Z6476,Z1198,Z1198⟩,Z2170,Z2942⟩,⟨⟨(R u8 Z263 8),(R (R Z5706 u60 60) u124 124),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1391,Z6718,Z1391,Z1391⟩,(R u109 Z2328 109),(R u64 Z3274 64)⟩,⟨⟨Z557,Z6006,Z557,Z557⟩,⟨(R u93 Z1534 93),Z7027,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2550 113),Z3647⟩,⟨⟨(R u20 Z1002 20),Z6216,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1828,Z7654,Z1828,Z1828⟩,Z2770,(R (R Z4922 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5229,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 (R u8 Z1218 8) 20),Z6520,(R u20 (R u8 Z1218 8) 20),(R u20 (R u8 Z1218 8) 20)⟩,Z2212,(R Z2996 u124 124)⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z5781,(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1414,Z6774,Z1414,Z1414⟩,(R u109 Z2363 109),Z3395⟩,⟨⟨(R u80 Z708 80),Z6050,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1583 93),Z7238,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u49 Z2588 49),Z3741⟩,⟨⟨Z1095,Z6272,Z1095,Z1095⟩,⟨Z1860,Z7749,Z1860,Z1860⟩,Z2787,(R (R Z4966 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5459,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1292 93),Z6578,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2240,(R Z3048 u124 124)⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z5852,(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨(R u93 Z1484 93),Z6819,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2412 109),Z3465⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z6092,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R Z1654 u128 128),Z7489,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u20 Z2647 20),Z3811⟩,⟨⟨Z1133,Z6382,Z1133,Z1133⟩,(R u104 Z1953 104),(R Z2836 u103 103),(R (R (R (R Z4999 u12 12) u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z5547,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1347,Z6656,Z1347,Z1347⟩,(R u45 Z2303 45),(R Z3207 u128 128)⟩,⟨⟨Z503,Z5966,Z503,Z503⟩,⟨(R u29 Z1501 29),Z6869,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2506 113),Z3566⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z6156,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1765,Z7567,Z1765,Z1765⟩,Z2731,Z3861⟩,⟨⟨Z1167,Z6434,Z1167,Z1167⟩,(R u104 (R (R Z2078 u72 72) u103 103) 104),Z2870,(R (R Z5020 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z5055 u12 12) u60 60) u76 76) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z1202 20),Z6488,(R u20 Z1202 20),(R u20 Z1202 20)⟩,Z2179,(R Z2969 u60 60)⟩,⟨⟨Z283,(R (R Z5750 u60 60) u124 124),Z283,Z283⟩,⟨Z1396,Z6735,Z1396,Z1396⟩,(R u45 Z2333 45),(R u64 Z3284 64)⟩,⟨⟨(R Z561 u76 76),Z6014,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1554 29),Z7083,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2554 113),Z3675⟩,⟨⟨(R u20 Z1006 20),Z6228,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1838,Z7671,Z1838,Z1838⟩,Z2775,(R (R Z4933 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5255 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1231,Z6536,Z1231,Z1231⟩,Z2223,Z3018⟩,⟨⟨Z343,Z5788,Z343,Z343⟩,⟨Z1440,Z6799,Z1440,Z1440⟩,Z2382,Z3418⟩,⟨⟨(R Z747 u16 16),Z6060,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1593 93),Z7285,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2602 113),Z3761⟩,⟨⟨Z1114,Z6280,Z1114,Z1114⟩,⟨Z1864,Z7776,Z1864,Z1864⟩,(R u39 Z2801 39),(R (R Z4973 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5472,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1321,Z6588,Z1321,Z1321⟩,Z2247,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u65 Z434 65),(R (R Z5866 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1488 93),Z6833,(R u93 Z1488 93),(R u93 Z1488 93)⟩,Z2435,Z3500⟩,⟨⟨(R Z908 u17 17),Z6118,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R Z1735 u33 33),Z7496,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R Z2675 u124 124),Z3818⟩,⟨⟨Z1138,Z6406,Z1138,Z1138⟩,(R u104 Z1963 104),Z2840,(R (R Z5003 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z5568,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1354,Z6668,Z1354,Z1354⟩,(R u109 Z2315 109),(R u64 Z3216 64)⟩,⟨⟨(R Z507 u76 76),Z5978,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1505 29),Z6874,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2512 113),Z3614⟩,⟨⟨(R u20 Z990 20),Z6182,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1811,Z7583,Z1811,Z1811⟩,Z2749,Z3879⟩,⟨⟨Z1178,Z6450,Z1178,Z1178⟩,(R u45 Z2084 45),(R u104 Z2878 104),(R (R Z5027 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5135 u60 60) u124 124),Z35,Z35⟩,⟨(R u20 (R u8 Z1207 8) 20),Z6500,(R u20 (R u8 Z1207 8) 20),(R u20 (R u8 Z1207 8) 20)⟩,Z2185,Z2979⟩,⟨⟨Z293,Z5768,Z293,Z293⟩,⟨Z1406,Z6757,Z1406,Z1406⟩,(R u45 Z2339 45),Z3324⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6022,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1564 29),Z7112,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2558 113),Z3684⟩,⟨⟨Z1042,Z6246,Z1042,Z1042⟩,⟨(R u104 Z1849 104),Z7698,(R u104 Z1849 104),(R u104 Z1849 104)⟩,Z2779,(R (R Z4952 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5310 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1250 u72 72) u84 84),Z6548,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,Z2230,Z3038⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z5814 u60 60) u124 124),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z6806,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,(R u45 Z2386 45),Z3452⟩,⟨⟨Z776,Z6074,Z776,Z776⟩,⟨(R u64 Z1624 64),Z7323,(R u64 Z1624 64),(R u64 Z1624 64)⟩,(R u113 Z2612 113),Z3767⟩,⟨⟨Z1119,Z6352,Z1119,Z1119⟩,⟨(R u109 Z1905 109),Z7818,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2817,(R (R Z4978 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5506 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1336,Z6632,Z1336,Z1336⟩,Z2269,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z455,Z5871,Z455,Z455⟩,⟨(R u93 Z1492 93),Z6842,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u104 (R u80 Z2470 80) 104),Z3528⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z6134,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1752,Z7510,Z1752,Z1752⟩,(R (R Z2679 u84 84) u124 124),Z3843⟩,⟨⟨Z1144,Z6414,Z1144,Z1144⟩,(R (R u39 Z1999 39) u40 40),(R u64 Z2845 64),(R (R (R (R Z5009 u12 12) u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5636,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1368,Z6680,Z1368,Z1368⟩,(R u109 Z2319 109),(R Z3260 u128 128)⟩,⟨⟨Z512,Z5986,Z512,Z512⟩,⟨(R u29 Z1510 29),Z6965,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u49 Z2523 49),Z3620⟩,⟨⟨(R u20 Z994 20),Z6190,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1815 u97 97),Z7618,(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2756,(R (R Z4907 u12 12) u76 76)⟩,⟨⟨Z1182,Z6458,Z1182,Z1182⟩,(R u109 Z2122 109),(R Z2888 u128 128),(R (R (R (R Z5039 u12 12) u60 60) u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5187 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1214 20),Z6512,(R u20 Z1214 20),(R u20 Z1214 20)⟩,Z2197,Z2991⟩,⟨⟨(R Z297 u72 72),Z5774,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1410,Z6769,Z1410,Z1410⟩,(R u109 Z2359 109),Z3337⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6034,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1569 29),Z7158,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2577 49),Z3726⟩,⟨⟨(R u93 Z1077 93),Z6256,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z1855 104),Z7725,(R u104 Z1855 104),(R u104 Z1855 104)⟩,Z2783,(R (R Z4962 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5424,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1255 29),Z6556,(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2236,Z3044⟩,⟨⟨(R u8 Z359 8),Z5842,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u29 Z1471 29),Z6812,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u45 (R u39 Z2397 39) 45),Z3460⟩,⟨⟨(R u80 Z819 80),Z6082,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u80 Z1640 80),Z7351,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u113 Z2616 113),Z3793⟩,⟨⟨Z1125,Z6362,Z1125,Z1125⟩,⟨Z1943,Z7835,Z1943,Z1943⟩,Z2828,(R (R Z4991 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,Z5531,Z141,Z141⟩,⟨Z1343,Z6640,Z1343,Z1343⟩,(R (R Z2293 u76 76) u124 124),Z3183⟩,⟨⟨Z491,Z5958,Z491,Z491⟩,⟨(R u93 Z1496 93),Z6850,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2492 49),Z3540⟩,⟨⟨(R u20 Z941 20),Z6146,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1760 u97 97),Z7547,(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u113 Z2713 113),Z3852⟩,⟨⟨Z1148,Z6426,Z1148,Z1148⟩,(R u104 Z2067 104),(R u64 Z2855 64),(R (R Z5015 u12 12) u76 76)⟩⟩,⟨⟨⟨Z244,Z5694,Z244,Z244⟩,⟨Z1383,Z6692,Z1383,Z1383⟩,(R u109 Z2323 109),(R u64 Z3267 64)⟩,⟨⟨(R Z537 u12 12),Z5994,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1530 93),Z7017,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u49 Z2528 49),Z3637⟩,⟨⟨(R u20 Z998 20),Z6208,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1821,Z7643,Z1821,Z1821⟩,Z2762,(R (R Z4917 u12 12) u76 76)⟩,⟨⟨Z1193,Z6468,Z1193,Z1193⟩,Z2151,(R u113 Z2928 113),(R (R Z5046 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5052 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1199,Z6480,Z1199,Z1199⟩,Z2171,Z2946⟩,⟨⟨Z267,(R (R Z5722 u60 60) u124 124),Z267,Z267⟩,⟨Z1393,Z6725,Z1393,Z1393⟩,(R u45 Z2330 45),(R u64 Z3278 64)⟩,⟨⟨Z558,Z6008,Z558,Z558⟩,⟨(R u93 Z1535 93),Z7029,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2551 113),Z3649⟩,⟨⟨(R u20 Z1003 20),Z6218,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1832,Z7667,Z1832,Z1832⟩,Z2771,(R (R Z4923 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5231,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 (R u8 Z1220 8) 20),Z6524,(R u20 (R u8 Z1220 8) 20),(R u20 (R u8 Z1220 8) 20)⟩,Z2217,Z2997⟩,⟨⟨(R u39 (R u8 Z310 8) 39),(R (R Z5783 u60 60) u124 124),(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨(R u20 Z1415 20),Z6793,(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u109 Z2364 109),Z3397⟩,⟨⟨(R u80 Z712 80),Z6052,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1590 93),Z7239,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2589 49),Z3756⟩,⟨⟨Z1107,Z6274,Z1107,Z1107⟩,⟨(R u104 Z1861 104),Z7754,(R u104 Z1861 104),(R u104 Z1861 104)⟩,(R u39 Z2795 39),(R (R Z4967 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5460,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1293 93),Z6580,(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2241,(R Z3049 u124 124)⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),(R (R Z5857 u60 60) u124 124),(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R u93 Z1485 93),Z6820,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2420 109),Z3467⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z6096,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1712,Z7490,Z1712,Z1712⟩,(R Z2649 u60 60),Z3813⟩,⟨⟨Z1134,Z6386,Z1134,Z1134⟩,(R u104 Z1954 104),(R Z2837 u103 103),(R (R Z5000 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z5549,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1348,Z6658,Z1348,Z1348⟩,(R u45 Z2312 45),(R Z3208 u128 128)⟩,⟨⟨Z504,Z5968,Z504,Z504⟩,⟨(R u29 Z1502 29),Z6870,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2507 113),Z3575⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z6160,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R u39 Z1770 39),Z7571,(R u39 Z1770 39),(R u39 Z1770 39)⟩,Z2734,Z3866⟩,⟨⟨Z1169,Z6436,Z1169,Z1169⟩,(R u104 (R (R Z2079 u72 72) u103 103) 104),(R u104 Z2872 104),(R (R Z5023 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5056 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1203,Z6494,Z1203,Z1203⟩,Z2180,(R Z2970 u60 60)⟩,⟨⟨Z290,(R (R Z5751 u60 60) u124 124),Z290,Z290⟩,⟨Z1400,Z6736,Z1400,Z1400⟩,(R u45 Z2336 45),Z3318⟩,⟨⟨(R Z562 u76 76),Z6016,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1555 29),Z7089,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2555 113),Z3677⟩,⟨⟨(R u20 Z1007 20),Z6238,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u104 Z1845 104),Z7673,(R u104 Z1845 104),(R u104 Z1845 104)⟩,Z2776,(R (R (R (R Z4934 u12 12) u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5265 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1236,Z6542,Z1236,Z1236⟩,Z2224,(R Z3020 u60 60)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z5799 u60 60) u124 124),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R (R Z1460 u76 76) u84 84),Z6800,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,(R u45 Z2383 45),Z3422⟩,⟨⟨(R Z748 u16 16),Z6062,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1594 93),Z7307,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2603 113),Z3762⟩,⟨⟨Z1116,Z6284,Z1116,Z1116⟩,⟨Z1868,Z7777,Z1868,Z1868⟩,(R u39 Z2807 39),(R (R Z4975 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5478 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1327,Z6592,Z1327,Z1327⟩,(R Z2263 u60 60),(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u65 Z440 65),(R (R Z5867 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1489 93),Z6834,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u64 Z2441 64),Z3503⟩,⟨⟨Z926,Z6122,Z926,Z926⟩,⟨(R Z1736 u33 33),Z7503,(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R (R Z2676 u84 84) u124 124),Z3823⟩,⟨⟨Z1140,Z6408,Z1140,Z1140⟩,(R u104 Z1966 104),Z2841,(R (R Z5005 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5581 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1356,Z6674,Z1356,Z1356⟩,(R u109 Z2316 109),Z3254⟩,⟨⟨(R Z508 u76 76),Z5980,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1506 29),Z6876,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2515 113),Z3615⟩,⟨⟨(R u20 Z991 20),Z6184,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R (R Z1812 u97 97) u103 103),Z7592,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,Z2750,Z3881⟩,⟨⟨Z1179,Z6452,Z1179,Z1179⟩,(R u109 Z2110 109),Z2879,(R (R Z5028 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5150,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u8 Z1209 8),Z6506,(R u8 Z1209 8),(R u8 Z1209 8)⟩,Z2187,Z2982⟩,⟨⟨(R Z294 u72 72),(R (R Z5771 u60 60) u124 124),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1407,Z6758,Z1407,Z1407⟩,(R u109 Z2356 109),Z3326⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6024,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1565 29),Z7113,(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2574,Z3688⟩,⟨⟨(R u29 Z1044 29),Z6248,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u104 Z1850 104),Z7703,(R u104 Z1850 104),(R u104 Z1850 104)⟩,Z2780,(R (R Z4955 u12 12) u76 76)⟩⟩,⟨⟨⟨Z88,(R (R Z5311 u60 60) u124 124),Z88,Z88⟩,⟨(R Z1251 u72 72),Z6550,(R Z1251 u72 72),(R Z1251 u72 72)⟩,Z2231,Z3041⟩,⟨⟨(R Z352 u103 103),Z5816,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z6807,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,(R u45 (R u39 Z2393 39) 45),Z3454⟩,⟨⟨(R u80 Z806 80),Z6076,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1627 u16 16),Z7326,(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u113 Z2613 113),Z3769⟩,⟨⟨Z1120,Z6354,Z1120,Z1120⟩,⟨(R u109 Z1906 109),Z7820,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2818,(R (R Z4980 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5507 u60 60) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1337,Z6634,Z1337,Z1337⟩,Z2270,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z459,(R (R Z5872 u60 60) u124 124),Z459,Z459⟩,⟨(R u93 Z1493 93),Z6843,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u104 (R u80 Z2479 80) 104),Z3531⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z6136,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1755,Z7516,Z1755,Z1755⟩,(R (R Z2680 u84 84) u124 124),Z3847⟩,⟨⟨Z1145,Z6416,Z1145,Z1145⟩,(R (R u39 Z2000 39) u40 40),Z2847,(R (R Z5010 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5647 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1369,Z6682,Z1369,Z1369⟩,(R u109 Z2320 109),(R Z3261 u128 128)⟩,⟨⟨Z531,Z5988,Z531,Z531⟩,⟨(R u93 Z1527 93),Z6977,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2524 49),Z3632⟩,⟨⟨(R u20 Z995 20),Z6192,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R (R Z1817 u97 97) u103 103),Z7621,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2757,(R (R Z4910 u12 12) u76 76)⟩,⟨⟨Z1184,Z6460,Z1184,Z1184⟩,Z2136,(R u49 Z2895 49),(R (R Z5040 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z5190 u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u8 Z1215 8),Z6514,(R u8 Z1215 8),(R u8 Z1215 8)⟩,Z2198,Z2992⟩,⟨⟨(R Z299 u72 72),Z5777,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1411,Z6770,Z1411,Z1411⟩,(R u109 Z2360 109),Z3339⟩,⟨⟨Z671,Z6038,Z671,Z671⟩,⟨(R u93 Z1580 93),Z7159,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2578 49),Z3729⟩,⟨⟨(R u93 Z1082 93),Z6258,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 Z1856 104),Z7734,(R u104 Z1856 104),(R u104 Z1856 104)⟩,Z2784,(R (R (R (R Z4963 u12 12) u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5427,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1281 93),Z6560,(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2237,Z3045⟩,⟨⟨(R u8 Z365 8),(R (R Z5847 u60 60) u124 124),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u29 Z1472 29),Z6813,(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u45 Z2398 45),Z3462⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z6086,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨Z1643,Z7381,Z1643,Z1643⟩,(R u113 Z2617 113),Z3794⟩,⟨⟨Z1128,Z6366,Z1128,Z1128⟩,⟨(R Z1946 u40 40),Z7844,(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z2831,(R (R Z4992 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u20 Z157 20),Z5537,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1344,Z6644,Z1344,Z1344⟩,(R (R Z2294 u76 76) u124 124),Z3202⟩,⟨⟨Z492,Z5960,Z492,Z492⟩,⟨(R u93 Z1497 93),Z6851,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2496 49),Z3542⟩,⟨⟨(R Z962 u17 17),Z6148,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R Z1761 u97 97),Z7552,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u113 Z2714 113),Z3854⟩,⟨⟨Z1154,Z6428,Z1154,Z1154⟩,(R u104 Z2068 104),(R u64 Z2858 64),(R (R Z5016 u12 12) u76 76)⟩⟩,⟨⟨⟨Z247,Z5697,Z247,Z247⟩,⟨Z1388,Z6694,Z1388,Z1388⟩,(R u109 Z2324 109),(R u64 Z3268 64)⟩,⟨⟨Z551,Z5996,Z551,Z551⟩,⟨(R u93 Z1531 93),Z7020,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2530 49),Z3639⟩,⟨⟨(R u20 Z999 20),Z6210,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1822,Z7645,Z1822,Z1822⟩,Z2764,(R (R (R (R Z4918 u12 12) u60 60) u76 76) u124 124)⟩,⟨⟨Z1195,Z6470,Z1195,Z1195⟩,Z2152,(R u113 Z2933 113),(R (R Z5047 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21299 ok21299)
