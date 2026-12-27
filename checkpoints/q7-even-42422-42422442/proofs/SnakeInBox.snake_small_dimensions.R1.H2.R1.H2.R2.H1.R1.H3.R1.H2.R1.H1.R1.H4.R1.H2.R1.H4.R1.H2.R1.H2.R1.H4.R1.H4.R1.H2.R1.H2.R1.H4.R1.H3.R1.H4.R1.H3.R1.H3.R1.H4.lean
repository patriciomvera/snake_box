import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s29116 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 864786796906020910) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1499191) (lf 7379562415175108132908) (lf 1499191) (lf 1499191)) (node (lf 5973401673) (lf 138003205521488) (lf 5973401673) (lf 5973401673)) (node (lf 140204310323415) (lf 1044953867785797712) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 98966516703378) (lf 1080973869248479299) (lf 98966516703378) (lf 98966516703378)) (node (lf 4362575917) (lf 7379517383576880857140) (lf 4362575917) (lf 4362575917)) (node (lf 17114587295) (lf 1062950674377408520) (lf 17114587295) (lf 17114587295)) (lf 3326211)) (node (node (lf 123158188507292) (lf 9371720694350722990108) (lf 123158188507292) (lf 123158188507292)) (node (lf 12027736542807803314182) (lf 9371846814931498893376) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577781927) (lf 7969732111551181389844) (lf 16577781927) (lf 16577781927)) (lf 3227975)) (node (node (lf 12684992677) (lf 8855220868584682405918) (lf 12684992677) (lf 12684992677)) (node (lf 100344827939109294114897932) (lf 118757658394632) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114718443) (lf 7969876235535350530084) (lf 17114718443) (lf 17114718443)) (lf 3359103))) (node (node (node (lf 872488965) (lf 963869282075697204) (lf 872488965) (lf 872488965)) (node (lf 105015642742935) (lf 8855401020266358947884) (lf 105015642742935) (lf 105015642742935)) (node (lf 680011) (lf 5368807432) (lf 680011) (lf 680011)) (lf 135256306679992)) (node (node (lf 819742003734659206) (lf 1080981569252753494) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16980091037) (lf 8855337974269622157364) (lf 16980091037) (lf 16980091037)) (node (lf 1876131) (lf 1062968266563715080) (lf 1876131) (lf 1876131)) (lf 3359007)) (node (node (lf 1026919682631049378) (lf 9371756723147742019612) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 44535120453641) (lf 7896125307828606435400) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040960235) (lf 891794095449096212) (lf 16040960235) (lf 16040960235)) (lf 3490133)) (node (node (lf 12953444525) (lf 8855256897381701435422) (lf 12953444525) (lf 12953444525)) (node (lf 53331750395977) (lf 137998642053140) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192107241) (lf 8781713118765142343716) (lf 132507192107241) (lf 132507192107241)) (lf 900805692213452828))) (node (node (node (lf 11208417415) (lf 1008913531129298998) (lf 11208417415) (lf 11208417415)) (node (lf 4362543157) (lf 7379517380278345973806) (lf 4362543157) (lf 4362543157)) (node (lf 9224371956932425629850) (lf 747680004065902600) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 114852565098911132447113276)) (node (node (lf 1261038683465875464) (lf 1144037463741677664) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 12819292319) (lf 7379562420672666271798) (lf 12819292319) (lf 12819292319)) (node (lf 7315693637) (lf 828753594659684364) (lf 7315693637) (lf 7315693637)) (lf 3440943)) (node (node (lf 2617548809) (lf 8265042150715703230492) (lf 2617548809) (lf 2617548809)) (node (lf 119310502125765) (lf 9298122895628379537484) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507057873101) (lf 828744800177422358) (lf 132507057873101) (lf 132507057873101)) (lf 3473761)) (node (node (lf 16308936883) (lf 7896125284738862252062) (lf 16308936883) (lf 16308936883)) (node (lf 7852466197) (lf 828752501791981604) (lf 7852466197) (lf 7852466197)) (node (lf 7852564533) (lf 9003056034351061729318) (lf 7852564533) (lf 7852564533)) (lf 810734798842003486))) (node (node (node (lf 10134659219) (lf 1008913531800387648) (lf 10134659219) (lf 10134659219)) (node (lf 417819) (lf 9371846805035894243374) (lf 417819) (lf 417819)) (node (lf 14832738461) (lf 1071946878649925640) (lf 14832738461) (lf 14832738461)) (lf 1148555359906676926)) (node (node (lf 85837127663780156267462668) (lf 7526983236581629083676) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1630403) (lf 9371864823832450269238) (lf 1630403) (lf 1630403)) (node (lf 7986815079) (lf 90165322481678) (lf 7986815079) (lf 7986815079)) (lf 3391803)) (node (node (lf 11611234443) (lf 9298239962830412316700) (lf 11611234443) (lf 11611234443)) (node (lf 1663115) (lf 9372081019704308629600) (lf 1663115) (lf 1663115)) (node (lf 8855504637150434525356) (lf 9076861016248450646038) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3482023)) (node (node (lf 101716973740197) (lf 7084333445201925619756) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038389123694614) (lf 1044926383417786406) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13798732086116386390070) (lf 8707908139066776682552) (lf 13798732086116386390070) (lf 13798732086116386390070)) (lf 1144001175226966046)))) (node (node (node (node (lf 1335429) (lf 1008901984982138926) (lf 1335429) (lf 1335429)) (node (lf 93694038668630720082395158) (lf 8855301941074556616748) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510288969) (lf 138005084799056) (lf 6510288969) (lf 6510288969)) (node (lf 9372058511608756486326) (lf 1108015258624950352) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 2080563219) (lf 963882476215304259) (lf 2080563219) (lf 2080563219)) (node (lf 4094074909) (lf 9297978767246163886132) (lf 4094074909) (lf 4094074909)) (node (lf 6510288977) (lf 972885277557686280) (lf 6510288977) (lf 6510288977)) (lf 3195149)) (node (node (lf 417827) (lf 8264925057125391384604) (lf 417827) (lf 417827)) (node (lf 13490512007) (lf 9298077853035035983936) (lf 13490512007) (lf 13490512007)) (node (lf 7047274569) (lf 6789149498030877360148) (lf 7047274569) (lf 7047274569)) (lf 3457353)) (node (node (lf 1433647) (lf 7084360459103108497438) (lf 1433647) (lf 1433647)) (node (lf 120960038027460) (lf 138004547862536) (lf 120960038027460) (lf 120960038027460)) (node (lf 140203773452463) (lf 8707755005684329529380) (lf 140203773452463) (lf 140203773452463)) (lf 3473791))) (node (node (node (lf 4630814725) (lf 1080962877555081268) (lf 4630814725) (lf 4630814725)) (node (lf 9076653869361651925142) (lf 9298167914032467279916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810643) (lf 101158827966472) (lf 1810643) (lf 1810643)) (lf 134155989614776)) (node (node (lf 963870386419851398) (lf 1144031964036055126) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362592303) (lf 8855355988668131672116) (lf 4362592303) (lf 4362592303)) (node (lf 1892515) (lf 1099008059235991560) (lf 1892515) (lf 1892515)) (lf 3490079)) (node (node (lf 1368103) (lf 8264961085922410414108) (lf 1368103) (lf 1368103)) (node (lf 48933703852101) (lf 9371864833728054919240) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040943787) (lf 8707836061681529323540) (lf 16040943787) (lf 16040943787)) (lf 3424599)) (node (node (lf 1974447) (lf 7527136360068471586846) (lf 1974447) (lf 1974447)) (node (lf 1513262256791060552) (lf 1044920335634071572) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 132507124990184) (lf 8560118003799113007142) (lf 132507124990184) (lf 132507124990184)) (lf 1008895937198424092))) (node (node (node (lf 73733) (lf 1135007169977540662) (lf 73733) (lf 73733)) (node (lf 12416639157) (lf 9297978763947629002798) (lf 12416639157) (lf 12416639157)) (node (lf 8389402717) (lf 972859988789870600) (lf 8389402717) (lf 8389402717)) (lf 1139548161054703804)) (node (node (lf 1261056277933621256) (lf 1144046257687216240) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 17114325151) (lf 8855301946572114755638) (lf 17114325151) (lf 17114325151)) (node (lf 16443580645) (lf 107757508788236) (lf 16443580645) (lf 16443580645)) (lf 3391797)) (node (node (lf 7046750217) (lf 7896125283639350624284) (lf 7046750217) (lf 7046750217)) (node (lf 1044953874296258756) (lf 9371954907919625748556) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 130307900154029) (lf 8781478923887937257494) (lf 130307900154029) (lf 130307900154029)) (lf 3195235)) (node (node (lf 1482805) (lf 9371864810638310735902) (lf 1482805) (lf 1482805)) (node (lf 12544308438262711205908) (lf 972867689868099620) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 139104664576181) (lf 7969876246530466807864) (lf 139104664576181) (lf 139104664576181)) (lf 864777994370547742))) (node (node (node (lf 14161207443) (lf 1080971125838446656) (lf 14161207443) (lf 14161207443)) (node (lf 1548467) (lf 9371864819434403758126) (lf 1548467) (lf 1548467)) (node (lf 6510338079) (lf 882796790993436680) (lf 6510338079) (lf 6510338079)) (lf 8523849793)) (node (node (lf 10551816850382935736334) (lf 9297870667660967264284) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 5167980613) (lf 9371909859828724056118) (lf 5167980613) (lf 5167980613)) (node (lf 7449927751) (lf 1108015258624950286) (lf 7449927751) (lf 7449927751)) (lf 3350935)) (node (node (lf 8633859947400709554314) (lf 7084324430306089467934) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551710789) (lf 10401988616) (lf 59928551710789) (lf 59928551710789)) (node (lf 1957999) (lf 8560036937906308562980) (lf 1957999) (lf 1957999)) (lf 3252619)) (node (node (lf 103916265447589) (lf 9371729710346070769708) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804116066455) (lf 1130537658029604902) (lf 135804116066455) (lf 135804116066455)) (node (lf 113039213249465437307715638) (lf 8560181070686570725444) (lf 113039213249465437307715638) (lf 113039213249465437307715638)) (lf 878307491996762156)))) (node (node (node (node (lf 1335431) (lf 1135002771931029550) (lf 1335431) (lf 1335431)) (node (lf 93696104730989123407757334) (lf 8265042159511796252716) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101272265) (lf 1071975468972752984) (lf 15101272265) (lf 15101272265)) (lf 16577798361)) (node (node (lf 3691175943) (lf 1080976071694614604) (lf 3691175943) (lf 3691175943)) (node (lf 8389107741) (lf 7896071253637961613364) (lf 8389107741) (lf 8389107741)) (node (lf 843877) (lf 108857020432392) (lf 843877) (lf 843877)) (lf 3490073)) (node (node (lf 1466531) (lf 6715425576528734748700) (lf 1466531) (lf 1466531)) (node (lf 8486466154191170060422) (lf 9298122889031309770816) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404873) (lf 8707691946493453205524) (lf 132506789404873) (lf 132506789404873)) (lf 3178833)) (node (node (lf 11142328850567594852390) (lf 8855247890182446678046) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 129757137707204) (lf 135250333057032) (lf 129757137707204) (lf 129757137707204)) (node (lf 1974385) (lf 1071946878650286116) (lf 1974385) (lf 1974385)) (lf 711654507528044572))) (node (node (node (lf 107763146588293) (lf 1144021519816441908) (lf 107763146588293) (lf 107763146588293)) (node (lf 1515577) (lf 9372080991117006307372) (lf 1515577) (lf 1515577)) (node (lf 1827027) (lf 882786895388639240) (lf 1827027) (lf 1827027)) (lf 2072827)) (node (node (lf 5972877333) (lf 1080987066810892384) (lf 5972877333) (lf 5972877333)) (node (lf 4228309023) (lf 9298122882434240004148) (lf 4228309023) (lf 4228309023)) (node (lf 1990851) (lf 81369229328396) (lf 1990851) (lf 1990851)) (lf 3457321)) (node (node (lf 127005875364007) (lf 7379562406379015110684) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166948361) (lf 9371909869724328706120) (lf 48933166948361) (lf 48933166948361)) (node (lf 68727060930637) (lf 738672807629848598) (lf 68727060930637) (lf 68727060930637)) (lf 3391835)) (node (node (lf 131954281660588) (lf 9298023791147809767454) (lf 131954281660588) (lf 131954281660588)) (node (lf 1728595) (lf 828747553654112278) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 882796791798988838) (lf 16443662515) (lf 16443662515)) (lf 1080949679992627228))) (node (node (node (lf 24740957888523) (lf 918839888039215168) (lf 24740957888523) (lf 24740957888523)) (node (lf 516157) (lf 7896071250339426730030) (lf 516157) (lf 516157)) (node (lf 761885) (lf 747687700647411720) (lf 761885) (lf 761885)) (lf 2089087)) (node (node (lf 1302683) (lf 1144052852273938499) (lf 1302683) (lf 1302683)) (node (lf 1581247) (lf 8265042165009354391606) (lf 1581247) (lf 1581247)) (node (lf 15906676933) (lf 129749620490252) (lf 15906676933) (lf 15906676933)) (lf 3522869)) (node (node (lf 7046897673) (lf 9371864809538799108124) (lf 7046897673) (lf 7046897673)) (node (lf 127557845983430) (lf 8855446079352376918102) (lf 127557845983430) (lf 127557845983430)) (node (lf 139104396091597) (lf 8560181045397803286550) (lf 139104396091597) (lf 139104396091597)) (lf 3178857)) (node (node (lf 64324987412517) (lf 9371909846634584522782) (lf 64324987412517) (lf 64324987412517)) (node (lf 1761367) (lf 828753601303609382) (lf 1761367) (lf 1761367)) (node (lf 139104664461493) (lf 8560181064089500958776) (lf 139104664461493) (lf 139104664461493)) (lf 963857187447791646))) (node (node (node (lf 3557007381) (lf 1144019869408149568) (lf 3557007381) (lf 3557007381)) (node (lf 1564843) (lf 9371909855430677545006) (lf 1564843) (lf 1564843)) (node (lf 15101321431) (lf 1062940778772611080) (lf 15101321431) (lf 15101321431)) (lf 8389533793)) (node (node (lf 1302685) (lf 6715389547731715719196) (lf 1302685) (lf 1302685)) (node (lf 125907571875973) (lf 9298239977124063477814) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040927463) (lf 7231799298206673846292) (lf 16040927463) (lf 16040927463)) (lf 3473729)) (node (node (lf 11068316684945203691532) (lf 8855211861385427648542) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 59929625501773) (lf 91269867290632) (lf 59929625501773) (lf 59929625501773)) (node (lf 13503584176538450182190) (lf 7231952429390097743908) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3219847)) (node (node (lf 134702591025301) (lf 8264952087519248678956) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076770979996205891734) (lf 1044936279022436408) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783975) (lf 8560262135479863541828) (lf 17114783975) (lf 17114783975)) (lf 1008900880973979692)))) (node (node (node (node (lf 1335443) (lf 864790088998453300) (lf 1335443) (lf 1335443)) (node (lf 101717107859607) (lf 8265060173910305767468) (lf 101717107859607) (lf 101717107859607)) (node (lf 1007709) (lf 1108015261108060268) (lf 1007709) (lf 1007709)) (lf 16443580601)) (node (node (lf 118208171532435) (lf 1144026463994478659) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685058205) (lf 9371810779537410097204) (lf 12685058205) (lf 12685058205)) (node (lf 1892581) (lf 118753162035208) (lf 1892581) (lf 1892581)) (lf 3440925)) (node (node (lf 99517413499013) (lf 7896017197248293535772) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259987013) (lf 9371954901322555981888) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175145161) (lf 7305793440084505690132) (lf 16175145161) (lf 16175145161)) (lf 3375445)) (node (node (lf 12819226791) (lf 7379517371482252951582) (lf 12819226791) (lf 12819226791)) (node (lf 15973564614) (lf 747682760227078164) (lf 15973564614) (lf 15973564614)) (node (lf 7584194665) (lf 8707836070477622345764) (lf 7584194665) (lf 7584194665)) (lf 819740898585133084))) (node (node (node (lf 4764803079) (lf 963870386754863158) (lf 4764803079) (lf 4764803079)) (node (lf 4362543159) (lf 8855247898978539700270) (lf 4362543159) (lf 4362543159)) (node (lf 1728715) (lf 1044916484389896200) (lf 1728715) (lf 1728715)) (lf 2072701)) (node (node (lf 3825377289) (lf 1135030259721961539) (lf 3825377289) (lf 3825377289)) (node (lf 8523341855) (lf 9371954894725486215220) (lf 8523341855) (lf 8523341855)) (node (lf 7315726437) (lf 828752495148040204) (lf 7315726437) (lf 7315726437)) (lf 3457325)) (node (node (lf 1035923583015338118) (lf 8855301932278463594524) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729796874249) (lf 9298239987019668127816) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792233005) (lf 747680006884605974) (lf 68726792233005) (lf 68726792233005)) (lf 3318163)) (node (node (lf 7717953587) (lf 8265042151815214858270) (lf 7717953587) (lf 7717953587)) (node (lf 16309182611) (lf 1071941933532561430) (lf 16309182611) (lf 16309182611)) (node (lf 9224480056519836713138) (lf 1098969576328790054) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1144000075715338268))) (node (node (node (lf 25840603750407) (lf 963875879145463872) (lf 25840603750407) (lf 25840603750407)) (node (lf 516147) (lf 9371810776238875213870) (lf 516147) (lf 516147)) (node (lf 15101305037) (lf 90165322481672) (lf 15101305037) (lf 15101305037)) (lf 115457101795695841518534718)) (node (node (lf 10478020865789331144716) (lf 6641539521041959993372) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 581699) (lf 7896125297933001785398) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 1108015258624950284) (lf 15369543845) (lf 15369543845)) (lf 3473719)) (node (node (lf 3154485291) (lf 9371909845535072895004) (lf 3154485291) (lf 3154485291)) (node (lf 5167996939) (lf 9372026971011221946454) (lf 5167996939) (lf 5167996939)) (node (lf 130307497500845) (lf 1071939182068891670) (lf 130307497500845) (lf 130307497500845)) (lf 3195245)) (node (node (lf 93089501971846011145191444) (lf 9298239963929923944478) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103367511432038939215151174) (lf 91269867634726) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826975162455) (lf 1098979471933440056) (lf 69826975162455) (lf 69826975162455)) (lf 1080950779504255006))) (node (node (node (lf 99516339626131) (lf 963880277192015907) (lf 99516339626131) (lf 99516339626131)) (node (lf 1400987) (lf 9298239972726016966702) (lf 1400987) (lf 1400987)) (node (lf 17114587351) (lf 891813885987192840) (lf 17114587351) (lf 17114587351)) (lf 1729451534465237088)) (node (node (lf 1843359) (lf 7895981168451274506268) (lf 1843359) (lf 1843359)) (node (lf 1026930679425286276) (lf 7896107289032050409536) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577847527) (lf 9002686729286012026900) (lf 16577847527) (lf 16577847527)) (lf 3195205)) (node (node (lf 90673421238057828838834188) (lf 7084333437505344225310) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939109294114947140) (lf 138001863180296) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175194343) (lf 8560118002699601379364) (lf 16175194343) (lf 16175194343)) (lf 3441021)) (node (node (lf 9002857885867424759956) (lf 7084369473998944649260) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510288983) (lf 138001863278660) (lf 6510288983) (lf 6510288983)) (node (lf 16577781943) (lf 972886377069412422) (lf 16577781943) (lf 16577781943)) (lf 1144008874291871788))))) (node (node (node (node (node (lf 1106053) (lf 864786790463569966) (lf 1106053) (lf 1106053)) (node (lf 31339772796967) (lf 7527136367765052981292) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288969) (lf 138004279394384) (lf 6510288969) (lf 6510288969)) (node (lf 140204310323383) (lf 1062968266563715152) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 98966046916740) (lf 1135017065582231619) (lf 98966046916740) (lf 98966046916740)) (node (lf 4362575901) (lf 7527091336166825705524) (lf 4362575901) (lf 4362575901)) (node (lf 1843297) (lf 1098979471933243400) (lf 1843297) (lf 1843297)) (lf 3449251)) (node (node (lf 303139) (lf 6641611578635998052380) (lf 303139) (lf 303139)) (node (lf 98531217821732469624815622) (lf 7896125303430559924288) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15503777959) (lf 8560027921910960783380) (lf 15503777959) (lf 15503777959)) (lf 3293511)) (node (node (lf 15906218149) (lf 9297942726354516951070) (lf 15906218149) (lf 15906218149)) (node (lf 130305886871749) (lf 127553751547912) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203773485231) (lf 8707745998485074772004) (lf 140203773485231) (lf 140203773485231)) (lf 3383707))) (node (node (node (lf 1409359877) (lf 1008905283517022260) (lf 1409359877) (lf 1409359877)) (node (lf 135801968320663) (lf 9298122878036193493036) (lf 135801968320663) (lf 135801968320663)) (node (lf 679963) (lf 118753161478152) (lf 679963) (lf 679963)) (lf 135256306548920)) (node (node (lf 963857191810515078) (lf 1080981565829988419) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9298023808193998979228) (lf 9298059832039456702516) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1925351) (lf 1098997064119549960) (lf 1925351) (lf 1925351)) (lf 3408159)) (node (node (lf 1026915284114751620) (lf 7084369465202851627036) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333745223) (lf 8265060189303468556360) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726091) (lf 8560181044298291658772) (lf 15906726091) (lf 15906726091)) (lf 3539285)) (node (node (lf 1433773) (lf 9297978755151535980574) (lf 1433773) (lf 1433773)) (node (lf 62127843418185) (lf 972862741596012564) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194349) (lf 9076861023945032040484) (lf 16175194349) (lf 16175194349)) (lf 918820090991370268))) (node (node (node (lf 13355901063) (lf 1080963977066709046) (lf 13355901063) (lf 13355901063)) (node (lf 466997) (lf 7896026214343152943150) (lf 466997) (lf 466997)) (node (lf 1810525) (lf 828744798566531080) (lf 1810525) (lf 1810525)) (lf 139104664527069)) (node (node (lf 1261056275651919880) (lf 1135039058432458864) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 17114325175) (lf 7527136373262611120182) (lf 17114325175) (lf 17114325175)) (node (lf 7852564549) (lf 91264834125836) (lf 7852564549) (lf 7852564549)) (lf 3457327)) (node (node (lf 7046750245) (lf 8855337961075482624028) (lf 7046750245) (lf 7046750245)) (node (lf 128106595147973) (lf 9371909871923351961676) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507057873069) (lf 7969822184643240591382) (lf 132507057873069) (lf 132507057873069)) (lf 3490145)) (node (node (lf 16308953267) (lf 8265060166213724373022) (lf 16308953267) (lf 16308953267)) (node (lf 7852302357) (lf 1130504672546062372) (lf 7852302357) (lf 7852302357)) (node (lf 13724936101522781798452) (lf 9076861025044543668262) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 819744752982736926))) (node (node (node (lf 12013707411) (lf 1080969471201902627) (lf 12013707411) (lf 12013707411)) (node (lf 1007659) (lf 8265060175009817395246) (lf 1007659) (lf 1007659)) (node (lf 16980353181) (lf 1098968476816801800) (lf 16980353181) (lf 16980353181)) (lf 9408965512754617893054)) (node (node (lf 12684861589) (lf 7895918118056491204636) (lf 12684861589) (lf 12684861589)) (node (lf 1663171) (lf 8265105215404137693238) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 1044925280483049486) (lf 7047274567) (lf 7047274567)) (lf 3440955)) (node (node (lf 15772000427) (lf 9372026939125384740892) (lf 15772000427) (lf 15772000427)) (node (lf 1679437) (lf 9372081028500401651824) (lf 1679437) (lf 1679437)) (node (lf 9298240007368015970476) (lf 6789149506826970382372) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3195253)) (node (node (lf 101716973740181) (lf 8264925065921484406828) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415303) (lf 1062940781927301158) (lf 135804250415303) (lf 135804250415303)) (node (lf 13798732086116386258998) (lf 9076861034940148318264) (lf 13798732086116386258998) (lf 13798732086116386258998)) (lf 1144021518340046878)))) (node (node (node (node (lf 1597573) (lf 1008901980485607470) (lf 1597573) (lf 1597573)) (node (lf 93696104730989123407855654) (lf 9298023798844391161900) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709622509769) (lf 138005219033168) (lf 123709622509769) (lf 123709622509769)) (node (lf 16577896681) (lf 9076861052532334362712) (lf 16577896681) (lf 16577896681))) (node (node (lf 3691175955) (lf 1008918477656555596) (lf 3691175955) (lf 3691175955)) (node (lf 8389107765) (lf 9371765743541136310324) (lf 8389107765) (lf 8389107765)) (node (lf 12986944728738600517712) (lf 1044942872669356040) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3244303)) (node (node (lf 1351843) (lf 8855220867485170778140) (lf 1351843) (lf 1351843)) (node (lf 127008023060679) (lf 9371864829330008408128) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584161865) (lf 7969741118750436147220) (lf 7584161865) (lf 7584161865)) (lf 3391821)) (node (node (lf 25841409253391) (lf 7379508364282998194206) (lf 25841409253391) (lf 25841409253391)) (node (lf 129756131049668) (lf 130852286480392) (lf 129756131049668) (lf 129756131049668)) (node (lf 16040911023) (lf 972867685371740196) (lf 16040911023) (lf 16040911023)) (lf 3506559))) (node (node (node (lf 11074183301) (lf 1135006073083625524) (lf 11074183301) (lf 11074183301)) (node (lf 9076626847213796245654) (lf 9371954890327439704108) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810635) (lf 127550328258568) (lf 1810635) (lf 1810635)) (lf 2056315)) (node (node (lf 7896026205551422750854) (lf 1144031961552699459) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362592287) (lf 9298077846437966217268) (lf 4362592287) (lf 4362592287)) (node (lf 1990891) (lf 1108015258624950280) (lf 1990891) (lf 1990891)) (lf 3522847)) (node (node (lf 3691372583) (lf 8855256896282189807644) (lf 3691372583) (lf 3691372583)) (node (lf 57729796874309) (lf 8265105225299742343240) (lf 57729796874309) (lf 57729796874309)) (node (lf 9224444023324234301610) (lf 9002983966861419020308) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490135)) (node (node (lf 1581229) (lf 7896071241543333707806) (lf 1581229) (lf 1581229)) (node (lf 1513271052884082760) (lf 1062934734143586324) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 7986913395) (lf 8707691956389057855526) (lf 7986913395) (lf 7986913395)) (lf 1008892084880957468))) (node (node (node (lf 598025) (lf 1144014371850010678) (lf 598025) (lf 598025)) (node (lf 12953526455) (lf 9371765740242601426990) (lf 12953526455) (lf 12953526455)) (node (lf 6510321693) (lf 1044917583901540360) (lf 6510321693) (lf 6510321693)) (lf 1139548161054572732)) (node (node (lf 237595) (lf 1144046255204073539) (lf 237595) (lf 237595)) (node (lf 9371810785588483047582) (lf 9298023804341949300790) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15638241477) (lf 972885277557686284) (lf 15638241477) (lf 15638241477)) (lf 3424565)) (node (node (lf 3825508361) (lf 8265060165114212745244) (lf 3825508361) (lf 3825508361)) (node (lf 118760746303684) (lf 9298239989218691383372) (lf 118760746303684) (lf 118760746303684)) (node (lf 139104396091621) (lf 7969876227838769135638) (lf 139104396091621) (lf 139104396091621)) (lf 3228003)) (node (node (lf 31339638579237) (lf 8265105202209998159902) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544308436063285182484) (lf 1044925283906158628) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 16980549861) (lf 8560172056890246201400) (lf 16980549861) (lf 16980549861)) (lf 900809546275553310))) (node (node (node (lf 7748434236364146507923) (lf 1135012670153392192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548459) (lf 8265105211006091182126) (lf 1548459) (lf 1548459)) (node (lf 8523604055) (lf 91264834125832) (lf 8523604055) (lf 8523604055)) (lf 8523751521)) (node (node (lf 10551960982613777399830) (lf 9371657643955939688476) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681079912863791333380) (lf 8855446061760190873654) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798663) (lf 6051207677487115059220) (lf 7986798663) (lf 7986798663)) (lf 3375425)) (node (node (lf 1417261) (lf 7379472335485979164702) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 85222083428360) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574767) (lf 8707610890496253411364) (lf 69826572574767) (lf 69826572574767)) (lf 3309943)) (node (node (lf 103916265447573) (lf 6715425585324827770924) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061571270) (lf 1130538757541249062) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783987) (lf 972885277557784644) (lf 17114783987) (lf 17114783987)) (lf 918828892922937388)))) (node (node (node (node (lf 1597575) (lf 1144009973803499566) (lf 1597575) (lf 1597575)) (node (lf 101717107957927) (lf 8855337969871575646252) (lf 101717107957927) (lf 101717107957927)) (node (lf 123159866687688) (lf 1062977065811017832) (lf 123159866687688) (lf 123159866687688)) (lf 16577798329)) (node (node (lf 5838921751) (lf 1135019267223158860) (lf 5838921751) (lf 5838921751)) (node (lf 12953559221) (lf 8265006135112823734324) (lf 12953559221) (lf 12953559221)) (node (lf 942181) (lf 972886377069330440) (lf 942181) (lf 942181)) (lf 3522841)) (node (node (lf 1351717) (lf 7084360458003596869660) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 9371909865326282195008) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 8781478922788425629716) (lf 15638257865) (lf 15638257865)) (lf 3211601)) (node (node (lf 11142328850567594852366) (lf 9297969747952281223198) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16040681671) (lf 91262015463436) (lf 16040681671) (lf 16040681671)) (node (lf 62129856946281) (lf 1098968476817162276) (lf 62129856946281) (lf 62129856946281)) (lf 774704902311346204))) (node (node (node (lf 1006706695) (lf 864791194952532022) (lf 1006706695) (lf 1006706695)) (node (lf 35737953558581) (lf 7084360467899201519662) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827019) (lf 891794094777597960) (lf 1827019) (lf 1827019)) (lf 2089211)) (node (node (lf 3825393673) (lf 1080987063388209219) (lf 3825393673) (lf 3825393673)) (node (lf 8523341879) (lf 9371909858729212428340) (lf 8523341879) (lf 8523341879)) (node (lf 1990819) (lf 747680004065902604) (lf 1990819) (lf 1990819)) (lf 3375405)) (node (node (lf 127005875298439) (lf 7527136358968959959068) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729259970569) (lf 8855446071655795523656) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930605) (lf 9076536757075279380502) (lf 68727060930605) (lf 68727060930605)) (lf 3440987)) (node (node (lf 1466419) (lf 9371810767442782191646) (lf 1466419) (lf 1466419)) (node (lf 712787) (lf 882790749182656534) (lf 712787) (lf 712787)) (node (lf 16577880275) (lf 972868784883367974) (lf 16577880275) (lf 16577880275)) (lf 1134996726765027356))) (node (node (node (lf 24740957888517) (lf 918839882200670272) (lf 24740957888517) (lf 24740957888517)) (node (lf 499763) (lf 8265006131814288850990) (lf 499763) (lf 499763)) (node (lf 8389369933) (lf 828752495148040200) (lf 8389369933) (lf 8389369933)) (lf 8523800687)) (node (node (lf 1269907) (lf 1144052856904466556) (lf 1269907) (lf 1269907)) (node (lf 1581245) (lf 8855337975369133785142) (lf 1581245) (lf 1581245)) (node (lf 15906676901) (lf 134148203872268) (lf 15906676901) (lf 15906676901)) (lf 3359031)) (node (node (lf 1333122668064718884) (lf 8265105201110486532124) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 127557845983428) (lf 9298167937122211463254) (lf 127557845983428) (lf 127557845983428)) (node (lf 139104396091565) (lf 972859988790345750) (lf 139104396091565) (lf 139104396091565)) (lf 3211625)) (node (node (lf 64324987412501) (lf 8855446048566051340318) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426915254343) (lf 1130504672680280102) (lf 65426915254343) (lf 65426915254343)) (node (lf 1135041812513980596) (lf 972878680488017976) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 1008893184392585246))) (node (node (node (lf 237589) (lf 1144019866924638272) (lf 237589) (lf 237589)) (node (lf 1564827) (lf 8855446057362144362542) (lf 1564827) (lf 1564827)) (node (lf 1843423) (lf 1071947978161569800) (lf 1843423) (lf 1843423)) (lf 8389533761)) (node (node (lf 12953313437) (lf 7084324429206577840156) (lf 12953313437) (lf 12953313437)) (node (lf 1026932878649893058) (lf 9372026953419035902006) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16577798375) (lf 675621313334919188) (lf 16577798375) (lf 16577798375)) (lf 3506497)) (node (node (lf 11068532865973856059428) (lf 9297933719155262193694) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 59928820162573) (lf 137999849668616) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203907735787) (lf 7305739405685070168100) (lf 140203907735787) (lf 140203907735787)) (lf 3375485)) (node (node (lf 103915996881045) (lf 8855247897879028072492) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061472918) (lf 1062950677531951160) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783959) (lf 8707836088069808390212) (lf 17114783959) (lf 17114783959)) (lf 1008913530458210348)))) (node (node (node (node (lf 1597587) (lf 878307492533633076) (lf 1597587) (lf 1597587)) (node (lf 135802102669479) (lf 8855355984270085161004) (lf 135802102669479) (lf 135802102669479)) (node (lf 778323) (lf 1130538762238869612) (lf 778323) (lf 778323)) (lf 16443449529)) (node (node (lf 100615985488007) (lf 1144026468625399884) (lf 100615985488007) (lf 100615985488007)) (node (lf 16980091061) (lf 7527172400960118521908) (lf 16980091061) (lf 16980091061)) (node (lf 1925349) (lf 127550328799240) (lf 1925349) (lf 1925349)) (lf 3473693)) (node (node (lf 125906229502117) (lf 8264952078723155656732) (lf 125906229502117) (lf 125906229502117)) (node (lf 40136939708425) (lf 9298239982621621616704) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080992019110461640) (lf 882786896194338836) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3391829)) (node (node (lf 16040452263) (lf 7527091324072197799966) (lf 16040452263) (lf 16040452263)) (node (lf 15973728458) (lf 828747553519894548) (lf 15973728458) (lf 15973728458)) (node (lf 62129722695761) (lf 9002983975657512042532) (lf 62129722695761) (lf 62129722695761)) (lf 864780749122306076))) (node (node (node (lf 1543626759) (lf 963877534855512118) (lf 1543626759) (lf 1543626759)) (node (lf 4362543159) (lf 9297969756748374245422) (lf 4362543159) (lf 4362543159)) (node (lf 1728667) (lf 1062930883167813640) (lf 1728667) (lf 1728667)) (lf 8389566573)) (node (node (lf 5972860937) (lf 1135030264486920288) (lf 5972860937) (lf 5972860937)) (node (lf 12953575607) (lf 9298239976024551850036) (lf 12953575607) (lf 12953575607)) (node (lf 7852597349) (lf 90165322481676) (lf 7852597349) (lf 7852597349)) (lf 3506477)) (node (node (lf 1035927981061849222) (lf 9298023790048298139676) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57730333745161) (lf 9372026963314640552008) (lf 57730333745161) (lf 57730333745161)) (node (lf 110016824881924623630630956) (lf 7969741119849947774998) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3375457)) (node (node (lf 92487031301390908245950482) (lf 8855337962174994251806) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1089988771729391762) (lf 747687700647411739) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2007157) (lf 8560262118987189125158) (lf 2007157) (lf 2007157)) (lf 1144021518205829148))) (node (node (node (lf 1215997189164187654) (lf 1008911876090232867) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 516139) (lf 8265042160611307880494) (lf 516139) (lf 516139)) (node (lf 16980386013) (lf 972867685371379720) (lf 16980386013) (lf 16980386013)) (lf 1148555360443678942)) (node (node (lf 10478164980977407000588) (lf 6715326497336932417564) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 614467) (lf 8265060179407863906358) (lf 614467) (lf 614467)) (node (lf 9003074085041038983332) (lf 828743699054886926) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3506487)) (node (node (lf 3154468875) (lf 8855446047466539712540) (lf 3154468875) (lf 3154468875)) (node (lf 1679563) (lf 9372081014206750490710) (lf 1679563) (lf 1679563)) (node (lf 139104127393965) (lf 8560262110191096102934) (lf 139104127393965) (lf 139104127393965)) (lf 3244399)) (node (node (lf 93091568025198314593337380) (lf 9372026940224896368670) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103366625961301253300994070) (lf 137999850012710) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69826975031351) (lf 8707836081472738623544) (lf 69826975031351) (lf 69826975031351)) (lf 1134996726899245086))) (node (node (node (lf 99516339626117) (lf 963880282359513160) (lf 99516339626117) (lf 99516339626117)) (node (lf 9224227824150015983770) (lf 9372026949020989390894) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14967038111) (lf 101160438923272) (lf 14967038111) (lf 14967038111)) (lf 3195139)) (node (node (lf 1581213) (lf 8264916049926136627228) (lf 1581213) (lf 1581213)) (node (lf 1026932878448541828) (lf 8265042170506912530496) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911047) (lf 6125057704176870785044) (lf 16040911047) (lf 16040911047)) (lf 3227973)) (node (node (lf 11068532865973856010252) (lf 7527055295275178770462) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100344237589254090412032012) (lf 108862053597192) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17114734831) (lf 8707691955289546227748) (lf 17114734831) (lf 17114734831)) (lf 3473789)) (node (node (lf 9002839869819446395028) (lf 8264961094718503436332) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973401673) (lf 1130531062973005892) (lf 5973401673) (lf 5973401673)) (node (lf 16577650871) (lf 1044943972181082182) (lf 16577650871) (lf 16577650871)) (lf 1144008871808360492))))) (node (node (node (node (node (lf 1138821) (lf 878307492130979886) (lf 1138821) (lf 1138821)) (node (lf 65424767508531) (lf 7896071249239915102252) (lf 65424767508531) (lf 65424767508531)) (node (lf 794713) (lf 138004547862608) (lf 794713) (lf 794713)) (node (lf 140204310192311) (lf 1098997064119550032) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 98966516703364) (lf 1144024264971190339) (lf 98966516703364) (lf 98966516703364)) (node (lf 8389140541) (lf 8264961099116549947444) (lf 8389140541) (lf 8389140541)) (node (lf 6510338137) (lf 891820483057057800) (lf 6510338137) (lf 6510338137)) (lf 3514795)) (node (node (lf 319523) (lf 6715398554930970476572) (lf 319523) (lf 319523)) (node (lf 14430052551) (lf 8265060184905422045248) (lf 14430052551) (lf 14430052551)) (node (lf 9076870068535266164902) (lf 8707601874500905631764) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342663)) (node (node (lf 15906349229) (lf 9371729702649489375262) (lf 15906349229) (lf 15906349229)) (node (lf 130306960629957) (lf 138004279394312) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943791) (lf 9002893903664964468772) (lf 16040943791) (lf 16040943791)) (lf 3408255))) (node (node (node (lf 4630585349) (lf 1008905279020490804) (lf 4630585349) (lf 4630585349)) (node (lf 7010591510958326464662) (lf 9371909854331165917228) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608356753915930) (lf 129749619933192) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1108019664322756792)) (node (node (lf 963870386419851410) (lf 1135024764781297750) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564735) (lf 9371846808334429126708) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 1062977062656868360) (lf 1990887) (lf 1990887)) (lf 3440927)) (node (node (lf 1026919682161262724) (lf 7527091322972686172188) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933166964745) (lf 8855355999663247949896) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726059) (lf 972858889278717972) (lf 15906726059) (lf 15906726059)) (lf 3359063)) (node (node (lf 16174669997) (lf 9371765731446508404766) (lf 16174669997) (lf 16174669997)) (node (lf 62128917192781) (lf 972858891627593748) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194345) (lf 828753596270444582) (lf 16175194345) (lf 16175194345)) (lf 963859940924637212))) (node (node (node (lf 13356032135) (lf 1080963973643788342) (lf 13356032135) (lf 13356032135)) (node (lf 532537) (lf 8264961095818015064110) (lf 532537) (lf 532537)) (node (lf 794717) (lf 891795194289242120) (lf 794717) (lf 794717)) (lf 139104664527037)) (node (node (lf 1261056277933637652) (lf 1135039055815114819) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 12819226783) (lf 7896071254737473241142) (lf 12819226783) (lf 12819226783)) (node (lf 6778560549) (lf 1062940778772611084) (lf 6778560549) (lf 6778560549)) (lf 3277107)) (node (node (lf 3825524745) (lf 9298059818845317169180) (lf 3825524745) (lf 3825524745)) (node (lf 128107668906183) (lf 8855446073854818779212) (lf 128107668906183) (lf 128107668906183)) (node (lf 139104127639757) (lf 8560117995003019984918) (lf 139104127639757) (lf 139104127639757)) (lf 3514795)) (node (node (lf 16308920467) (lf 8855355976573503766558) (lf 16308920467) (lf 16308920467)) (node (lf 12544308438262711205956) (lf 90170356006948) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 16980549875) (lf 7305793459875714990136) (lf 16980549875) (lf 16980549875)) (lf 819741998096760862))) (node (node (node (lf 14161191059) (lf 1080969474624847936) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558540946620442) (lf 8855355985369596788782) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510338135) (lf 1107975676205760520) (lf 6510338135) (lf 6510338135)) (lf 8523849841)) (node (node (lf 990895282651873428) (lf 8264852999531353325596) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1728707) (lf 8855401025763917086774) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 1062939679260966926) (lf 7047274535) (lf 7047274535)) (lf 3473723)) (node (node (lf 11745452171) (lf 9372080982320913285148) (lf 11745452171) (lf 11745452171)) (node (lf 44535388921925) (lf 16844980251) (lf 44535388921925) (lf 44535388921925)) (node (lf 9298226494919463764140) (lf 747687703466000420) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3162487)) (node (node (lf 99517816152213) (lf 8855220876281263800364) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441649815) (lf 1130533259983028262) (lf 119311441649815) (lf 119311441649815)) (node (lf 13798700558169410289718) (lf 891820483728162884) (lf 13798700558169410289718) (lf 13798700558169410289718)) (lf 864785697394393132)))) (node (node (node (node (lf 1138823) (lf 1008913530592428078) (lf 1138823) (lf 1138823)) (node (lf 93696104730989123407855638) (lf 9371810775139363586092) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272279) (lf 1044953871208480856) (lf 15101272279) (lf 15101272279)) (node (lf 16577896665) (lf 9076861061328427384936) (lf 16577896665) (lf 16577896665))) (node (node (lf 3691241495) (lf 1008918473160097859) (lf 3691241495) (lf 3691241495)) (node (lf 4094009373) (lf 7379562419573154644020) (lf 4094009373) (lf 4094009373)) (node (lf 15101305049) (lf 1062957271447273480) (lf 15101305049) (lf 15101305049)) (lf 3408153)) (node (node (lf 1368227) (lf 9297942725255005323292) (lf 1368227) (lf 1368227)) (node (lf 15503909063) (lf 8265105220901695832128) (lf 15503909063) (lf 15503909063)) (node (lf 13282160193960349040712) (lf 8560036929110215540756) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3440973)) (node (node (lf 61026049777679) (lf 7527082316872943042590) (lf 61026049777679) (lf 61026049777679)) (node (lf 129757137707210) (lf 138004682096648) (lf 129757137707210) (lf 129757137707210)) (node (lf 17114718383) (lf 1044925280483409956) (lf 17114718383) (lf 17114718383)) (lf 3309953))) (node (node (node (lf 13221666949) (lf 1144013272338382900) (lf 13221666949) (lf 13221666949)) (node (lf 9076653869361651826838) (lf 9298239971626505338924) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056413) (lf 738671705165299720) (lf 2056413) (lf 2056413)) (lf 1024123)) (node (node (lf 1543675913) (lf 1144031966183538774) (lf 1543675913) (lf 1543675913)) (node (lf 8523358271) (lf 9371864822732938641460) (lf 8523358271) (lf 8523358271)) (node (lf 1925315) (lf 1099009158747635720) (lf 1925315) (lf 1925315)) (lf 3408169)) (node (node (lf 6912598055) (lf 9297978754052024352796) (lf 6912598055) (lf 6912598055)) (node (lf 44535120437257) (lf 8855401035659521736776) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941613) (lf 9076861015148939018260) (lf 1941613) (lf 1941613)) (lf 3539287)) (node (node (lf 1974445) (lf 8265006123018195828766) (lf 1974445) (lf 1974445)) (node (lf 1513271053890756684) (lf 1071941933398343700) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 16577896691) (lf 8781478932684030279718) (lf 16577896691) (lf 16577896691)) (lf 1008913529384468508))) (node (node (node (lf 1006739467) (lf 900825489529700416) (lf 1006739467) (lf 1006739467)) (node (lf 12953526453) (lf 7379562416274619760686) (lf 12953526453) (lf 12953526453)) (node (lf 761933) (lf 1062931982679457800) (lf 761933) (lf 761933)) (lf 1139548160517701820)) (node (node (lf 253979) (lf 1144046259834699888) (lf 253979) (lf 253979)) (node (lf 1581121) (lf 9371810780636921724982) (lf 1581121) (lf 1581121)) (node (lf 15638241445) (lf 118753162035212) (lf 15638241445) (lf 15638241445)) (lf 3473717)) (node (node (lf 7046897701) (lf 8855355975473992138780) (lf 7046897701) (lf 7046897701)) (node (lf 127556839325892) (lf 9372026965513663807564) (lf 127556839325892) (lf 127556839325892)) (node (lf 132507057823949) (lf 8707745990788493377558) (lf 132507057823949) (lf 132507057823949)) (lf 3260771)) (node (node (lf 31339638579221) (lf 8855401012569777553438) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544308438262308438036) (lf 1062939682415673380) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 16980549813) (lf 8707746009480191049784) (lf 16980549813) (lf 16980549813)) (lf 900806791725080606))) (node (node (node (lf 1220629) (lf 1135012667535679552) (lf 1220629) (lf 1220629)) (node (lf 1548443) (lf 8855401021365870575662) (lf 1548443) (lf 1548443)) (node (lf 6376054815) (lf 972868784883023880) (lf 6376054815) (lf 6376054815)) (lf 8523751489)) (node (node (lf 10551960982613777399822) (lf 6420241642551826022428) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125907840344261) (lf 9298167919530025418806) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986798631) (lf 6124994653782087483412) (lf 7986798631) (lf 7986798631)) (lf 3408193)) (node (node (lf 24741897609229) (lf 7895981169550786134046) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162629) (lf 85222217662472) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438291503) (lf 8781397866791225835556) (lf 69826438291503) (lf 69826438291503)) (lf 3449251)) (node (node (lf 101716973625493) (lf 7084360466799689891884) (lf 101716973625493) (lf 101716973625493)) (node (lf 8191327264458147414166) (lf 138001057972280) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880279) (lf 1044942872669454404) (lf 16577880279) (lf 16577880279)) (lf 963864884029186092)))) (node (node (node (node (lf 1204363) (lf 819754099167117364) (lf 1204363) (lf 1204363)) (node (lf 101717107957911) (lf 9298059827641410191404) (lf 101717107957911) (lf 101717107957911)) (node (lf 761939) (lf 1130533264412213352) (lf 761939) (lf 761939)) (lf 16577667257)) (node (node (lf 47832447049751) (lf 1135019264605519939) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980123837) (lf 8855301945472603127860) (lf 16980123837) (lf 16980123837)) (node (lf 942183) (lf 1044943972181000200) (lf 942183) (lf 942183)) (lf 3375389)) (node (node (lf 3557138469) (lf 7379508363183486566428) (lf 3557138469) (lf 3557138469)) (node (lf 44535120453701) (lf 8855446067257749012544) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175145189) (lf 9002839851673342902292) (lf 16175145189) (lf 16175145189)) (lf 3244369)) (node (node (lf 11745452199) (lf 9371756724247253647390) (lf 11745452199) (lf 11745452199)) (node (lf 130856783528134) (lf 16844980236) (lf 130856783528134) (lf 130856783528134)) (node (lf 7584211053) (lf 1107975676206120996) (lf 7584211053) (lf 7584211053)) (lf 810737553593761820))) (node (node (node (lf 1543577607) (lf 864791188510081078) (lf 1543577607) (lf 1543577607)) (node (lf 3825655861) (lf 7527082325669036064814) (lf 3825655861) (lf 3825655861)) (node (lf 2056415) (lf 81369229328392) (lf 2056415) (lf 2056415)) (lf 2056435)) (node (node (lf 5972877321) (lf 1080987068958376032) (lf 5972877321) (lf 5972877321)) (node (lf 4228243487) (lf 8855446060660679245876) (lf 4228243487) (lf 4228243487)) (node (lf 8929278100447367282850) (lf 972859988789870604) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391789)) (node (node (lf 819750800901554310) (lf 7896071240443822080028) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57730333810761) (lf 9298167929425630068808) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129722466349) (lf 6789149499130388987926) (lf 62129722466349) (lf 62129722466349)) (lf 3490139)) (node (node (lf 3691421747) (lf 7527172388865490616350) (lf 3691421747) (lf 3691421747)) (node (lf 16309215443) (lf 972862741730230294) (lf 16309215443) (lf 16309215443)) (node (lf 16577880243) (lf 1044926379995037734) (lf 16577880243) (lf 16577880243)) (lf 1134992876326379548))) (node (node (node (lf 42334217805837) (lf 918841539252813888) (lf 42334217805837) (lf 42334217805837)) (node (lf 499755) (lf 8855301942174068244526) (lf 499755) (lf 499755)) (node (lf 6241755165) (lf 882795691481792520) (lf 6241755165) (lf 6241755165)) (lf 69826975227999)) (node (node (lf 1269899) (lf 6346391615862070296604) (lf 1269899) (lf 1269899)) (node (lf 1581241) (lf 9298059833138968330294) (lf 1581241) (lf 1581241)) (node (lf 16443547845) (lf 1044953867785797644) (lf 16443547845) (lf 16443547845)) (lf 3408183)) (node (node (lf 1333122668064702472) (lf 8855401011470265925660) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 1663051) (lf 9371954913417183887446) (lf 1663051) (lf 1663051)) (node (lf 139104127590605) (lf 1044917583902015510) (lf 139104127590605) (lf 139104127590605)) (lf 3228009)) (node (node (lf 31339638464533) (lf 9298167906335885885470) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254295) (lf 882796790993436699) (lf 65426915254295) (lf 65426915254295)) (node (lf 2023543) (lf 1044936275599687736) (lf 2023543) (lf 2023543)) (lf 1008913529518686238))) (node (node (node (lf 434197) (lf 1144021520621748288) (lf 434197) (lf 434197)) (node (lf 1466539) (lf 9298167915131978907694) (lf 1466539) (lf 1466539)) (node (lf 17114603743) (lf 1098969576328445960) (lf 17114603743) (lf 17114603743)) (lf 8389402689)) (node (node (lf 15100797085) (lf 7379472334386467536924) (lf 15100797085) (lf 15100797085)) (node (lf 918844288368394372) (lf 9372080996614564446262) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638257863) (lf 7969669061156398088212) (lf 15638257863) (lf 15638257863)) (lf 3522881)) (node (node (lf 11068532857727317475340) (lf 9371720695450234617886) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 59929625468997) (lf 101165472088072) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194347) (lf 828752496758816804) (lf 16175194347) (lf 16175194347)) (lf 3391869)) (node (node (lf 6936804533563976614036) (lf 9297969755648862617644) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798001593970114710) (lf 1071957876786708536) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783927) (lf 9002983993249698086980) (lf 17114783927) (lf 17114783927)) (lf 1080958479508570156)))) (node (node (node (node (lf 7158066364012550996100) (lf 900818892459933748) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100617327796375) (lf 9371864818334892130348) (lf 100617327796375) (lf 100617327796375)) (node (lf 778315) (lf 1099009161364930670) (lf 778315) (lf 778315)) (lf 15638143161)) (node (node (lf 118208171532423) (lf 1008923970718318659) (lf 118208171532423) (lf 118208171532423)) (node (lf 12684992669) (lf 7896107282434980642868) (lf 12684992669) (lf 12684992669)) (node (lf 1990885) (lf 129749620490248) (lf 1990885) (lf 1990885)) (lf 3490077)) (node (node (lf 125905692565637) (lf 8855247889082935050268) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852103) (lf 9372026958916594040896) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925227) (lf 7969876226739257507860) (lf 1925227) (lf 1925227)) (lf 3424597)) (node (node (lf 16040583343) (lf 7896026205547059920926) (lf 16040583343) (lf 16040583343)) (node (lf 15973728454) (lf 882786895388696596) (lf 15973728454) (lf 15973728454)) (node (lf 7584194641) (lf 8707908128071660404772) (lf 7584194641) (lf 7584194641)) (lf 864776894858919964))) (node (node (node (lf 4764852231) (lf 1008906383028650038) (lf 4764852231) (lf 4764852231)) (node (lf 466999) (lf 9371756733043346669614) (lf 466999) (lf 466999)) (node (lf 2056395) (lf 1098959680723648520) (lf 2056395) (lf 2056395)) (lf 8389501021)) (node (node (lf 5973155861) (lf 1144037461594194016) (lf 5973155861) (lf 5973155861)) (node (lf 17114341567) (lf 9372026952319524274228) (lf 17114341567) (lf 17114341567)) (node (lf 7047258181) (lf 1044925280483049484) (lf 7047258181) (lf 7047258181)) (lf 3359023)) (node (node (lf 8486322024707295297670) (lf 9371810766343270563868) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99135164195684672269221896) (lf 9372081006510169096264) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 110016382146554406048989228) (lf 8707610882799672016918) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3408225)) (node (node (lf 12282405043) (lf 9298059819944828796958) (lf 12282405043) (lf 12282405043)) (node (lf 7852466245) (lf 747687708499165220) (lf 7852466245) (lf 7852466245)) (node (lf 7852679221) (lf 8707908129171172032550) (lf 7852679221) (lf 7852679221)) (lf 774706001822973982))) (node (node (node (lf 1215997190170861574) (lf 1008911880586788928) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1007679) (lf 8855337970971087274030) (lf 1007679) (lf 1007679)) (node (lf 15101304989) (lf 1044925280483049480) (lf 15101304989) (lf 15101304989)) (lf 1148555360443678910)) (node (node (lf 10478164998020038606868) (lf 7084261378811794538524) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 680003) (lf 8855355989767643299894) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 972859988789870606) (lf 1892455) (lf 1892455)) (lf 3522871)) (node (node (lf 7181033515) (lf 9298167905236374257692) (lf 7181033515) (lf 7181033515)) (node (lf 15772262603) (lf 9298240000213807661152) (lf 15772262603) (lf 15772262603)) (node (lf 9298240007368016167116) (lf 8707836062781040951318) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3285391)) (node (node (lf 93091568025198314593337364) (lf 9372080983420424912926) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151126) (lf 972868789379727398) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 65427854778423) (lf 9002983986652628320312) (lf 65427854778423) (lf 65427854778423)) (lf 1134993975838007326))) (node (node (node (lf 810733704834072708) (lf 1008916274136809539) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1548349) (lf 9372080992216517935150) (lf 1548349) (lf 1548349)) (node (lf 2089183) (lf 972878680487821320) (lf 2089183) (lf 2089183)) (lf 3227907)) (node (node (lf 1843357) (lf 8855211860285916020764) (lf 1843357) (lf 1843357)) (node (lf 1630279) (lf 8855337980866691924032) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 6789140490831622602772) (lf 16040911015) (lf 16040911015)) (lf 3162439)) (node (node (lf 11611234469) (lf 7895990176750040891422) (lf 11611234469) (lf 11611234469)) (node (lf 100344827885064449117683724) (lf 138001997414408) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 140203907735727) (lf 9002839860469435924516) (lf 140203907735727) (lf 140203907735727)) (lf 3506557)) (node (node (lf 9002857884217955877012) (lf 8855256905078282829868) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 729175) (lf 1071964473856475204) (lf 729175) (lf 729175)) (node (lf 140204310421719) (lf 8560262136579375169606) (lf 140204310421719) (lf 140204310421719)) (lf 1144021519279570988))))) (node (node (node (node (node (lf 1204357) (lf 963865983540813870) (lf 1204357) (lf 1204357)) (node (lf 65424633159703) (lf 8265006130714777223212) (lf 65424633159703) (lf 65424633159703)) (node (lf 729161) (lf 138004682096720) (lf 729161) (lf 729161)) (node (lf 135805189939383) (lf 1062977062656868432) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1237015) (lf 1144024269602144328) (lf 1237015) (lf 1237015)) (node (lf 4094074925) (lf 8855256909476329340980) (lf 4094074925) (lf 4094074925)) (node (lf 6510338129) (lf 107757508788232) (lf 6510338129) (lf 6510338129)) (lf 3547567)) (node (node (lf 352291) (lf 7084333436405832597532) (lf 352291) (lf 352291)) (node (lf 15503794375) (lf 8855355995265201438784) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 8781388850795878055956) (lf 1908841) (lf 1908841)) (lf 3408201)) (node (node (lf 1062952877763674276) (lf 6715425577628246376478) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062970472097464516) (lf 129752774836232) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17114718439) (lf 891802891542118436) (lf 17114718439) (lf 17114718439)) (lf 3441023))) (node (node (node (lf 4630618117) (lf 1008913530995081268) (lf 4630618117) (lf 4630618117)) (node (lf 9076653869361651925158) (lf 8855446056262632734764) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827037) (lf 90162369511432) (lf 1827037) (lf 1827037)) (lf 135255501242552)) (node (node (lf 963870385950048390) (lf 1135024762163740739) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362592311) (lf 8265060178308352278580) (lf 4362592311) (lf 4362592311)) (node (lf 1892547) (lf 1099005860212703240) (lf 1892547) (lf 1892547)) (lf 3473695)) (node (node (lf 8412526040113556504708) (lf 7896026204447548293148) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259986953) (lf 9298077857433082495048) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943819) (lf 1044916484390387732) (lf 16040943819) (lf 16040943819)) (lf 3408215)) (node (node (lf 1581231) (lf 7379562407478526738462) (lf 1581231) (lf 1581231)) (node (lf 62128917192777) (lf 1130522263658627092) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175177961) (lf 7969822193439333613606) (lf 16175177961) (lf 16175177961)) (lf 963856087936163868))) (node (node (node (lf 108862792450183) (lf 1135007172595253302) (lf 108862792450183) (lf 108862792450183)) (node (lf 106115288719541) (lf 8855256906177794457646) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321741) (lf 82468740972552) (lf 6510321741) (lf 6510321741)) (lf 1139548161054703836)) (node (node (lf 1261056277933637640) (lf 1135039060579942512) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 17114325167) (lf 8265006136212335362102) (lf 17114325167) (lf 17114325167)) (node (lf 15906709733) (lf 1062950674377408524) (lf 15906709733) (lf 15906709733)) (lf 3375413)) (node (node (lf 7046897703) (lf 9371846795140289593372) (lf 7046897703) (lf 7046897703)) (node (lf 128107668906181) (lf 9298167931624653324364) (lf 128107668906181) (lf 128107668906181)) (node (lf 139104127639725) (lf 8707691947592964833302) (lf 139104127639725) (lf 139104127639725)) (lf 3539297)) (node (node (lf 8929043885775664726162) (lf 9298077834343338311710) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12544200349672228290580) (lf 137999715794980) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 16443662517) (lf 882806687403638840) (lf 16443662517) (lf 16443662517)) (lf 864780749256523806))) (node (node (node (lf 12013723795) (lf 1080969471201927232) (lf 12013723795) (lf 12013723795)) (node (lf 1564861) (lf 9298077843139431333934) (lf 1564861) (lf 1564861)) (node (lf 8523620447) (lf 828753594659684360) (lf 8523620447) (lf 8523620447)) (lf 8523849825)) (node (node (lf 1302559) (lf 8855148809891132719132) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 9298122883533751631926) (lf 1613893) (lf 1613893)) (node (lf 7986864231) (lf 1044936275599491086) (lf 7986864231) (lf 7986864231)) (lf 3506491)) (node (node (lf 15772016811) (lf 6641602572536254922782) (lf 15772016811) (lf 15772016811)) (node (lf 44535388921869) (lf 16844423176) (lf 44535388921869) (lf 44535388921869)) (node (lf 9298240007367613317292) (lf 7969741127546529169444) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3211639)) (node (node (lf 134702322573461) (lf 9297942734051098345516) (lf 134702322573461) (lf 134702322573461)) (node (lf 118211661586583) (lf 1071947981182058534) (lf 118211661586583) (lf 118211661586583)) (node (lf 13798732086115580952630) (lf 7969885260326791331908) (lf 13798732086115580952630) (lf 13798732086115580952630)) (lf 864785690951942188)))) (node (node (node (node (lf 1204359) (lf 1080959579020197934) (lf 1204359) (lf 1204359)) (node (lf 93696104703966975552176150) (lf 7896107278036934131756) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564384969) (lf 1062968269717995608) (lf 14564384969) (lf 14564384969)) (node (lf 16577896633) (lf 9076870070726705397868) (lf 16577896633) (lf 16577896633))) (node (node (lf 5838725143) (lf 1008918479804039244) (lf 5838725143) (lf 5838725143)) (node (lf 8389107757) (lf 7527136372163099492404) (lf 8389107757) (lf 8389107757)) (node (lf 123709958095064) (lf 1098986069003108360) (lf 123709958095064) (lf 123709958095064)) (lf 3424537)) (node (node (lf 1400995) (lf 9371729701549977747484) (lf 1400995) (lf 1400995)) (node (lf 14430036103) (lf 8855401031261475225664) (lf 14430036103) (lf 14430036103)) (node (lf 16175145191) (lf 828743700665794580) (lf 16175145191) (lf 16175145191)) (lf 3457357)) (node (node (lf 11142112669538808283150) (lf 8264952079822667284510) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1062970472097464516) (lf 134150821412872) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9372026984762366017710) (lf 1062939679261327396) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 734173611149213724))) (node (node (node (lf 13221798021) (lf 1144013269854871604) (lf 13221798021) (lf 13221798021)) (node (lf 9076653868811560468630) (lf 9372026947921477763116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810587) (lf 747678904554258440) (lf 1810587) (lf 1810587)) (lf 1040507)) (node (node (lf 3825393685) (lf 1080987063388209187) (lf 3825393685) (lf 3825393685)) (node (lf 4228309039) (lf 8855401024664405458996) (lf 4228309039) (lf 4228309039)) (node (lf 1925283) (lf 675621309442588684) (lf 1925283) (lf 1925283)) (lf 3424553)) (node (node (lf 100617059360903) (lf 9371765730346996776988) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333745221) (lf 9298122893429356281928) (lf 57730333745221) (lf 57730333745221)) (node (lf 68726792478765) (lf 6789140491931134230550) (lf 68726792478765) (lf 68726792478765)) (lf 3359067)) (node (node (lf 1974465) (lf 8855301933377975222302) (lf 1974465) (lf 1974465)) (node (lf 1513271053890756680) (lf 747680004065943574) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16443662547) (lf 9076626837863919976486) (lf 16443662547) (lf 16443662547)) (lf 1080953531236483100))) (node (node (node (lf 111062084173963) (lf 900825483422752832) (lf 111062084173963) (lf 111062084173963)) (node (lf 105565532897460) (lf 7527136368864564609070) (lf 105565532897460) (lf 105565532897460)) (node (lf 1024093) (lf 1107967979624251400) (lf 1024093) (lf 1024093)) (lf 9335178535360133824700)) (node (node (lf 1286299) (lf 1144052854756982908) (lf 1286299) (lf 1286299)) (node (lf 1441187619047702584) (lf 7896107283534492270646) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443613413) (lf 127550328799244) (lf 16443613413) (lf 16443613413)) (lf 3506485)) (node (node (lf 7046733833) (lf 9298077833243826683932) (lf 7046733833) (lf 7046733833)) (node (lf 1044953874296258756) (lf 9372081008709192351820) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132507057823917) (lf 7969885235038023893014) (lf 132507057823917) (lf 132507057823917)) (lf 3309923)) (node (node (lf 64325255864371) (lf 9298122870339612098590) (lf 64325255864371) (lf 64325255864371)) (node (lf 12544308438262711091220) (lf 1071946881670430756) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 16443547829) (lf 9002893914660080746552) (lf 16443547829) (lf 16443547829)) (lf 918821190502998046))) (node (node (node (lf 172051) (lf 1135014321366990912) (lf 172051) (lf 172051)) (node (lf 1564851) (lf 9298122879135705120814) (lf 1564851) (lf 1564851)) (node (lf 8523603999) (lf 1044926379994693640) (lf 8523603999) (lf 8523603999)) (lf 8523620417)) (node (node (lf 999903581552459926) (lf 6641602571436743295004) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 112713432342661) (lf 9371954895824997842998) (lf 112713432342661) (lf 112713432342661)) (node (lf 6912794663) (lf 6789077440436839301140) (lf 6912794663) (lf 6912794663)) (lf 3440961)) (node (node (lf 59926403915789) (lf 8264916051025648255006) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388872717) (lf 90170355646472) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503521126143666995246) (lf 9002758795676143108132) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3187075)) (node (node (lf 134702591025317) (lf 7527082324569524437036) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571222) (lf 972878684984377400) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880247) (lf 1062957271447371844) (lf 16577880247) (lf 16577880247)) (lf 1008900885470511148)))) (node (node (node (node (lf 1597579) (lf 864790095440904244) (lf 1597579) (lf 1597579)) (node (lf 105015777091751) (lf 9371846803936382615596) (lf 105015777091751) (lf 105015777091751)) (node (lf 761931) (lf 1130534364192292972) (lf 761931) (lf 761931)) (lf 16443580633)) (node (node (lf 100615985488019) (lf 1144026466477916236) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685058221) (lf 9298023803242437673012) (lf 12685058221) (lf 12685058221)) (node (lf 106994141370981130044981282) (lf 1098987168514752520) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391773)) (node (node (lf 6778363941) (lf 7527082315773431414812) (lf 6778363941) (lf 6778363941)) (node (lf 48933166964805) (lf 9298167925027583557696) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241481) (lf 9076626827968315326484) (lf 15638241481) (lf 15638241481)) (lf 3293521)) (node (node (lf 16040452267) (lf 7084369466302363254814) (lf 16040452267) (lf 16040452267)) (node (lf 14899822790) (lf 698140415546802196) (lf 14899822790) (lf 14899822790)) (node (lf 7584211025) (lf 8560262117887677497380) (lf 7584211025) (lf 7584211025)) (lf 810733699330375708))) (node (node (node (lf 2617319431) (lf 918834384642531382) (lf 2617319431) (lf 2617319431)) (node (lf 3825655861) (lf 8264952088618760306734) (lf 3825655861) (lf 3825655861)) (node (lf 1826971) (lf 972858889278226440) (lf 1826971) (lf 1826971)) (lf 2056427)) (node (node (lf 5973155863) (lf 1135030262339436640) (lf 5973155863) (lf 5973155863)) (node (lf 8523341871) (lf 9298167918430513791028) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 747687700647411724) (lf 1876069) (lf 1876069)) (lf 3440941)) (node (node (lf 1035927981531652258) (lf 8265006121918684200988) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 48933703852041) (lf 9371954905720602493000) (lf 48933703852041) (lf 48933703852041)) (node (lf 68726792429613) (lf 7231871356900223533078) (lf 68726792429613) (lf 68726792429613)) (lf 3539291)) (node (node (lf 3557187603) (lf 7896107270340352737310) (lf 3557187603) (lf 3557187603)) (node (lf 14430134419) (lf 972859991139221526) (lf 14430134419) (lf 14430134419)) (node (lf 16309182643) (lf 1062940778772955174) (lf 16309182643) (lf 16309182643)) (lf 1144003926019784732))) (node (node (node (lf 9887652997285959254020) (lf 963875884313002048) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1007677) (lf 9298023799943902789678) (lf 1007677) (lf 1007677)) (node (lf 8389369885) (lf 891802890870751240) (lf 8389369885) (lf 8389369885)) (lf 69826975227967)) (node (node (lf 1286173) (lf 6420178592157042720796) (lf 1286173) (lf 1286173)) (node (lf 565315) (lf 9371846809433940754486) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 1062968266563715084) (lf 16443547813) (lf 16443547813)) (lf 3424567)) (node (node (lf 1400875) (lf 9298122869240100470812) (lf 1400875) (lf 1400875)) (node (lf 7181279307) (lf 9298239994716249522262) (lf 7181279307) (lf 7181279307)) (node (lf 139104127590573) (lf 1062931982679932950) (lf 139104127590573) (lf 139104127590573)) (lf 3309929)) (node (node (lf 64325255864357) (lf 9371954882630858309662) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426780905495) (lf 1130511269750145062) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975260759) (lf 1062950674377605176) (lf 69826975260759) (lf 69826975260759)) (lf 1080953531370700830))) (node (node (node (lf 3557007381) (lf 918844280247222339) (lf 3557007381) (lf 3557007381)) (node (lf 1466523) (lf 9371954891426951331886) (lf 1466523) (lf 1466523)) (node (lf 1827031) (lf 882806686598234120) (lf 1827031) (lf 1827031)) (lf 7584096321)) (node (node (lf 1581215) (lf 7527046286976412385308) (lf 1581215) (lf 1581215)) (node (lf 8412634141899923931268) (lf 7527172407557188288576) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257831) (lf 8559964871516177481748) (lf 15638257831) (lf 15638257831)) (lf 3547567)) (node (node (lf 11068532865973856059404) (lf 6715398556030482104350) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59928551661581) (lf 107762541953032) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203907735783) (lf 7969822192339821985828) (lf 140203907735783) (lf 140203907735783)) (lf 3416479)) (node (node (lf 9002857885867424759972) (lf 9371756731943835041836) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777753) (lf 1130512371275055172) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 9076861041537218084932) (lf 16577781975) (lf 16577781975)) (lf 1135001675037114412)))) (node (node (node (node (lf 1089541) (lf 918833285130903604) (lf 1089541) (lf 1089541)) (node (lf 135801968418967) (lf 8265105209906579554348) (lf 135801968418967) (lf 135801968418967)) (node (lf 1007711) (lf 90162369495048) (lf 1007711) (lf 1007711)) (lf 135256306680024)) (node (node (lf 118209782210711) (lf 1008923977362178134) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091053) (lf 8265042163909842763828) (lf 16980091053) (lf 16980091053)) (node (lf 1876163) (lf 1044953867785797640) (lf 1876163) (lf 1876163)) (lf 3522845)) (node (node (lf 810742502000967812) (lf 9297969746852769595420) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729796874311) (lf 9372081002112122585152) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449976939) (lf 8560172037099036901396) (lf 7449976939) (lf 7449976939)) (lf 3473749)) (node (node (lf 1071961176664260774) (lf 8264961087021922041886) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130856783528134) (lf 81369229385748) (lf 130856783528134) (lf 130856783528134)) (node (lf 7584161873) (lf 9003056033251550101540) (lf 7584161873) (lf 7584161873)) (lf 878307490923020316))) (node (node (node (lf 4764917767) (lf 1008906378532118582) (lf 4764917767) (lf 4764917767)) (node (lf 4362543157) (lf 7084369475098456277038) (lf 4362543157) (lf 4362543157)) (node (lf 1663131) (lf 738672804676943880) (lf 1663131) (lf 1663131)) (lf 68727329366077)) (node (node (lf 5973155849) (lf 1144037459110920259) (lf 5973155849) (lf 5973155849)) (node (lf 12819292335) (lf 9372080995515052818484) (lf 12819292335) (lf 12819292335)) (node (lf 7852630117) (lf 1062939679260966924) (lf 7852630117) (lf 7852630117)) (lf 3408175)) (node (node (lf 3825524773) (lf 7896107269240841109532) (lf 3825524773) (lf 3825524773)) (node (lf 99135754527523827993837576) (lf 8855401037858544992332) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 139104396091627) (lf 9076545764274534137878) (lf 139104396091627) (lf 139104396091627)) (lf 3440993)) (node (node (lf 12148170899) (lf 9371846796239801221150) (lf 12148170899) (lf 12148170899)) (node (lf 5973254165) (lf 828752495148040219) (lf 5973254165) (lf 5973254165)) (node (lf 8389566517) (lf 8781695105466144456742) (lf 8389566517) (lf 8389566517)) (lf 810737553727979550))) (node (node (node (lf 3422724115) (lf 1008911876090257472) (lf 3422724115) (lf 3422724115)) (node (lf 417835) (lf 9298059828740921819182) (lf 417835) (lf 417835)) (node (lf 16980353229) (lf 1062939679260966920) (lf 16980353229) (lf 16980353229)) (lf 1148555360443547838)) (node (node (lf 10478164998020038606860) (lf 7379409283991684235292) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1614019) (lf 9298077847537477845046) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 828752495148040206) (lf 7449944167) (lf 7449944167)) (lf 3359035)) (node (node (lf 11745468587) (lf 9371954881531346681884) (lf 11745468587) (lf 11745468587)) (node (lf 1925323) (lf 9372026976508780085344) (lf 1925323) (lf 1925323)) (node (lf 9298240007368016167084) (lf 8781623039076013375510) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3309935)) (node (node (lf 93091568025198314593222676) (lf 6715398563727063498796) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103367511432038939215052822) (lf 1130522264866586662) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13798732086116386390102) (lf 9076770962947600744504) (lf 13798732086116386390102) (lf 13798732086116386390102)) (lf 1144003926154002462))) (node (node (node (lf 85771907383428) (lf 1008916280780783688) (lf 85771907383428) (lf 85771907383428)) (node (lf 4362575925) (lf 7084369478396991160372) (lf 4362575925) (lf 4362575925)) (node (lf 1826975) (lf 1044936275599491080) (lf 1826975) (lf 1826975)) (lf 3293443)) (node (node (lf 1843393) (lf 9297933718055750565916) (lf 1843393) (lf 1843393)) (node (lf 56630687899719) (lf 9298059838636526469184) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577781959) (lf 738671708118220820) (lf 16577781959) (lf 16577781959)) (lf 3211591)) (node (node (lf 15906218155) (lf 8264925058224903012382) (lf 15906218155) (lf 15906218155)) (node (lf 100344827939109294114947084) (lf 16844980232) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175194287) (lf 882795692287361060) (lf 16175194287) (lf 16175194287)) (lf 3539325)) (node (node (lf 9002857885867424645268) (lf 9371765739143089799212) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510288983) (lf 138001997496390) (lf 6510288983) (lf 6510288983)) (node (lf 140204310421687) (lf 9076861042636729712710) (lf 140204310421687) (lf 140204310421687)) (lf 819750800632234030))))))
set_option maxRecDepth 524288 in
private def p29116 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x80432886531b2213c42d280bb19fe0b5412781e303d63b140ce8ec7832e09ea762c58f036214a429081869d870a5c0fe4eb588e6123a759c63b0a753a5e62c80411a623a5c17544e989d20c0274bc61d1b1f31646ba8493008205146b2476f898e14842d08560803f007c62c475f821a38d22f3c5fb045517862fd83f085f30b7c17c44e980b63ad438044e783d6078c13d44c386b60e6a24ac653092912fe27a82e1068a3aca25bc4a70952007210ac21504f5124e7698d7489233644180c4e91d15007e6c6801f0922124c25b875f1b2a12fc6c783011aea187430c84e71b16364c6b284c3006e35fc2f084f509e2361c6c88ec307a6194c2f345e18b4e00dc28d83430bc2361a2f3c7030bce177a3b3c5eb096912fe25f8d930c2e186476244ed80723b0a00fcd8d003e131c1808d750c3a18646c58d930b4e0ef46bf84ed1b0e13d43b2c3430a3513b600f875f060235d42738d651b2a13b401b86191b2616ac30e8d8b0bc33b0c1e987030e021ce43b4876b0d161794100812b040e34c4670805d01ce02ec76444e78c3a3b2c6c543018ebe365426381451aca043427b813b0b4e080428d8ce100663b5c7608d9109ce0d1430b8d871b260b6418086530b561c0c2f385e08ebf18443098ec48e931dc43a484968bd313ac16c822d07ae1c0c2f485e78e721daa082c10d0275007e00f81051aca05146ba861d0c32362c6c983bd1afe0d0c26582e10bcd15be3b78764820b3b1c00fcd8f1b0e0b6400f84dd09ee13c42798d651b22365408281450a3e35d430e86191b16364c1e986530b561d9a00fc0390ade362c05f8d750c26186400f8d951b2635942758ec307a616ac31d86ff0e061dc439c87630ed6170c2f283bd078207241038d7f19fe34c40168e968adf00e416c86110c3a36546ba84eb028a359408681391d8206246c883010a3e15ba37cc4630201007e01c82d9021a13dc72d813b1a62086c6ca822d0dfe1dc437c801f05d702d46c5401f85b2007c0568cff05d635fc1a3c4cb068d0bae1758377197515be38187390ebe16542b74edb8a42158276ac21b02750d1e16f83469d8f3b546c584f51db23b1c6ba4ed99daa3b5e05f8d8a8bcf0ef41e08d7f1cfa33fa2f1c6970d45059e0b3827a892b179c24a85e29dab3b5430e8d749dab13d4170834506220f94769c0b31a610d1e01683469da313dc72d4ecf8eee3b3639e848a803f007c0128d7f05be132c1a3c34705f13b2e27b8ec69d93391c67f4ec79cb602d46984ec59b1602fc6ba4ec385b213ac1e983029d83066c72b4ebf8006003c03f4ebd8006003c0f880829d7710cc1c343f38956163a1f8c3f108620fca75cc5ad09aa12d270bc2df1c2d08b627583d7060508ae115826f04593ade01d804d00013ad63b4868a9d670f941884eb1800e000c0504eaf8006028a0ffc5f30bea02920fdc1ff04d207ea756c477060a0faa71ac0451c691d9e24b85df0e921dc43b34eab88fa15ec32d4e41858e3902754c9f5152e0a3c4f649f5850a09fc14089f4815310b421382c30cbd0296054800f01493a9e2fa8e589d4b138425d85ab0a1a1d443b787650bc1159e1ad83968ac7159c24d85628d731d8435c4ea389b2049a750c4fd1d3f14842c74e9d80c2028a74dc4990936163a74cc4d11c593a5e03080829d2b38a413d85b5038d04f6280813c9d270b7c22c82fa9d2308343c386d78eda1b5a747c10f02c20072746c01109693a2e16c83009d1306f413d4e87805a01fa742c10d09fa12d2741c26d08813a0623983968e2f1ce438b46fd8dfa1c4273fc7790e3b1db438e4e7d805a0be273dc2d705d51bf63b786fc9cf310bc21f83888b5f18d42d74e7785ae12f419582ea8b5f16bc2204e7580c201fa330c48105921982739c63308f2181432f4e71819a0ac404680ea87030af431985eb0cbd0df61be8417070139be31982bd0cc139b61ee8e6b8d061a92734ce6916322c543328b169cd339a45af866916b939a6336867316c1193622f864c9ccf0d7c31b847d0b021984138852a9ccb18c4325864d0b5a133c25a40818102001c0424e63805a0bd2730c6330bd6197c21885b88d1f1db43474e5f858e198a72ec4cb05e5396e086821902753966161865c9caf043427b81389cab06f41134e53805a020a331c6330cc50bde16f810b005e00720ccc4d9005e0bda027c0d5009d06560cc819504f5394622c8e4386b60e22350ce430d41393e26985609c9b18cc3304e4b8c6604f427e85010cc53926280813a9c8f01840504e458ce2295a721c7830e753906319847d0b1a198271fc10d0a0604f271ec45907111b4629681728d0f1a1c3684e3b853638e6318864c9c6f1dc437c4e358a0604ea719c73b0e4b1e0c392472b8d2e1cf235ac7770d691ca63a2872a8d071a0c3944e318e561d1436d438f88be0e3a717c6cb0eda1a6232ec6330cb938b6290855e8efb1a143be4e2b845e09d40cf4e29821e044413d4e19854e3862713c6ed0d2f1ddc34b4e2583ba388e37686c98eee1b22710c2e305ca110270fc3b307b9057e0de815e9c3b0a14141894482bf057c14b827a9c37032c22b80dc94830aa41538a409c3306d41064e1789aa0be237ac6870de91b0e3b086c28d7b1e0c35e47758eee1dd270ac6eb1c271e0c35046a98e8a1aa23c0c7830f011a16342869c9c23033423482ab01d5) (ReplayFast.packedGroup 6 0xc0469686ff03da1a2408f807d02d6035c02b413b83d204ec24c8125024607840be819504f6085c09a41e9830207a408f4ea38a0604e274bc125024607a40be827a9cfb35846558e77816a39ce30e8e0a87571c541d54e638e3a1b9272fc1bd057e08a272ec42707dd396e266812282bf13dc2668105027204940af81229c971364092439189b2048a1c5c38b08560e42724ce4306b6109c1ca4e3f858208a2715c5c50969386607381009b2b1ae43624d93837a07d26c8c5010271363e218843907351bf637e8e8a9b1b10dc21f83969b17128c2ae4d8788fe03ba6bac483020135961b68e768ed71dac1d54d3188b2123a67fc35b070d3386161827a997716741d54c5988b60eea5e3c5e91d692f1625c859b0a1926de37186948e9f009c3a7487990f226dc0468ace90f3024c04789988f0711fc3bbc2c101dd1dc6133822e8edb06f40fb476b8e2a1bea3b4c4d101c51d8e24080ee8ec311d4247475d857e38aa3acc4c70b42146a3abc4fb06210ebe37e83ae8e9f0dbc73b474d84762a123a5c43108720e5a3a2c19b09fa04e22f4c4270bd11d0e23985668e73140c188473789ea0c422f4c42b072d00fe01f85e88e6b0434725473385be3ae2116c2d90459037606580dc81d3033407440ed819a03b2320c62d0c81037e06580de81c3032c07040d98196036206dc0cb01b51bde1198e1881d7033407546598c5e196236ec6f70db91aae37b86aa8d3f1bdc34f46938dee1a4a390c7450e851ba63a287208d231d1434846818dd21a0233fc7390cfd1c3e3b0870e8e131d8438446b18ec21ac2365c76d0d951abe3b686ae8dc31ddc370467d8eee19f2385c7770e151b8e3c186e28da71e0c36941bb8eba06ea38ac7690e291a263b88688892f1d3c24b47318e9a125a397c74b092d109639b84248dcb1ccc21246e38e5e1092370c7310849099637182648d8b1b94132467d8dc209920ddc6c50375000633e80008cff19fc00046818d020002381c4ab0abd0c0601e83008dcf042c75146df8c663aaa326c6310c991a7616f8e628cbf0b7c72e406b81a601aa2dcc6350b7105a608781688cb718cc32d464b8c66197a09cc10d027104de086813681cb033c07241278216049a092c10b0249048608581208247042c0914135821a04d217ac2df05e90bee16f82fa8a5718dc29546498c62192a323c6310c910eee318864686230b8418841c78222071a172c2e50775047e085811e81df0344077464f8c62193a179c2df05e5016e020805a89df11f4277468b89fe1b7a33dc0411da119861618e728bbf18cc33045c3808a38fa0ccc2df0331138e13a8271044d12ee215839a892b19bc55e44918b261432111c42504ca088c39a43038a4215720afc2bf02bd0bae34e826504471d1437341eb81fa0202071c35b0719022623c8e5e810b13e429084b480bb1754310405b821a088c724403588720fd200fc01f18b205446ba805b007200d46c3405b98b2007c0a88d75178a2f1c0a48d6500b60114281813b006e34c40568cff01c607ac040405b803e31640a48d65021a05446ba8d8705b2138c193808507a20c0c38087690d16022467f805b1b1602d469882190082391c09a80e719c2062402e405b98b2007c0a88d75011233fc6c384e305b20c9c04283d106061c0c39c876b0eae1bfc3b887630c2a365402d800f00063af40418d93039212ec2d585c30a1a19942ef405b98b2007c6c384e305b20c9c04283d106061c043b4868b0e061ce43b58ce105d6062402d804d19750bae62c801f02a235d40a48d650c2a36540868139026a13f410084951b21022662c801f029235940a88d751cb6363c6984085803e31646c383270292359408681511aea021410c8041026a124438087690d16007c62c81491aca010408681511aea086409a8ce103120294073805c810b316469882eb003e31640a48d6501123384001800f1a62396c67f8d87064e138c16c81511aea2f1c5e28ebd1b2612ec02482d50c2a365411686ff0e061dc439c86890eae1434041807f010a16440f180d7032a06c465d816b009a015a1ebc10d0436140409b40899a623164175801f18b205246b28bc5178e05446ba8e5b19fe361c16c83270eb2365411686ff0ee2012428383d70cf602241a6802d010a363409dc10d027604e41098194810b07ac0718084811321e420980f919c232ec4db80891d6d396e0568c588eb304343ac471b8eee1c6a71ace27059d363e0208e5b1b1b13f41cc413d80820434111813c8923066c2484d7f89c63a2a01bc10d1afd00d601b8035021a359201ac037006a35946988d7f843238d23adcecf0e351d662808ed489df163472f434788b20e7200fcc591b1a13bc30e8d8b003e0c4c1a382e1066235fc2658758897f010c25f47599cfa02ec67f46df85c2010c1f4831089df35d41a38c5909de31646ba8d8d1db20d1a277c0431da513b62d2851a89271dc43ac43479b0e007c6c683470c3a124a1a3cd87068e124c00f439d86b611021a3cd87068e31621ccc39908660e72249cd8b064a31621e9c7690eb50d1e6ba801f1b1a0c6c6bf8347017233fa0cec7830dbe099200fcd8d003e06740218d3118b20f4c30e82ea87a731640218492833b363400f8d8f1b0e2f1c5e28c591d2e3594277861d0c2618646c58d951b2613b41e985ab0e061ce43b585e50bbe)) (q (ReplayFast.packedGroup 6 0x2fc5f8434582a22e6c05d8bee81ab09b413b80d5068a134c2528183005604840fc8617177a2f045c18b71028e2dd25dec43f068a12940018437170d0d1606a843f086e2dbc5de8b7518260d145c14bbd81aa2dbc21f8437177a0d146074bbd81aa2dbc21f843717c20d1641d8345072d2dbe5de8b6f16e204fc5ba40d58c3a035400184a5175710fc21b8bab17952f365f38141179d0bde00f814117b10356069826d085e03545e68f4703060bdc7918e791e7e3c9a7a3c61d17961d1479e4f45887e0e6a5e6c4990936134426384d31cf22f2c09c81a903462f325e5cbcb1e8e2e0a5e8c605045d2f067a28f48977b2f040a5814517792f065e881411781303e5f8814f17812f860a88c0e97973d2c5f0814117953d2e0a4814f17793d265f8814917a13d1e5b8814316dd3d160a8814517c1304e0a6815116dd303e5c1814b179520ee2d384f7183920e606980d5107220ec00e4bf38b4e131c2b04be380fe07f25e6c26d085e158c2b084cf0c9112960c184a4970f1d141cd45298a522e1a5d5c045072d14a6294843f086e0e6c21f843703363a8c1cb452997c60514609814117e62f342948bab0c3a303a7a1c2d51cd103b623780ec98272f8c0a48c129d4701147514f418dda0b3a79fc5a31e7b10fc21b839a9e77004400984f11e593ce60588b6a9e6f0dac3714f33833a1cea73fc52109fa09cc13b84c71e663a142f78228983b131c28d4bfd80ea39fa5d6cbfd175a2fd41e18f2318392eb65e78bf50a522eb25dcc67b17713cd62e285b89e6704347964f318bf608a2797cb6b077e2e02796c4c704ee10ec29084b50c32184c2dc4f2b8b8a1922255c4ab0ac912de06980d5096d3ca625185649e4f19242b14c0f8176303a3b5c76b1cf53c965bb802f16dd3c8e0f781209e43015406f4f1f8a82153425a4f1d8542118c7838e390b8a3c4a78dc6d70ddd149e31b852708813c662258df69e2f026404e801c9e2b119c31780cb08961b82789c54b0a7e12d22e4c5c90ba212d2788c46508ce2c4a787c511073f0c2c1a4417b887210cc1f7417582f609540ba403588ee00d41cf4f0d88ce11a44d94f0b9bda326c18d8dfa9cff113c2df86411cfe3c12784c3b307b53c1e15086489e0b0ecc1fe83c89d8b3b143204ed988c63b62781c2811dbd3c0662f8d9d029235aa77fc42106ca0f1a77ec5f308f2192a77dc5f30dbd13be2f984ee870f15441c34ef98afa3bd277bc4751deb0b1c72645018a0204da779c5bf03b93bc618785668d671af43594eef852a38e2776c15902560642345c68b0e72089a762cec50ef13bae36581da9dd30a3c1468944894b134c09143f3894a0fca773c19d0d6605ca772c47d1cdd3b8e26981209dc317d43254ed789ae134c32746e99dae077a211c1dd0d8e1b3c0ce86e908460f2276fc15902ed3b7629c84530c813b661508e389daf1b2c35b4ed18d6a1b247684ed58afe0e6a769c06d078d3b460bb825f03b93b3e2e686489d97133c76d4ec988360f22762c71d079119fe1b0804e8a9f04a42ea822a892f19fc24b45438a9e150c25a4e77853e39da75ec1bd03f13ae6219838c9d6f1b8c38e836507893aae26882f89d2f0a7c22d86489cfb1b5c3524e7788b63822739c4fd026d383e391868703bd383634f87229c170c3425a420b8256082a704c5531c7137fe0218e468d8b06d409586c50d8606426fbc07101b9378e20e837e9b8714e44b04da38e3a0f126b0c1b5033934b6143844d00aa01dc0704ce989e2146a66cc7290f1532ae26b812098371a5c3464c199c5e077a3b2c02b023d1bfe4b8805511cd1a266128cbf0296331a2d8c4cd0241088e090811f0932000c09c41e189961d9209dc3b30445015e23a864a804332ac0108dc300ae050409d802b1b4504ee02b80211b8632ac0a081450292368c6f181e11c19015e6558d2d00ae34b409d85b11c1907b626c81ec8b6300846e18149195514a601581e0897f16c40e3421788fa192a109c4d9005e0bea0f4c16904f5008601084fd1956306c60c819b027204dc0068003097e16947068151029e378c6d18217042607a413d817d09d314a40b444bf8042066c27e8137097e00840cd84fd0272010400181371956306c60c84e91c1a05440a78de31b46085c1098e9689d335846558e7d0166378a25fc49b0b1e11f4180c2c30c9507b601782f883c313340cac1ed0249015e05c8de2809b06f411440219c1e008402b8e0d032a013466c41958006001c0028cab032a37dc1968e08832b32ac17b81e11b46052c6f1404d80ae38340018cab009a370c0a081451b46378c0158194827704ec655404d9956395c6748189006601342748dff19560c046b080b3016a39cc6f14301995619ec25f8de3017e382a02bc003195605240a8814f1b86378c6d1802f005637dc6968cd90666015c6ff80390602358410c8135031233a402684e8860302b46554057995605446f181491b8600dc0568d608043383c66c8057004107867398cab066e382202bc04b1955008665580211c1a015c6d181410296370c6f1867b1cee358202bccab18363064266812500ae35841808dc3028a07846f143018082057a0f0ccab03da0656696813b817639ca02bccab016602b46f181ed1a5900866558021183630640a48151029e370c6f18da30276003c02280411bfe358467480ad009a) (ReplayFast.packedGroup 6 0x1a927c4c2911c353e1e1da85ed0b8e2fba5e5c543179612d2627c5db0126313a7c2c3b3087d3e0e02d8b9a9f030c646484f7f837a08927bec68f018d3dee279866298570c14614c4770729309e6138c29029a30aa7bcc07f03e909b623e838304da39327bbce0d1e093dd633288c09ee718ec64141e583ca09ea7b8c6d30d293dbe38d8f049ed706f47b54f6d8baa19627b5c5f5044d3da673985010cb93d9e2fa83d29ecb0b9c1e34e1f87fa387a7b1c5fb013e08a27b0c08d04193d5e7398f569ebf11bc7384f5d88c2038a7adc5010b8604d402083f09eb302340634f578b860e627aac0930bb6083a39ac48105921cd2791cf2315d93d4e30286629ea30a6c7924f4f85060a0447d4f4d8aa60f027a5c255059d3d2628c83509e8f17d405486489e8b17343b34f43860e0d2a79fc35f0b0214aa79ec30506953cee7108e649e73044c0fb4f2f84e2061a796c5d50dbd3c9e23e84c29e4b15443264f23825629d2790c30507311dee3bd851c86fb0ba41be457f88fe15fc2614f1f82222f22783c3771b8d3ae62138eb89dff19a453b4edd8c6e058c13d4ec1852e046c2e781f69d1b11dc2614e858bea085a73fc53302b205ca73cc47d1c9939b62c685de8c4b145c2e786249cc301ec0724e3f9e06384635c869a98270bb41c54c118586303e23e857b1c993036020813880f301e403d801c81570b0c0de8519179a3a9c2fa8bc10cc215cc2bb83d3044e08a40558e850036028a5b8c40f16e11cd639a804101dd2ff63398bd884eb09d413581f697eb2b8c047899e97e3113c3204bef838216e25f3c1f703f200ac0914be18fde1fcc25a4bdd8d221bca5ecc8b1116a12d25e7c53314312f360e085c71cc102262f9808897970d7c2954bc9837e00725e0c5cf0c412e6623080e48c07180c5cc4bb985522ee25dec09307b92ee61538a44976b2e0c0fe4bb39c2a0b3a5d6c015014d16ce2d984b4975739045294ba984be06425cdc4810592198a2c4c58909692e662ff84b497232e4455b4b978af616a25c8c67315692e3e160827a971702545c3c46d01d5136e17684da970709d40c345ef8bde17e425a4b818aea15e425a4b7b837a38fa5bbc30506912dd623b839a96e30c141f8443b88e610ea20bc4171dfd13ae1ad84ea87ab11941ea40d589be03525b7c28b17f92db61448df6837704240dd4b6b851a1d8a5b4c47309852ba62398d3087830a6c1e0438585220e121c1c47d070520ee22c80e29073135c79141e189ea078228ec28f1db9079e23f851c833f079c0cf476989aa04121c8c02f07211d9e2318f068e73011439c46e7805e1b9a042c2bd1cde0214325476388aa3c82380c4551c6a3c8233dc44f00e60a4406e45718bde17e478f430188ea0c0228ec2c501dd13ae3b48388897f023470844b98afa177a248c09f0f0510fe73680ea88770e6c215848e886f11b404780ea87ab0fe470f43d389020b2432543c18b9a191a1dfc57b0bbd0e1622b80de8707161c2f8865a868711d417bc5f30cb509e60168eaa84ef156c326426d8b0212d2116c2c70afa197210cc5f10ecd080e1648762831f097c15382cf0406063a108c383070a1102107c21104b2083a0cfc063097d041601682fa81ab12e424840ab80263a3201fc43704e6192a01dc249014900de2948037007e067c5b7861901aa00ec01f819f16de09cc21b80ab020a15a433185a704da10bc32482f7043210dc2178489091e3d0a10ccbdd02822f220cfc5a704da10bc0c18345043219240cf4219898e060c09083450b4e17340cfce790ac502ae01f861316de182c252802b0155041601f85a7098e10fc1368437085e041429084f1183a067c5b786190c9215741cb83431c85067e27885210b4e131c1368277021612940c1802b001604842af8f2d0b9207e2082c03f0076131c5f38bcd028205140c18345175900fe01f819f01aa304401d8105179e052c05a8bb917e9067e27b87450336004c0208e7f026d041626384f7094a060c00181211d8204141248c11017e2fd201fc4370ad23d1201dc4c704ee10ec0cf810d107613dc5b483130432184c33d861917222db42dc803b007e08043af8105026e2dec0098f3b031213ac11684b517161c0428e865307a615c201fc2190c262e440cf8619171e16ac33d8b6d10760c4c13c80451e762dec5c58653007d08660cf821916da010413ccec11e79086606a8b75016e2e020cfc0d5170208645b68f3904322db45b880d51702169c13c843704e609dc21d83c116de184c1f7822f1722081c1ea8ae5077e20e479d8b8b0cc62ba42b5819f14850efe06a8b81005a2daa10cc219077e2dbc1e0c02b09490efe06a8b810c260efc1e08b6b96ee18641de8b8e8783034c067802d049201f21dfc4370876034472380a500860faa10cc0d517022dac10c834516de18641e08b8e868b00bc252421996ee035479740ab84da09dc5b781f9030616c201bc52901aa02ac08984a5005600dc5cd8219068a02ec5d44345829202ec5cc4219981a05245ee40378a5202ac1a280d5094a00bc015803704322e0c5d98b97077e2ed25c1c0b5015a2e8a10ccb8116d602c45b640ab887e10dc5e58bab170d00de069843708760344020805b043200dc1f580aa868b0d145c18be1181d2e0e5ba8c1317050d1606a8113094a00ac1a28b9b9e5e3c921a2c345181a))) (q (q (ReplayFast.packedGroup 6 0x454805405381ee06ac0d3800100a211bc15c82bb039a0b54144866514ea28a40ac856b022a42248118b6d0ec6416c2218b470d6a1b4407140518cca2752000c1a7035603dc45788b312b6274c8368a73144e0ae40ac9023036606dc798829520d20b5465c801f19be0154028805300b20eb438a8000a017092c8464f318576092c79840c1836a01c4805903d02820302806c077201a37da805c1b5051201c47af900b03b140f615c808d207942360408cfca11716ec32450619c2639c27ffc8fb05123ffa81ecfe51ebd407670986d3033a03a40c582088f0b15ac23780cd036a0acc317905702b21e1435190609e632d7c4ad89d3156a2d7415c846f207a1a54709843701d63cc480e50618d7e19648308190a1130adc31786950d2e416c0ce5087836a415a842c11515253a56002800702d23a52841c53316dd3fa626384cf0c413cee0678f3a97eb3fa45fa4f3b88c63cea7b0c2b11ec142062638e2c842f0af410b507f838e09ea7eec2c9019e18cc1508fdc843f0b247b38efd014d071e10f81c6a0fb166464e507b9842333405d8cb0a0f30a9c8094e219bae16646ea4c3d8b7e01dc61e4ce388f239322d9ce210b661102613cc2702a2338a673ccdf19ce053c61350778aae41d62e58646a0e7099c3244fd999563b8c1dd45b581a218cc7148fd8838f019c2da81c69cfb0ac473e41cd8196033447241cb8196072c0e680e0a0e30a745cc458b8566162a837c5bb200141b608a8a26a0d7384c21b506999563b8c32340c1856611bc04680c101d5419e0ac86c4a0cb06d4800506384fe0772830c20701d52dde2078b76a0bf17b41da83eaa0bb01d4782505b8f0a1afc80dc6590baa406a7b0c6a50dae3d8282cc2b105722bba82bc159050e19f27b0c1b5046e3d82348c69103b9415611b81dc9edf10dc22680751ede1a8a0e8c6b50cfa07440b9503f9c5a148481f4fef979e2d1c514853516b92f3e7f78531179d3fbe7f78a269e570a7c795505384662eca828c29f04f5404e1199012a02b40545765001851240046fb4663858611f482385810cc53e66164863301a238a47cc8e38a09f08dc1064f998a8e3e62367c28901961b1c367819d0d0a10645b6502380e20a24065904903b21064811504d9c5e2db2825c1b505d541261448071201a2db2823c47d096a180c2c38662a08b070c11350438cd2275225dc427097541061dc85b89d230acc2c585db01263a4281ec289207a2d722c5c46b0b154016182835083b706d411981da84ef0a7c13b4fe79fce22da55bd005156d406e12f81b32035400603b9000a07f12642c7503d80e2386a81dc551077540e615382ad15dd40de04780c4a06b155410c50338cda257a818c66d16913bae77582648aab117c2aa502f852a19222aac555205b172c1dd4f5385863d4a715c45f0c9a19242a285551c5540ae27a84b4a053117c2a880e2a04f19b455c4d9594a629dc0eac66d14e507360ea81cd1b2a05c20e5c2870395409676f8e110ec5408e3658264a04314b429a864d1295407e7d48a45056629da80ecb510cca2d52742c2c31d093f467e88698a02b405456341cb8d2a1a6c0ce86b90395406e11381290321072e12f81cb02e11a4634886cea0330aac1674125899a0492671c14b19c5405e2dd8622a02b19cc57550139e361bda779c0771de5404622b8b6c9e373c6c167500f8b4a177a6fbc28908a237da5c5c2b11715392e0178e4aa01b1a6436581d89cfb0254236820d1cfa03aa0edc2cf1c46076a805c6cb0d49402611e82431509401e3298b18a00b2ae43348a92a007400c542823f158d400e11a82391525400671781dc9fff3e6c47d4ffd8bc62daa7fdc28102e516262c185889ff339d47e74ff783f200ac0fb4ff59f7e191a288c46f057203aa076c2b901d90c1e288830706993fce34f872c9e63021c7984ff1848a08f45634ec781a218cc76385de9fdf14e45a24fed890216361ad858d07353fae15382ce9fd3024c04689ca9fcf217433488bc82cb059433f4fe59cfa08227e7c1f51f9e048a7f1c4d30abd162e2ed865882cf18dc0b345858b0a162c25a4fe18946157a04bc09b012e00727efc29b1d9d3f767148fdb88c6033c76c8f990a42177a7ecc45f0c9a15147cc4e6188c20a647304fd786b615ec1cd4fd5876e11027e9c6a51fa31a3c0624e0b87360e641af8e0a9ec70b047b1488f9116223c00e4f398b763ce2770c2c31dc13f3e0fa84d703f13f3616082269f97010c0534b8f837a2e3a02ec5bb00b93f265828fc7968e19a45a44fc5940e3f0e514866914553e1623683fd1f093f0622985310c813efe0fb84d317cd0306352868f01813ef620382e9078a3eee21083789f7314642d44fb79c2205da7dac4d31c593ece0ac81709f6311ec0774faf8bea08a277fceff14e9334629a8cd09f5b3a8c1cc4fab88fe130a7d4c2af056e2bba7d3cf8d1dc93e96708817098df0ad415b89d698cf0af46074c5198ce31440a68c6e9f4715dc32e4fa18d361ae40ba4f7b89e23dea7cfc3b3087f11b421f4f8d8b023e3260dcc1b01913e6e2288f9a998705046614f9d88a20a0c7cdc07301b93e6631883d30bbe120427c8f3a9f2f01cc7824f95810e079a7c9c00b003601fa7c8c4fd0b1d3e3e23e8e4d0c9616043014f8d8b0e17222e8c2970ba2155c3234f8b92b615ac4844f7d9efa) (ReplayFast.packedGroup 6 0x284c592823f022a015465c506da0da08fc11c8ab5150e17d424a506da14a42ac201906ca15735f41de8d70a14b37246bb90a5022a0ba450d50a585d22aa2836d06d15693dce1748b4c9dd30ba456e4a5f8d12145428b86130c222c6c59c804b048a101c63e46898996131c28a84cd0a2e184c30586110d12297a6c2cc8718d60c5c39c8c90979f04fc6354a5fa13e06ac5e78b39142a069c52f80fb07163ba44a28bb1164d2f3e84f8bcf080e03fc1c58c83074e0e8c5a34c83803e32640a58dd2979f427c07f8b5d0806012c64482e907162d2a344c4cb098e145426685170c26182c3088c83179e1a22647c63b191e36140a58dce979f328c0d590a501fe2f3c2018f72a14b328c75d8405080e2cca7b9cb250a72284a6b5cb3b0be62cb23b6c76d192e04fc7b94c978c76318a3b6c63b191e31d418b8739192d1a2664184cb098e145426686130c1618441c581ab01fe03ec16986891ad6090c11e90a5215601544f9876d13f942ae554876d15b9429648e876d1255366e1218ab49ad7376c6e68dd7198e12241b78b44995b32b462f8c81027e31c2656ccad029605146b54cad9af605046d54c83898e13343098d9b214a42ac6cd84cb098e145c308853303563aec20384051421165631d85951906318c656813f033631d2855c515215603fc33881ab179d42ae30984cd098e366c852ce05214a02fc6bd50a5829605046d5805b016a351a702cc5f190204fc638805b2149366e30586111c0a42aa651d0ad1b36052c6514d9b8c76366a856c63b1bb942ae26384cd0c26182c30890a9a152328a702c63b0b3a3812854cd990296376a853cdf50c7637ca852c0b71899328e650863b1945428e06d90a18e56122a5dec3b309161cec3928bbc9d77116475d848ea13f0a54323475b888a11943ad8f04a13b3e242f180eaa1372db42f18436a1330a547925077858e1972673c28901b9309e6138ce69fb70a847ed4f6b84923daa055c249015541661419058a0830a7c83b4f1985123c620e2c1c520811b1615786c49da30a1c768468b80861a2a78fc29900f23c7c0fe5097856628fa84ac3e518ed292e15682a9054e292a849cc890656327a848c28d01bd41661469058a11f2dac4fc508d88ce11a423289d0886b10d41cb508989aa0bea6e8c2ab086d31e621a843d07350fb623b83ec98ef010c18845038a0612d218ccc77063231e26e5cdcb06363742017c02f05e92f2e25a8163179541fe24c8310a0cf09bc13381f6a0b7118c32750598522282a826c3331bd52e3e0688b8ea08b00bc1c5503589a61592035c29900f23c7c03550258a5a00da34ec19905e61a7426a81fa8993132426681f69bbf132c17c4bb59a86377c1038da6805f00bc5da4701851a1c02798c4271e613f3e03f8fce8957127425550238a96154417d5021827a0faa80fc96916d6237280ec1bd05860892805c4a1095e1592794c4991e514026224844b088e253a783cf071bad1d8e14787629fff37e47008327193136ee26882f28bff0b0c2ff90449b2f0a0c140828511fd35a635080ea99c318cc0de8ce098a335a46d48d970286053c6284da99ad205440a38c509b2f314c0a48d629ad335a46cb813f029631426cbcda9028231fa6b4cd791ad2051462e4d679b2e359c0a1814f18d9359e62d81491acd365e6cb8c9f028236ea5dac297005a2ed27d0c449088e2c225e4ce29179209ea7c5c12b1b493cc6215839484170abc105406b81ca0074214806a975b11941ec400d801a2eb2765c4290b713a866fb8e958bc62e2a73fc2b5019a40722dac2c90b69386e02a85351f422daa688c38308fa34442a28e668a9f11bc70987810d7a03ac32c8191010e153a689c2ad0556275a688ce2b206a336e133864a9763015429a9024800306ac0008e4108fa39bc2c080f7057a336c7b4864b0c663bf416980a517ea402416a8bb11a6a310c74a8141023e34ba66fc2b5086d336e74280009833034483f80ee97531d9c7658ed88f0b133c2b040c18d6a05ca000c0fb000101467af86a70d8615ac0958ba920790006028891b01ee2ad455c8001150a263c82c80c08d7f15ac77641cd82b20642060c1ab034e27c451b856b025605640c886bf00a71a5c4574051800203dc0d581a71832407c804805112be28ac53b8aef022a05640da902280a30144472892911f61e144844051839a01440298cdf12fd014e144862f039a15ac66d8053018227ea029c289022a0564029852d02e61aec3428df699b725bc833899e80a3014466d8cdf8182291266dccdb0cca28a266dc56b051218bc33281590d8a2bb260ccb5f12b6274c57582350181000607b81cd00022ad455c891b01ee263c23781ab034e27c451b828d02b222bc2b582bb04964222457c28d1f351b461c88ee307151ace35981728003090c00041b7861a0fd20c5cc191bed014e14a80710512191c77785bb088641340ef4001834e06ac0008b5f14ee257c5158289022a01c40298b61052a41a480540539cfe384470d4001834e06ac15d80f7039a18bc000805311ca242447d8f8b057211bc0ac8115050e19944ae8295204205cc77386b50496416a029c2d500a50166374817280a7000402980f70356069c03881b708de0a5483482890576073402c89e30ad63ffc040908919b6344c687818b0b3a34247508d10836f0a54834896f00b3)) (q (ReplayFast.packedGroup 6 0xc5c190832d1bcd0c5e17082df1bd60c6c6fc410982120b8416f8316868b0ccc7c04317862e321418e8c86862f0ca418b8c9082130cc41a24107820e042433e443d8e1e0de221ac2e105c611fc1cb43ab8d321c741e343758af60e521a2c2e105be0cdc1928de484371264251856083df34a405c8dda83331da407241959c723b6422d81008277116c81740d58bee0faa013c0d70201009601283450425009621a8025008a086a012c195086a31f409d8027033203545fd802509820db473d86fb0e2a32ea06ac13b01aa05245eb40d5804e065409d81990eaa38dc3a9814902a22f4c06a8bc509c22fac30a81ee832b10d463e813b191e30540ca814917c90656647843506ea065460b43758ad231e209dc13b087a31f45be413b887a2df4641813b15462e2210dc74518f107be5f483bd17bd04ee09d802703322e145c68b790b360db40f783ab178907be5c284e516e6065602287448277009c0cc8b8516f2137c5b3874f1c6e1d4c5e240d58c6a18c426b81ee804f320c0138aa31809009e0138bed087a2ffc63e8b7f1805009e21e8bff18fa300c2818c0909b205ac5fc8b65033218ac0138bdb0ebe0114100821b181603543a28c0681ab13842d584bd05ae147c2c980d51d4a1d4c3a886570caa124c3a4856f0a7a14ec08381090bca0da41ba863f0275009e21e8bff18fa300c2818c0909b205ac5fc84bd0332065424c8027180e147c2c980d50ea6124c759402798fa300c25e81990a1a1d4c71b80271729143627286370c6614342c881a30b1d140e21e8bff18fa300c31a86310216135c28181ef17b6051c5f644d9887a2ffc63e8c03190606645ca8ba1180a136441c8c0889b313646514ba18c6e18c481a44d997f212f40138e370ea62e8430a8c0b09c213625d0cbf9077a30020cac195174120e641c8ca397da2dfe0a88b7e97430f0c5d04c8f99062a8a21ec2fd086b10f421a4aa38c6e18c426981830ac900f601e8d7e804f009c55141ef83de174a5fbce33091513662cc850c832b00ac0ca41998626323c0cc84d917ee0c8418d8bf897ef2dfc18a8b7889b30c4c647819909b22df45fb832d17fd323e18981ed190710f4216838889b3323c6418c7d062613645fd8199068b10f4216834507191366641833902922fe408584d90a062f6a29ec51f0b2614f2647cc83062607b45bc4c8399060cac1998b7e990731f46418b8498fb042c2668c7c8eab00946b245038c6e18d4170850287570eac3aa4c83865a300a63ec6370c6a0b848154aa386ee39ea52fc66915ad1db6155827f036a0b3c73f86ea8d1301cc7e88f9a8c230a6c22d8ece8b2b0af432541d7811a39c411b8fd2827f2a8c52f84cb098e133428b86130c1618440eb8689191e31f41988e050eda325c2fd813f0c7616547ad8c7498fb328c85446898c16184c26384cb03ae18448368aa31b9e0ca46eb863b1bb1075e0eb8aa314be1a2426584c7099a184c3088c7d190636046b54c8398fa075c5518a5f0d12132c26384cd0a2e184c3088d811ae2320a6c0c3a707462c5c75d8b089ae3007c0a5813f190e361463583170bf61d7c6484d6b9906371c1988c7a98fb18443058613098e132c52f8aa3048a31f46b5859d065237326b5cdd9077a371a63ecddb0b3a374a201c66d157d075e5518a5f0d12132c2638515099a184c3058611078241042aa83bb08b6075c201867718fa08fc6b84c7d954e0e8c17485351bdd100e20186771431100e201823f0cee27c2201c2e91b92100c33681b11c8228aa0ebcc7d13da281c501840305d237d46e481d71b01350e08a8e1a98fb31f429a8b050cd606c47208b0a98fb31f41748a8f160a04542018d9898fb37cc6c1840321092a8e52f8689098e133428b8d6b15462bfc76c83c1208215544988a8d14022bdc08a80550a6a32fa551c6110c16184c28b84cd098e132c52f8d6b154608fc63e86771a8604546d390410776116c5084da78cda2b542fa8b3c98fb184430586130a2e133426384cb14be35ac5518677047e31f482083bb08b628446b8c1151a8531f663e866d167931f6153827f0baa17cc597809320252a8e3368677202a17d47b98c7d1546316454f4c7d847217cc1e08c7d165d350e6be8d71077a35da63ec09307fa35dc6a1805b1b4e050463e5015967a0f045524f7395aa0f045404d6b94be1a2426385170c26182c30886731ad62b043328b010be62be411e90aa9bbb11b484e4d6b8bea19945804cb9997217ec2fa8b3099732b3c2f98ad694bf1a2426584c70a2a133428b86130c16184465c8a5f1ad6377457e823915a617d4774c66916753776308860b0c26133428a84cb0d12145c2638cb914be377420390a6991f323c6c1814b1919377634486110c16184c28b84cd0a2a131c2658cb914be35ac6ee8ee9047a2b22774c2e9160e17d458e8667214937766ee85f50cea19a47348ae91ee5377611c8ee90cea2ba480a4d6b9bba182c30984c70996184428b84cd0a2a1a2465c8a5f15fa19a46b590ab87fa41b26eec60b0c26132c30890ab1bb942b604986f6a15718443058613098e145c266851509961a2465c8a5f20da18ec6e683291bad42965748b149b9f373c31d8dcca0db42b46ed4ddd9bba373c1948dd899733b641e090410aaa0eec22d8cb9162a2c1c54a8a0915fa0ba408a84031b0132e683689431542) (ReplayFast.packedGroup 6 0x2ffe09b8c5097f712d432545fd8c0217f41d74bf988e62fb61f78beb8852123a5f4c24117952e867828ba1086d2f9618283ec97bf17cc2e28b9517ad2f6e174837897af11e432d4bd39c82291a3c2c4631db21d9c5bf878497970aac5e4cfd301d52f162f9840d15d2123c56e842908ba0fbc756892b1d622b4c03982f51cea0ba42038d1c976711d422d864b096a39323aac45100ee1d525d8c08f1f092e8638e86a4972b161c2c083ae971318c42168b88870311f41c04b8d8c92109c217864b1c5208625c4ce430ab92e163a58eac970317347fa4b7f853e3cac8208e390a8e0eba25ac4f91c72148425a4b7d8bea0c023acc4f10eb12de629084fb075d2dce1c58b678dce007a5b2c4110a32187a551c3b308ca0f6a469c4691ad2122a466c47d06be16041cd48c789aa193a005c00b1e3d23060058bca80d7002c03548bb80162f2203cc00b00f1226e0058d10812f002c04b48878016411a331c00b0cc521d60058e2a8b0b002c2c2458980161622430c00b1f1921560058e0a9063002c5c0426d801609b240dc00b1f4d20160058f8e8c07002c3014219801608622b8c00b0ae1150e00585428bdf002c2f74085801602123fec00b1e2d1fa60058f1c8f3f002c78945c9801617223afc00b1d1d12d60058e64875f002c25a401d8016007217bc47905ed00f618f83af0079147e6c88229026913ce263855c89cb415c37640db80e6036a262c30d006912b6279813f0a3505d608a81748207101408144a7800e3aba24bc497094e33341b68cca894f0dcc1bb8dea892f380c66b836f1be5040e1fe8b0c8053040c2628029092d127e38e870c8927384c6e842e188ea196a005c2e100160e621bac2bb06e910d61238e5486eb091c02642e3857210da16fc2bd0cb9004e18f83391909002e00584e5002506861d98073082e1b8a091ccaf06de33c2005c00b0cde12b40d083750b4606bc0d681a9094e21543f488051db20f0417181590f3e206c34d8055051a1d7a005c4ad03420dd417082df1136124c00583a1110e10d42d281af0692129c76c83c1081e147a005c375093e002c0d781ad094e048c3fe83c1003e0454418459388c6087a29dcbb31ba113662028592895b0b7c249838a894f129c469867510e9129e33784d88927168c0d0438f8d460d3e34b867a862f0d3c35142e385c60b7c1c7879f0fd22dac42a41a190c2068417082e305be17a41c441a185c20b8c7408493095a129c29d84730026109c2c78317095a127c77781a10ac122d61468bb0915b112c3d6489f85061a22447c48310ff3d14080486188fa14ea193c327190d209e1668100901b3e6c0398c1a8d430ffc3508dd08e570a0c202848b0e563e6a3f9c2c91df91f8e03a81d68f5b122c3958f188d431a842454751856a426a37dc0930d11129611e8115036a41221c3c07101890dd617082e308fa0dd2084c5511db1004e3a887f30f5a1294430801304623e4c3f1401b853e154c3234017853e3822009c7f30f5a1bec25288610506002c00d8017002604243a88387111e115406e86990d1e21fa3f9c75102121bec76c87670aa616ec3f9889f104e0a1c07d8861048206a440681150552077c71182ce913f3d143a8438788be0e1a434c267181d1d566fb8e0d07911d4645d875110c20a14084875510d221fc34786ef059d21fe08486fb05c20b7c437887f0a320d32437c40700960322434c751048a2182420c3191b9631fa3eacdd1011e3f4a3aac2a9055a0aac40688c109721f523a8c4a501f61eb2084c1090f5a1d447a287548ea304243d688b5117619cc3a847558542118c00d800b043f020c072410981ae006c005821f00fe042210fc8b5094a218433688c10ce622ec06b821f0eaa173414d88691e8e2102434c4a510c222d433988bb04760a9c14186fb1fbe110c41cce3501b9087e45a84a510c219b446086731176035c25288610df6006c00987e302020b247b3821f1dfa21046778093113d1f8e11d82411082209c0de8654821312944308283046204241248841054e12c616786ed069f1a5c7cd4109893e129c17082df021218741a5851a821312c424f84a7095a2f6437d82e105be20e468f8d2302121f8c43f83151a4d042617082df02120d3c43f48398962127c25384ad17b20b8416f850b10fe0d3c3f1c4a510c208c414183f7081e093c44f86890cda023c4608f670fa912960d784a500011eee34d875f8d7204540b847558036002c03e44a5849a035c00d800b00fe03dc3ea87550b9a0f0425281fa8eab069c40682b50df622ec7c486951c2606bc21b8493113e1d4e15e8efc8df71bec3a982e10bd11d4e0368075104e0a64072475181f621823a7c2a101c91bee03987ac8c570a4c315465788be3f7a32ac5cd03f30a6c0fc463f837a0b0c7d7431986320c9c1998dc48c5706f412381f88b5706f412382bb0449166e1618f6a8b2701cc851438785c60b7c1c3453d88b63ad229dc2e105c60e5a28fc89b115a1f8c3dd887510621134155909a8a1b116c3b0450388ba123a272c2e105c63a0226cc66710dd135e22d84c188e2123a18bc31710d219bc46643178cee0c5a25ec231202d128e23c8440892712b4253849f0962124c5ec8f751175124e249866b0cce231a249c8cd0ce2234a18bc66b10e9042608482e105be0c5c6448c93062a326218bc2e105be)))) (q (q (q (ReplayFast.packedGroup 6 0x232646488cf0cd6230a464c6710cce2322216c42d085e38a2686c57b1e4d338614b8ce090e3343468c887082bf39cc280865a808b01140af4d7f88a201dc1e44d3f847a21ba699c2a120b5001e0038003014d13b627884cd09d9348e69182289a2b025c0f341db84fe076a21cc433087121ee43d80b495470fe455140db88a2036a1a2c32b0689057e012815e8ab70a7c2ad4cdb8b42420221ac2bb086918fe124863e9257300c4954bc3804a2f0a2a7c2b70a9d074614381d083970a340e54051855e0142665c6311e75063e129818e83b70a9c0ed485588ee2152017cdbb005d230641888c08d7f0abc35f4cc384fe41e2443c2c3110d313e1488ef298430b247634bfb846236a25f1c29f1f312016161880497a30a5415e88a8970b070c2dc48a997f639ba452c5d5042d228614c8b988223043c0888633057a09ea42bc63120a11e563ca885691270aac8298b8a90d308cc0da90628ab7043c085855a90970a7c0c3484784661c0221cc43907260faa2c9c6770cd621c20f8c1f10b25204e68a88710cd621923fbc10d02163084661801e8faf0c145c247c3855a0aa440947b38c2202d22adc55b030d1e96141845501b91e3e0388c1a8c13182420687a50c1211c43c780b51996099c14b87b30f861fdc69888930fae211c3edc23b0e011f5e08681110bf6089a3d9c0b50f4a332c14b82670c123bf43d986690ff11ece05a87a519960a5c133860908e21e3c3348efd1a62225c805853900aa091466347a58f4a1eca3e1c2ab055a0a9c3ed88cf17a2211a3d9c60908e2004400c80b5049203e40508bec8f4b08c4304878f016a09242f9860f0f86211c153860908e21e3c00480191a621ecc03f87a48f8708c42388009003219a44258d31054e225c03f87010ff21e96088810b1d8518263d2860908ea1e3c77080f910d2229432585d50f8619cc3eb8bb11141229613380b508ea3b843e1845700120064088810b00fe07f42dd86730fae22840398ba090f711d44528cdb10f522960048019021622a2434c60910d22292454c07f0c19229605a8009003204440858ccb00fe07f430786de90f7332c00480190222042c30d8be28fbf07f430d81f48c1b185430681fa8f8f0ecc3aa47a58c1222943c7828316fa211c153823b01f221ea304c0b5095204340088019096604443d286090492332c133822501f2028a3d2c0b5003200443d280a70f1e043408587c7108e229446785db012634cc69f8141189d1f1e07c87c70cd222a442587df012611b46b5c073213921ee29d87da8f671fdc38088928f4b0434124887b04551e3e3d98d7f0f5e35ac07c878f055619a43db86df0f4a36062ea8bb09aff19cc3d94d71852e061a6b5c6750f5134b615085929a5711a47384cfb81a233ea5e8c2c1021a044404f8bd09a3b117c81d47c385560a9c3e14d198cce21aa68ac6770cde2322686c6750cde233a67dc633059238a23a7c4630e9d164e00480190b2533e6338886499af19945ec4b778a322dda657c1b50cfa1a8c73842eb85d634b23f5ccaf0fee1fd429887ea995f32bc4618535112532be29c8533112130f611e8d1c985b012c6164c2f821a042c61e8c2d185e30dc0a18d18987b04340858caf19f634040a48c3c995f05040a78d0d0c3a342a61ec61d1a0521ee0868011003204440518fcd014d213629c8b6e8f2b1e5442688ce90af21ac432866510e1213633688c29057176c73e47a59df61e923ffc2a705521ffa40ac57b08751f2e2ed8ca28f8f0aac15687de8f7f0ff437d47958cd219cc46440b581fa207407e80ff01f21f2c00c800900fa02d43ca879b0f1e1ecc155844f0b7e2e8433486730f4a1edc77d87ae816b02d440b87bf05063e7415586970dda1f1c40a8cd7059d1f1e3e5882b16fa19a441640b58f960a246fb86970dda02d42df8caf10d640643ed40b5894212cc3e585d30022006405a80a119f221340468c8f0f8d21364198241049e345205ac4511bee1a6438e8f050d2a384c5be884d10d6215c3e38871081a144469580b5187921366fb86970dda0a24120900104b20b3a3e5c53d081a10441fb87cb002212a418884a100120be400c808301fa30cc40ec07300ea1e523e5c81d10f601d407f80f9109a1f2c6b4c2410fa934860478bca9a33187461c4c33986635a4690832d1a3135a618d83211a3530ce6198c31062a30d26b2c40705d235061d883c69a53101c4064d23810e144268ec08d1a2304ac69a4cf18cfa3d0266bc2370476205a665c009003204440858f78997711d477c4caf905609044354ca3836a413a135c53f1946393421384331c7209ac2954ca384ce09c471c842b0a55180e3018e588c0318045eb4c8f84664192642c27f190708fc1674c7f808617a2057c0af188e350405c8cf2815f02bc61a80b31a1d02be05780ad18f531f623b83050acd306e7e88f88982f18b422786e0982b115403980db05d21a6c34c870f0e3a0dec21083c6978b2b2433a8aeb15922684601892b178a2b94605cdd118131a8c603c6971f392f1623a85f307a62f12602c2ad05522f4c5794c0381fa2bac07d8ac91086301452382a90cde19d46018af315e2268444d846305421d9c56e80e50b76172c223806d17422f7c5724c0581fa2bac07d8ac91c8219bc5794c0381fa2bac07d8ac9108619bc33a8af31fb62bc2600c44d1f79) (ReplayFast.packedGroup 6 0x218428686730fb921c639486f290d7210c3da481381f2219408587d9021603f43c8845110460b5c16e8f9d108601cc34c83fd0e3a1f4440983cc90cb208c08580f90fc2104475a845b0cd21f72430c10b01fa1e44411885d87ee210a42ac093198521462dd83c49097116c24748479f2a0f6a421c2d705ba11441d5c07307563e72419c52d0b5120c60de8f62904703fc08580f90f91042e085845b101d207623782b9086e0ff441147a5886e21647ce87a6821720b408584110f4a205c4558475091e10ac1cd857b01fe228c3398858902f11b406682dd05b60ff460b881c821720b420887a50c5a033416e82db08de205c047844f0dc61a5433d810b0f4d205e23782b908221e9431688170fdd20b62088471091e20a618285e88fdf033416e82db084a1aac07547a588221fbc4538471091e10a4215845908ba22543da807301fe21b415587a50d2a1e046158ead103615a42ea88d108de19623f7c4111d6a11b422183fd082a1fbc39348238d4a1a0c20a481d8e4e105240dc5f31d59205e2218eb4902716ec2f98b64901f104475a480985ba0b6404a83db0e5a1aac5c5480580e60f1a400c46d082a1cb435582a10cc60a9421b47ef88da105439686ab019a1fbc12e84368fff0fdc16b82dd078a0f1c2dd80730ece1e9a3fecda30dc9105616e82d9011e0f6a1e5c3cb082a0f3a3fcc29b0b9a3d1a3fbc2ad0c5e05641408cf08983103426041f9837a07e23facb6d1ee2328a3f7c2db05ba1b823f5c45b0c361854324826700ad1fa649c893b0cca24f23f2c9e90cde2782004c2bd052a117c00447bb8f762cdc3388b3c8f8700b463447bb8cd6199459a47b781f226fa3d9c07500e624523d7c4cf0a460442004c00911511ea60048bd08f3f002468a46038012180a3cdc00916f11e560048b948bfb00242fe44b5801212d23c2c00916fd1cce00487848df300245ef466380122eca005c0090015182600488c080d7002403545b3801216ca03cc00900f117be0048cca8b93002444d40978012025a2c9c009110d162600486628b0b002443a4571801216122b2c0090b11156e00488608a87002442a44b3801220c2136c00904d912be004881a89530024402421980120862250c0090ae110b60048542877b00242f74085801202121d7c0090ff90c4600487e885f300243cf42d3801217220f8c0090e65044600483ae803b002400e410f858e0b0c09b410d848a1c02085c45d1d6902d6639814f1b7d01f6780807d1b7a0504652407d829e050c6384019822a077a008c27f1125002625784a100fa02d4004855d0abe06ac0f8879515d203f443d4009816a18c4004801102161ecc00c410b85a20b4c7144019895e12a425084b31026164c42e4011a04a01f2004c01100fa042c318852d0942002400c84b308fa0be463e82e5006e084205ac07d00220024811807d0b4606bc0d684af094215946868b6910e101f603e810b01c610bc22f80b503e20ef41698110816b002400884a10216038c17c845f00fa02d2085c0110942002417d40b5835e21c42bd8fb880fb004425080091d26038c17d401180fa02d40d681af021e10b40088483021a042c07e86091b0a21ac3f28cf90a7232fc66281411849004608780b5035e01f4254801110e215ec77d85a90a320c441cc442d80fa0e2a087c07d1db202d40d781ad03520e2c087826704fa0a6c607855b0f6610b22adc8510f361f9467c8801102e2dac0ac87ba885b1f0c216866f112e1edc3fc882d0a5308fc380442d904608fc3f7410f80fa0e2c76c80b5035e06b4086810b0c8e38e422d84bb085a15ec2d282a5021e14a43378bfb0fdd14a6086810b112e1edc3fc8bfb0e01043e086810b10ba33e43fb8c510912186c6b340b580fa02d41c5810f05a20b4c2168eee821f043c3d98528821f043c085884a8a533b641e0852910ca21443f28cf91a323342294c4af09521284259855b0a5239044098593917a19b45ec455b911619dc44845298ab6203c45882a910263a14294455b895e12a425084b30cee20243d488b517c114a63fa87af1052211c42140b580fa043c085838b0a521e5446181f11c8203f430480b51b0a35c46c1452985a606ac07f87eb077a14a408843bd919212bc25484a1096622f466b88b683e312bc25484a1096607c203ec4af094201f40d581ad0ab615743d9807d035a128425781ab0ab62e240c281a30a5a043408586f910ca200442e8d190b2600dc00f88cf106604ac6358db1029e052c6da8da50c3a18646d983bd1b711be625084af0aba1be440986771d0a1ffc4218239103a118c3d7883d850612c240ec6491fbe16ec4148c8f1a5a1eba37cc4a1095e157429684a909662f6401b866d1c5222f41618cfb107a1be43248fdf0b76208c6478d2d0f51156e25784a9094212cc728855b03e3230c42e8bfd116d01f625784a1021a042c6cc8bf30aca31440f884af17e612842b085a309760e640d7807d0ac91fbe3d487ef0e02222a03ecfdf0216043462884a90012004400c807d049e1ecc080849106220d4c1fb881d185d07c63b382a103e21d3a6d3c0551c7e2daa6ccc4af0942390c22f84bb0b46157a6c2c8510c12222a6c1c8650f361f9445a88009a33219442e83a510a133e63f2879b00aa2142461c8c30cea33e2461c86b0cee230a467c633058638a2438c8711fcd)) (q (ReplayFast.packedGroup 6 0x105430287a50f2219ac43347a58f3a105430284670c5e0b5c7a281090ed219bc40c8075173a1e5a3c8c6050cde1052302c4150f3a03d407d885f01e21f4c23780cd0c5e0b5c16e82db0cd222e43368767116616ec08487990ff90e4e3028f5307260fd221ec4630f2110563ce841501ea10f43d887b90fb21e9444e875310bd1e963d2885918ce19c445147a58ea619c43d247d9914e1d4c43647b981ea1ee445c88a71df619dc46247b58f6a22723e2c67311651ed633987b48f7303d43dc867511391ee633980f50cea1ed677d88b28f63105407a88bf0f3a10f446880fb0cea21ca3d3c06d173110f621e8ed90f4e22642a888cb0f6203ec43947b181ea19dc45f47a7854210f407a87a70f5222744448f250f691ea63b387a91db11e9e3b38ed9099e1be407d8858887b03d416b82dd05b60d8c3d38ed90ece14b42dd87990f621ea444e843d11451ed633b88a28f630d8c3cc80f505ae0b7416d88bf119610f61e283a5087a1c7a3d4c4cf0df11e9e1b180f505ae0b7416d8ed90ece0c4429687690f3216ec1e2871f0e1e0de43d3889d0f4222fa3d3c3a10f4e0e0c45547a78f4222143d1c40f1e1d1e862bb82f68f3b10543d380f50f561e843ce87530f7219ac0d787b08f4303d43d5866f0cee1ee477d87b08f3303d4222844d11191e5e16b82dd05b611143de418f831e0832004c48100111e4e23e80088f2311f43d447698e9e00b43b482fb09a234ca25cc61b0c91105625c80f5082a1f4c3c1c0f10f5507e612481f88e0f03c43e444b9897211ac20a82dd05b21c1c3928bad07b6176c04387930f0603c433787c88f071e443c187988f270b3407d87a08e0f111416b82dd0e320f142dd866f0cce1e843b387dd01ee21b2372c66f10d912e620a84b90f7203d43d5844508ca10543c882d705ba0b641e985d5175a1c9c341871b0e7e0f1c24580750f2e1c1c3da829b0b6a1e8c1d286e48e0f03d43d586710dcb0efc3d844b981ea1b9425c8707117e1f8433a87928e0f1c1c07a87d30ce219d43ec8c670f911c1e38386710cea0efc07988668e0f03d41df88b30ce603cc42f44b991a21f7407a88b905ba0b641e985d5175a1cb436e80f310da19dc46284b91ece204442480930476083e095820e8dcb1b9438380f10fc11e4e07988728e0f111423282d705ba0b643b38ed91fba16ec26783c50e321c941ed809309521f12372c0f5117e3f743e9441581ea0b7416d80cd10f611b404784150e5a1a0c35580eb04ba1b94222837b8f5603ec42f40f581fe03d2085c2d705ba0b6c1bd40f58e0e1e4c42c810b109e0fec16b82dd01ea1e74065845100e60f1c38c87231c261a7c40088730cf622bc06e886d0fce094422d8be3086e1f22400c2dd05b618bc23586e281eb1c1c3c988590216213c1fd80f50f92207440b8873100221b224fc4150e5a1aac21b82b51c82200a1bdc44d06f6127c1e348058a5a16ec40f4707881a1c1a3e6c2dd05b611444db88ae8e0f03fc3c9870710e61e9407f87930e0e21cc286886d15d2214c07e879d08aa2014085884f05ae0b7416d853106f21c3438e87cc90471fcc3e4480581fe1e4c23888051a62214a402c0ff0f261c1c439810b109e0e8c3d2cefb10cd1c1e3c9810b01fe213c16e82db0c5e2ba442987070746219c07e80f90f3a1e943e4845508de1b8c34a8b6b0fce39dc33d886c8e0f03fc3c98ae910a618bc085884f05ae0b7416c82db01fa03e43ce87c90196115423786e10e0e012c203833c8f9b101c40247c19f12115c4db47a5819603343d0c79d01ee1e423c9c0fd0f261e843d288430f451e963d080fd08b21e942608843110d1e963d080f901fa220a3d0c7930f42042c22c840710ed1e863d0847107ee123a3d0c3f70f26042c5748877080222223c9c0fd0f821e4c0858881080e21aa3c9c7a10f2620523d0c0f910ea1e94411810b0f9a11bc44584070f411f3620387cc91170a0c065844d0c5e0b7416d86e30d2a3e6a3d2c8751046113416e82d70c5e0b6c44180cd08de1b8c38c83c50b760f1c37086a30d2a0ab43c987ef059a210c04687a500ea1e643cb85fb0492188a43ac8230f72210c08584071109208e22e8eb50f2710343c9887511560fdc43d8822910f21ec3d3487581fa10341fb887510861e9a43ac87501fa0fdc43d83bf1107210c3c848758f820fdc20688a301f221ec3ec486b90861ec2409c46f0dc51ffe17a82f3000641fa3dece63078d1e4e3ff86690f2610343de80f910251ef631782dd05b6032c22a8b6b0d2a03e4371846b0fa11e4e1fb87bd10861e4a3dec0fd10d51e4e3e087930f6203d43ec47939cee1ef407a87928fff18bc2378669019a0fdc16e82db089a1b8c38c840d10f61ffc45347c18cda1f0242ec5bb1a65207e1bc849f07891f0607e87c106c6207c42e887490f711b420a8e6b1ba121d63dc87c106c6207c43a86730f6921d623a845b1fbe3b8420687970f3200443d347c181f21f04409c0fd0f211f063e08812904703e43f047c181f219cc3ee861116fa1f043e282a710c9207e339866d104622543d1889908b618445be881f106e08cc0da801111123bf4133906f0c91208e33682ab104623443dc861110ca20ba411c10b0a1a208c441486588aa218614182411c6a2db2411c40710d5042e0858864902703e433687e08217204c411810b01f2) (ReplayFast.packedGroup 6 0x17dc41ac579098908260958208905f26cc33389b0811315f404448259046276c33889dc9047199c33589d89043003c001808280c7005403181e8903f29b43358a708787334c66483c319612076709819384fe20720c7c07510d103a6154808d031e064c074481d8dd6320a0c9c6a71c26175436186eb0326196a2f5c523073509ae2bd8c0f0dbe0e0c13582670bd6086417c90748be3410410c4565a0821e1479585650be241da40cce4114a1205e2318216902717ac2b2481180ea0312386c0691f951c0e2ab85470221087638686770cde2d6207ac47d043a192c09f85590b9e03d224ec49d0e05202e5748b028f2f0ab43cb480992aa19ac4ac48078ce225520bec17d030209ea401c0651ca51fee14182ce832715a40c9418f855608ec04680e90d4e1a9470986c30dae1bac0c747f18612007226dc2ad05562742014c2ab09b5002600480288d030024340472f80121cba3a4c0090e911cc600487308fdf058404b47ed8ce619a45ac47e785560aa44be47dd8b8e173c25947d986b633fc22082e71a811f4615887cf811a35aa3e4c4590f6b10443b047b188222be23cbc2a914e1064e7a581928f2319c433a8b0e8e1b2c4c3358b0e8cc708f47c54577944a19ac51044db854e267224fc6670cea2c4a242cb110cde2d6a216c9cd0cd627421f0cb5b0ce22d621e6c08d11a50dee335866716ad0d2614f866285bb01d40ef42dba0820b5a16cc4050f590b5e23e821c84db3d84738421d8c9617ac1364067843a019c02080a6842f0e0c3c2410b8dbe15ec2f58383085a182428a85a881eb046c26d400986f603d422580cb05ba0b6c004862f08ce1b8c38c840505b10026085800906f6234410b87230d3e19ea10bc00902162344316837b042e01cc3da421781ea0dec24282d88217042c34c871d01ea10141a4410b842e00241bd80f508960b5c16d8df7021620bc1e0824d1fbe1734296845f11322dac3fd85532082151c46583a506f21c3438e834907ee0fe4311855b11550d261bd80f505b301cc3c8410b821603d210bc009079a03d4439810b8c5e119c1bd80f501960b64039879680130f3407a837b042e19c400483d10ea63bf417b85f30fb209bc16388030706172442988b50fce41043c280778df23b2c3ca400981ea085c33883cd06f60f8415e80090fb20b6403b8fdf078209342e68bcd084e117c04284d3111241040fd83a50fda01b402a810a85b3101407a4009879a085c07a867107fe0d2400480f505b20e9424f87dd10123a14424449f9d0a17243e78809106d0b661f08009114a0b621f0c349001221643e4849f07c221621a4c00901ea0f4c2ea80f710b221b42bb834905b115de07a83a50b92214a1f0c3ff01e90b661bd80f508960b7416c8bf71759002607a837b08ca11a43ec83e10fa221641648009070239041368889100e410445a87ec87c31d4c4114217842e15dc1e683bf1df6319c36f88590f9217543d842178aee0f341bd80f50896032c16e82d905b6219c3a988a308ca085c2ea809307c21c9c34b86e104ae3e6a3d8c0f508ca0b7416c87b0842f0f3410b88668aef3a142bb47e18c4214545c281108aef0f3441a8c67108902a62fa8ee108621f840548ea70aee15cc17c902d02211f860e18f348fa717dc31147cd9052192203bc077104118163188fdf07820a6c2e68429084e152c29f8b8d043209bc2dc865b0aee0be203bc0f506f637dc03b86990e3a1e422adc5f70bda04421e6c0f506f6101442140f586f603d416b82dd0ab622fc302885f055a0a0c2288f9b00e6210c34c869707ee101c38e86ed10fa0f342dd866d116614643148231059d1f1629680e28f8317ec1ba47b586f6032c16e82db0f8118161bd80f50ab622fc31780cb01ee1f4c23787cd03561fc22adc0f50fc203d42ad889d0c0a1f4c23683fd1011181607a860511720f4c2f582c906f6172413683bf1c82223482088b3101622d43f847aba0e6303a2adc5f308f203d43258bd704de099c15e82c710be202c2ad80f50c0a22e4324842908be16e4446864706f603d430288b90a5a369c3f885570f29156e07a837b0be611e432582bd10be198441f8bd70c0a22e42dd8c8f0ab620923ccc57304d51e0e2ab864e8c0b1e0c07a860510be0efc3e2478381ea1f4c302885f0f0611b43da478381ea181442f82ab06f6115c31687ef0ce63a14459883f1df6025444e460586f6115c31680cb01ea0b7416d8753113a03dc3e9846d0dc21a8c07a8753113a3a143cc4415860a0d6c614437b81ea181420a837b07fa22721bdc60501ea1e0c45c87ab117e19a41bd47ab81ea18143c188b90ea63bec3e2885e8f0703d43028783082a101c43e83fd18fa22723cccb8b107d1e0e3cc860501ea1e0c3e987ab1022204c37288be9027033416e82db0c5e204a408c7670b760b5c16e8719079a2006036874e8f0703d430287828ffb0c243a547e19d0a20fa3dcc47b075e03ba3d8c095171639ac1f047a58baa16520bdc17b16e91e7617b8ed909f61c1e15082f70b0a0c4429087328dcb11f42318631019e1d9c76c83830b8a172c3d786f908820b94032874e8c0b101420a434987f22162176d05f06920bb42594415882a1814333879d01f6105430286e5082a181433787068f230b5c16e8445078d1c1e3c8806d082a1814233862f0f3a1e5c06687068f23))) (q (q (ReplayFast.packedGroup 6 0xba405685bb02f615d42bc835f10e601d41e383b10fc208c443740ad810e0f141e583b1015a0fd417e833c8633217c58f8acd0bf62dc458082e9063205ec1af88730b7e01d41e5435f8bf63e1c12484b30a2a18820bdc5fb16ea363c262817b06aa0d7c3f083790c3a20ca18cc5bb0a3a06b4506415b808a3e84004815b1dfa0a9417b8661079a0c62217c40511a50c6656586710af62f120adc9b10ce23bec4d7404582b611a418c804511321114202848b0e7a1a5c44d8a8f1e3224cc1c9c767062215e4303404582b60c64022866b056a229c3b38ed90b76172c2e2852d080a035c223846911a6122c043808d0e7a1c2c38d8393062212cc2fb84c4872724ac600839315f9011615a84691616111c02287671db216ec296840511a6122c043808d0e7a2b34385871b0bf630045b88b00808b11dc49e840508d2234c3d68087011a2a64566829b0b9a3f7c0de82490bf610a421782290c42419c7fb85e7008a0fd23cec477060a3c843a584b507e91be65b58a0c8633056c15a8661088a0c641e68ac286330ad43d48661063116862e586f88633101423488d30916023439e869700ee22fa0adc0091352111c18c8f0d136619ac4d7840509161cf434b871b0fca210c0ad89a70ed21e8c1884319801226a422384790cc2265c2f982f71dfa099c2028d750ece3b643ce8f450ed216ec383898909e201d411b85a1043e0324207861b0632269a453c0091ae9228e5b58df71151210e17487e51312056c03a87670b760f3a3f2cf4d1e8a407a300c4b30a850e4e1828d8d072517be2968fba8b7b120c16cc57b0f3211e45eb82d919c513767388ac285b3180413385ef0201056e46e8b6d1311002600484910fe6056c525866f0cea2d3c22382d9146222f445c415b80121fcc45580090fe621b416c815b0cce1374078893c89bb283426cc539051e2dac02a869b0d723b7a0adc2d900121fcc078815a85b300243f9815d835a217a0adcb09163e24ec50584670115002600487f302b619bc33b8a6914f6027c3f2840501e2243c44d805500e6020460a8d25081e29820adc7f3001219dc33782a901e212440ae82d911360204421883d02b6093c68742d98552258c5798a2f0fb62d320aec0f1053e027c4b18b4d088a10147ce807311661a6420d871d078e0f2417485bb0f9a2cea0adc075124100260048a4f0fe62964233866b14aa027c4f0808b01e2241a045c447114d002600480f109221fcc0ae889b088a02040ad808b16162a3c23382d882b723cc49e8923122605643178467056e0a1c0da8075080a2e7c799848a8117230434a86970e7a056c506808b00aa107c26c42eb8c5e0adc0ac82ea82bb226422388a511462dac45a8697163a1cf40adc46701231014245408b81962b345068a99055e05641468d60801303c424887f3013e226422288a51186032c1578405118a227411b87ad1e3206d403882892092106c20f84670d2a1a640ce871d02b605743448d7f078e024404585bd05d2002458084dd0a4d23161e08f871fbe1c0c18685e8913b227454c48c3959219ac56648c196d62db44f648bfa11e248a45ec70110c208ec45b48b981e2259245bcabf076e2bd2459c447035a22c639589629157295c3338a58915328cc7a689e0914f015426c48a5927219ac49e48a3941219ac506489d8cd62a5244dc3c11f0e3f7c2a584b309750bae14680cb036a0baa44ccb070cd62c2a44bca2f0a6228c2093cf870b9e0442015c12700561d3a44ace9b0f351ee66cb88771d51181e2e285cb0a850fb62e183ed0b8640822d0c68d0d1e1c6c39f8ec90915149e1828d8d060a11dc79088290e96149a2c7c081015d0fae29084f10b42163a10fc3f107d63ac410f44a38c66128a04cc44b09b1013e6c380990f720d84027439388ee20a41cc83970e960fd41c986070a4d224e555867115511eee24187bb1672199c59d45ed8c8e17b431140d58852109c06a4891803e224463d81411b4922460a58bce911b12646c5488b8bf60eba18cc3191b9522263388af4910f3aac721488586a20d2c09f82fa8a4f149c2c748839d360fcc2e98ce90c41220604387c090fb10a41d78dff07d521ee4c18671130121de1458289127521d60da807120a921ce54c8667152d21b6584866716150cbe19d832f190d21ae20488d2879b10141e64869880a01d424581d90d0e1d1a03bcefd04de0bdc2f9807690bf217c33b866f0cea2d8a433c5870c01217e42f86670cd62c6a42fcb1d0ce22c7a03bd04100ee085a42cc9390cf62c6a3afc75f160119562e686551fee39d2429c5cf0a2a18a2427ceb11ce920c608d879489ab1c0c1e0402f85e613540174783855a0a9c4d24609931237dc46e4415953237dc49e42ed926237dc54641a5881e0bb204fc1a508ee005c820801b0852171430484b30bee143c186850507ea010404f813485db11dc182851905da10523afc66715fd034e0698fd48c1f0a7c2e587828997132c17d439388f20e4a2acc675169514ae23185f70f090ede1248830875f10a472e438d8a560442187c5590a92044213cc38904f20e320fac1fd0c1e07d2035c30f00d5079601281e4864f3c2c1a283271bc9027615682b7212d013e04e83af0ebe013a10fc429076e087a424c5130a2e0442422c30d0bee0fc2421c23b04822a2a2f6c5ed0e0520fe1da85b8906f) (ReplayFast.packedGroup 6 0x35c04082b5118a17ec12588c9015e021c21748c98f3a103c3eb48c5880a11a446283a5157a2bcc03881d6918b11a446988ad011a2a2a453c52d114d1f8607d892e85d7035c23489ff0fc21a540458e13074203ac1758ad6912b01cc5e4487586de122a411c0350012208c45c8753169a19c45a7482380121d4c45c80350356208c3388a2f02b214e4147887510d72dac02a8fb690472d8c51888b501f625923f1c4050fc500d601a82b708ce19ac333800911722d2c20281ab143605644118add112a3d7c3f186a315521a5c7a288af1299208e31782bb01ee17ec12589c501f603344a6828d119222ba2fbc9170fc624922f7c3a110d500d645c86510e82002401a88b90cd603dc07d85ee89ab17dc26a45ef880a23142f783a115a6250c4dd812b047a023481e82530d1117be233848b0e761cf439f8e130d2e1c2c38d868f0bde3d7c4738823137517be4958ad316da01cc1748a87078e17bc1e048c5880a0adc233862f057617ec12581ab118a0e845098943137605640658b6b051a232634a819d1c2606cc69148c589161cf434b82d311a6021c05783750101208e0398d3e806b22e400480351046119c335866706be1a5446280fb12c12316335866716d622fe0d58a2c806b19ac3338035104703dc411403596720e84233840909161cec70982b70ca2234c7af808715e217ec125837504563a8c01a48bd847a031245cc1af001122c611e820e91530adc3179086914f16ec84f48a396da27ba44ac0f71389220e07b89c890ef03ec4a8487581f6258a421c70f1bc520de51c8f19121520d607d890e806b220c01a483396d623a240dc0fb11d513f627e8c0c900b24145b589de86c3171408841e986c207a22fbc30d0bee0fd23f2c92b16d627f23f0c92f16d627fa3cec3a1074a2cea2acc97516d623aa169c97116d6239a022c2d317dd00263ce8045001219dc337867516963bec5a744398cee15621c9c23b0d1100260048393008a1e740048efb0872226c222866f155a21844a8479d86c61e721f9c3f3112907ce144887483cb07cc0f247cd881e206a399c2b30e651f2e42f8e688f5b09fc43b478385561e0a3b6c2330ed91d6e1ff875a80a308f4028473381261f2a350c3110e6501de23686a080131e740228009091219bc33b8b4d00ee19842d087f314362b743b389c5050208ec046868912991ea659483a716991e8e15482ab12f51e7600483a5074201141e88483090e122433786750f3a1e8c77d8a61167a226c552824100ea1ea44df8bcb03ae021c65c8101106a0c423d4cefb154a090415480f1107a251a3d1ca5d16762ce415480770cc216845098ad30ece08ec38089428f3b0c142078f49078a1d0620785279e42149c27c87d68e0b0aa415682ab13091a0615482ab130117861538c048b7b0a14141894e88730aa41568a68808b002402284390b7a2bdc1d38b071df621b22dec009087201141d083a515fe2bf477d8667160110e6207839f008a217c1e2c40f0be61f5a1cfc3051e910d7e15c835e815b01c484e4045815a0e4c0228d7486bf0c1423b8e130f0203ac0438f210e9615a47b683f485d7021c414879c813f1a043824045815a01141758a4f16160adc317809f1406056404f8a0301e2124444d893315862a3c06588af051a412a175c0ad008a00241d0809f01e2124444d8319149a2c04560893114020bac5464319860a103c7a4430b8b9a3e1c1e0861f0bee0be2056c0451132011400480ad09060e841d28afd02020b6620787691e7905ee1e08fdf01aa3a7c798415b874a03c449c40ad913211ec1d083a515fa0c142938f21072e13e42078438808b1fcc2de80091dfa099c0568b070742011457e40ad9dfa099c1d383a515ee01162d087cc80130114056866f0cea19dc0048a7d1df629e2004c0ad0cee19bc022800902b626145348a7b08d2111c202848b0e7a1a5c385871b1f3a243c3b38ed906221da42dd852d0a1e3004530840f073d056e0568677008a00243308efd054a11140ad82d90f420c44202846911a6122c046873d180e24120adcefb130102b60228009149e25e40568a570cce19c452c8efb14a902b62348447015a296433582b914aa1014469848b010e023439e8a3f0d2e1c2c38d88a3120e1d9c76c83110b7614b46008a4d081e0c2c2f040ad8cc228fc15883cc808b0024022866f0cea056c18c8b4f13ba101433a866f08d2111c42f82a911a6122c046873d0e821cfc57a870b0e361c2434780870bf62dc459e847705d202b42dd817b06be2afc12083ab80ea21ba18cc15b055219dc33a83191df619845a58af1088e0f3218ccefb13b1056e33b866f080a056c18c83ab088a0aa446980871aea20dc18843ab969a111c23482a911621014231848b1fbe1d1c55e83798dea321218cc9c913b6111c20283190916107420d8379075623ac3b388051db10de617382e916ee26fa18cc2a90e7a1d1c34b86f51f3a23ac7a28c851329056e0ad8efb0cc20aa422282d9880a11a4469848b011a1cf4603892a82b7120c16c86610552268411d83190dda01dc0ad897086331a5c3648f9d11ce1d9c7a285bb031e26420adc281059d011600480451f42056c786886d105e101415a88d30916023439e87410e7e1c2c38d87750e121a3c18c433d959a199c565431990be11dc04383190cce2b2c2fd8b7115fe)) (q (ReplayFast.packedGroup 6 0x214202cc009035a011407d8059088e098423182a106223b643b381a90a5a16ec0cc842307862a6452c80750af30ad45d0442392d226244bc828720ba056438f86b910690f0e223808f05720b8c2f786a30e3641741838a8c84c300240d6804501f60164467882310e609844268b1e84c30b8c352868f10e6090c03a896680b32ca45028a911db21d9c143852d0b7601d40d48a5102b20454121805884af05642114179847a3442022c1ad00122e1407b8f11173a01140bc8fdf16fe095c49e89230bb6024c70f86830f0e098212bc2570df22b3434a80930e4a2ddc551425787fe111c317897b0e4e1cf4245825716d6098e34a86990e3a0682130c58f0b15095e4fc85db01260f520bcc045001206b45c280f71e2205e449e891304ae248c2ed80930e661b6c39483d484af23cc48982870c5e0ffc22382c104ae11fc08a824301de01d404380c50d1a1a4c34b86c90e3609845bd425787fe111c245873d0e361ad448988f3022a007c373876519560ecc03a886907860ddc1e3417987fe111c46086970e7a122c34c871d0d361ae434a83b300e606841e3862f04c6095c1b6836f141a2a6408a8178808b00240d68b8501ee2e747888b13126a28145b586950f021ddc1e08fdf16fe152c29f8429158a0acc25d85690af212cc32c85d500891dde00481ad170a03dc49a8a0516d61a5c39e86990d1e3c442238a91175a122423f8071094a090c562877701892eb622384830206122a5cecf11088e233c40d8b2900aa0a341ff80df0d2a1a6434b871d0e7a122c5ce8b1f173f18b40d04b9d919e0ffc2238055051a037c34b873d09161a6438e86950c5e068606581a0972b04545c4c24319f92e160d78d7496ff0a6c2e683c1049206f47df4b7b9182244c1d98075082e10925bcc2e312f61a8a419c83312e52dde17e85e88eef021c3bb47ef8b7e41720f2c29701a20b0412481bd1d7a3fdc0fb8edd1d8207941de87ee9653127c58845ad812616b23d5c5db17611e3e15a81a914b116b611b878e89ff0a84231857b0f5638e436f85ad05f213fc1cc49df91a2239a13ac0d119c209244ef827495530b346ba4a8b82d200341014a5d848e364a518ca0b0ce228224ffc293014a129c0de82471ff12466039807512311076223873b083a384c4718d2b124d0826157820893df0a5c31985cd078241042a38b8c93d7021c10149df8c660a5c5c781610232025c10149a5921a19c448548d181960ecc7cd80db00e62692441c1bd0582034442b8161052e3b744684731947a3c6448741bb83761cc23f7c7ef16f50dae1b5888293a309fc08a8ffb04be07624dbcb8f04921494727827483f317340fc4209847a08224d2c3c704ae3cda4cec5bb1f2d1d6e03a875a92f71c6c34b83ff088e0ecc03980db1e2a0dac1e3496787fe40da468c2490b9a3b047fb83bd012e01323f0cae70ce22b922c7c5690975107639e858f0839056e3138229044e143c606400982b6002427787e10cde19dc0d48b4c91930ab41538ae0912b090444a47e1801213bc0ad87e103522262451cb6d151d225611d8a828bef10142fb4835822a05ca233c8a311ed056e23387e1112a00241d284ef090620d4421848907420b1407884911f62021c0d188c5119219bc0ad8ac915fa0a343448829046e3f7c54a48438fe61f2a233c7e1112a20d400482c5088e12447d880f1010e39040d188c508ce232433b85350df224f434d80551086022a464c8c91639119e33784670cd6022c49c43e987d20f9430f48cf919e283433a8a30919f19bc3338a0a902308dc40848cb8a6a2c6a130c26103b12326202896315e60a041c948c5918a283433b8a2e918b19bc3358a089173206c33a8964911319ac44448a7857e3a2241ac00909de20d43f0889509061f2c76c87670b8a172c00481a3043615843d7852116e922560d4800891073b4c3a74869850e0454121817304be21a243bc281146120d63f08d74905f20bc337867713b520be4d7866b1365208e417866f0cea277240dc93b0cce24f2402c2491cbd1be637c893c8fc72dac7ce8a0c8e57283439589008fc3069c00447a992ca19ac4b042eb80e60baa3cec4690fc5163e39d873d1c261a5c7388b6d16d627aa20ec6970839135639d873d1c261a5c73887e4885f02341588894883b2db45b5896688372db45b589f6806b0abc776400980121d4c01a435f888e11a4245873b0e7a384c34b8e71100900d601a800906be29a433581af14c90d7e01a8009083622e41af8a7b074a20d404cc405088e026402a81ab13d10d7e33580fb06be03dc4c0435f9216119c0d589e5011622bc1d0869506be297220dc035117205ee0bd8a7d0ce229ea0bdc6670cd629e201ac44500690266039809901b6107420d869b0d321c3c38e817a86ff14d46e1417b86fe229c1e440538a722d8a01ac0090ea605ec01a80091172220c217805310ed10be3a087a880a711a4202848b03561cf40298a1c85d702345e4417b80121d4c45c8035001205ec17580f710350bae07b89db035622d44ba417b8012208c45c8035056a10bc0bd82eb080a234c043808d0f821f82175c40505d505ee3ce840f060a05ea175c2b5052a234c043808d0f823f7c21384291f0e0ad426a82ea885f22e441180350012231446482b5085e021c04687e1049603ec2c748c9874a1e7416c8962918b) (ReplayFast.packedGroup 6 0x120c3e583d30baa00241bd83ff08ca3d9c22382d3074a19c42458acb0e76024c36981a31162295a169c023011600e424187cb07a61754004837b1ece2b2404988590d2a1c941ea40918e4a387a045c0f7004700e40458091004610f43b385bb088e002416989af13560e9423283ff09163d1439e81f913110b4e01c808b0122008c21e8ed90ece133c1508463019e18cc223800905a6158429285230a420d641d283dd07fe023c46982a504f61d3c753819e87bb3d147538a910f3a2b121acc633161e0ffc047847d1cf2196c22082a50baa0ec421f42d38116024440b80238122022c01c8447001203ec1bd838507fe023c01183a50ce2234c15a82059c82295a011c0390116024407d8385019a00241bd808f07fe11942238b1b10c618b41698a09051e3a145648b8b05621a8c35285ef0d1e1a0c7208a5502b20ecc70f8aa30cfa305c2ee820506b2008a169c0390116024407d838500120dec04783ff08ca111c14e8e85014a2b245c582b10d4a234c36b847d1c8229540ccc2b1047a04ac104815f179234ec69a8cb3036601b4127836f0fbe084c69b4091811600e4241819901220402130ca05116a2062048c4470012105c0488261074a0b4c471846507fe163c24588db0e761cfc1d980930e4a1a3c1ee88110baa23642ca84271fbd0b4e1d2844705a60d7e23283ff07850b4e4b688b51c8225f2130c44711ce25c44e682d30dfe135414683ff0d361a6435c871d1c8226041d98073078e0db476f4091882e111c04883ff011e09841d288d3056a163c720835e84c3024423484170b1e098435186970fca0ac423e87a5176102460048417057a15641d2858f01223f7c12683c1179a069c21380851ed2134c448409188d2111c20e80908b1f0a547708f471d4e109c2e58edb1ddd1566234895514422dac34a8e131ce213f67428ae489ab0ffc232844709161cec39e86970e36277a20bc2bd05b50e164d786711361066601c808b033235d21bdc791162106660d58563001206641ff8465088e0dec1c286950d321a5c38e873d09160e944738b9f13b10e16169867110650dee0cc8465011e105c1d2837b049a069c21680a504c21a8c35386970d861f941c2890b11fa3b942b48034870b2dac5168385047a0dcc6a3442d9d4e166c27e863e86f73a141bd4417811e0ffc23284470916234c39e82b50d2e105c338842d16d6069c4f3442d9c82269220bc3ff088e11942458e8509a90dee23283a504c21a9436b86a30d2e111c1bd8e41047a023c41b847d0b2a1754107437b92562db454342619ce210dc15a8bd28333027c0d58199088e0984338895714460154848426196ae25543b18a2083331a5470980999d0a026204fc9cd0ce2273a04cc4691ce21f82045c0390012027c04584630ece16ec04c826101f62c747ef83a5033109860048039013e022c04c87670b76118c223866b01f620bc1718fdf0d462a540fcc71b20b9068603a8ba083331d6c54c409981f60872045c0090072027c202908d088e06640458099074a07e44ed8963145e2dac34a86991c261c7421b825d034107e61d284470c5e07e4473826305a507e6066808f05c61a8c35286830e3618bc1d2844712f60ecc1ea86e10bb6105c495806d00ea07e448e4099888e0984245873b0e7a384c34b86f90ab210dc15a81a70132243a130c44706f6023c15c88d28117423410e842d0aee20245b58055051a022c34a869b074a384c35c8b591ce22b9412581a7103e056476f854f0a5a15a425d8eee833300e40cc81ab105d06660048039080a09841d2819903562c745bc89388a3b01cc15883e0884701c47e843e1847a2f22130d08d088e0664130837b11d60f0e245873b0e7a1a5c38d88d086f7111c33588e712f63b32130c447011e122c469873d04a20ae434b81ab1f3624f20ccc1ab0439027e24187cb01f60024022908d013e209404783ff09061f2c0d38199074a01bc1308a2f14f613645b143658a720a3c43542618cce0b8c7fe8a2c8333111c24588d30e7a0ad415c8697134a2dac4f4409f890606ac3e5406f92c6199c4b0404586f60f8201cc045077e01147208009008a0664130836507fe119407d8483015604bc60786df04da0a942ea82fd07be1cb435586dd086e265c458897880470314063802300de00e404f8e8a86cb03ec6088ac5035203ec4d5808d1a561a9436b8a510dbe17544584261801201140cc80fb04c2304407d812f07fe119460786df054a175413682fd07be1cb435586dd086e2624651899684db15ec1cc426193562a442348c11158a3cb41364199808a120c6338100825f024c0478996815706f416185f501560924116841302b5030604980598bb6387a026c159036a0a1c08a820901821b52022c04501e201140d6800901f601647a28b291046023c06683ff119e4234223804d025e2c7c566862d051e14e41588b8b11a61a8c35a81a914b20ecc37083671dbd04be33382b90f562b2a026cf451652208c04780cd07fe0a64846844704920ecc0cc8b1f0c5a01341d08b010a3204bc2dd851d0ee63adc3bc412f849218842ea878f087d013604783ff211a111c24588d30e761cf415282b50e4a1dd452c8e1f0a3a17542dd804d1caa3af40978e9c83330ecc04780cd07fe111c317866705720b8c46985ef17621a8c57f85d50e361b8428c862106ca))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d3c33a8b0b01f6006a024c01b00ba3d1400d80f10036017423182a10c9216ec3378039009206bc54789a905720682024c66f003600e4004804880bb19bc086404981f62c0a00dc0390092006c225866f12a1006e0248039001219bc33a8b4312a22d3c1ff828300362ab47a68b7f04ba2b8200dc2411e321a6438e801b143a0454824825910c1006e00d85bb20b90126222808b08ca017401c804901ee21b458589331e9a2dfc5018ac3115e024c2ed809181221a52024c08b07fe119402e803901ee21b45858933151e22b454780e90d321c74365868f126601c4144859103320a7c5018243022a03240ef804900960ecc2e0876b078d066654780e90d2a1b4c3998ac305821a6438e868f126601c482e85bb0c92109c12180c5010e03ba074c8a31265022e02e8039001203dc581405d888a00e4074808b00ba0ffc01c808f021a3d345bf81af15860ecc58582b10bb610fa086c039035e21b2045c039011603a60d789a8811700e404581af1265022e01c805d011606bc585408b8572426c0d78a8e80ef22bc233405d801200e40d78b02807303a407880e9001200e402e808b0dca00e402e8009011603a433a8677021a0ffc23282cd088e27646e88077011e1a9470986d70dd6390423e8e8514f2300c052823b06be28b414e8198821b2d5c4e68f45155e1e7427e40e9801200e402e808b0cee03a416483d30baa0434232826d1ece0c1c4f78fdf06da1f947ce823b054e024c47e8e1f05020e1a1b6c3ff08ca1a5439289eb16ee0f7a183cf6707fe19dc33a896115e20a0c12e426d88ca0f4c2ea8f6704da247449580930dee1b6c3948e1e84db3d9c1ff8447050627ac2f0839303ff2184543410d801200e402e808b01d20f4c2ea82c90cee19d45ab89551ece2b942f0823b021a27bc3808a20821b25542238aaf13d61fd2074caa90071022e33b866f059a120c10e87cb07fe022c2318fdf157a090403a87d501e220ba045c3ff08ca0b3424187cb0cee19bc4b18c0b105e022c55e8fdf07820ecc7ce8695097617a439282fd108e0fca045c2cd0cde19dc605882f07fe3c6434c868f04c2021c0498d8705822bca02ec05d01d213fc074808b007103a60ff80f103fe017401c866f088e0024086846507fe03a40d681a904da3f7c2e683c116fe152c525836d120224bc140823b060e0e1e43882ce86db0b343f186950e4a0c1e21484bb0bd212cc17e8bef0baa0ecc1ec426d848a09b4480890f12420d7c37686b50e360ecc03a83c706da0dbc781426d88361a6434b868f0dda09b413080871b0e0a94430426d93ee0d7c51e40e9801200e402e810d07fe1194337844709161cf43a386970dea03a40d482cd088e09b45bf87e30e5624bc085890e84db111c20d89210e6209b448040e9801200e4086846501d10436337895903521e5c0d6810c83ff017401c866f088e002484681ff08c63b643b380170a5a16ec1888f450ed20e1c1ff83c3074209141e48307137d0f2640087d487870ffc24580770e7a07e44ca43879e8a42342238a25156609042028075035229c41af86ed0de61c6c768872110ea0f2a0ffc00900ba00e43378447035a07fc1c38dd111d625d41e181a913090f0e1548da70a5a21841e08994870f0b3422386a30d2e0e1c3f181a9121d0e1e70986eb0d461a5c166838716fe1f8c497810b12010e1e70986eb0d461a5c20d8901124209b6120835e83ff136c4ac810d821a2892074c6770cde22ca02ec05d077e03a2085c23b06bd03a602e80390cea002424180e9090e12240858387078625cc0ff86df1c823a1413685d51306268c17e835f012621c41ef43c3801200e433a805d01d2042c1c38489090e374404786a50d060e9636f85d507be0bf41364387939e288c7208e8514de2b9c11d84bf1c2a0d7a074c4470906042c074846507fe01dc24589730e8e0a0437a81ff06be260c2be8ea71fd6268a1afc28105520b3a0ffc2410476264c05589a281d306a44e78a6f0af61b7c23e8e8504da07fc57385c3047602340748d39031a356202ec03900120174337867516b60d7c07889dc86bf0b341558dd11c261bac0d688cf05020b4e12282ce80bb00e4004805d01170efc554405d8cea19bc166844716b622e423283ff1552022c4678b6b0d2a1a6434b87250d1e1c7439e848b07422cf428c847f03ca098455f82d3076601cc1e4805d07a90b4e118824915ea0a9c380426184820e1a0f2c087012603bc1608af4811719bc16688b905060ffc2328675088e0ecc7ce80730d321a5c38e873d0792122c2dd82630116079457a825d84761bea045c25d10c22afa01cc03901e2008a01cc08b0046002416980390cd60e9422383c307a6175413089351ece11941ff8bbd124509861d2844706be09821e1c447080a3c4485086f880730b4c04580230072002449c8b0f141211945b586950e4a0f741e982030baa021c70f42d385a6022c0118039001210741d2866b088e0f0c49e89351ece0f4c23283ff124617545de43c3882e111c2028f110786087220ec2d30116008c01c800912722c3c1ee841785920b6a1eec3ff08ca032c2238b1d0c5e0ecc039897b0e7a122c06dc26301b60dbc1b387bc85a7022c01c844700120dec23283ff06b20b4c5188b6b0d2a1a6434b871d0e7a122c1d28b9f16350d6649c867112750b4e011808b0072) (ReplayFast.packedGroup 6 0x361c220870d0e95074623b8e8d01c7159c1f980e282db19b457740d98d921a5c06e80d903b2077420c816f02da074201fc47908be0d6c26188cd09d61e542fe83b5007e128a0fac47d0b19072e3248e39099e12a20b3c6e502ce03c4245846305422e6408580f11a26118c0c786eb1c2610dc132418f990a19b47ef8ab882cf1b94045903082170d6c63e8278811707d4513816712b6042c0c78b5f055a022c3ed8aea811707d4513816712b60d8c085818f16be0ab43188529156a0a6c045418f9ece2bac2f087da8217289c4ad8b6b0d2e1bb434a8e1313a60aac21b8b5102162d7c0e58f5f0a222bac04385fb100a14a455a410b8cc213bc575810b14e5059e0fa816701e2274a0b3c46303ea0aac1068b5f02ce2bac7af86a30ece3f7c36485bb031e2ad20b3c36303ea0aac1508463019e289c1408ed90ece3f7c10d85bb156a1a8403a836b14e60afc0b381b309110dae0fa84631fbe2ad41b180750ece16ec155844d17422d441208ed90b8a086c3d7852d175208345af846f0c5e03340678a270c620d7c376871b1da211dc615844116660ec4203836b0dc108361b18f451db21d9c55a821b0e0e16ec226807517422d420fac1f5041a0d8447d8f4f104e3d9c3f989fb143e137611d87be89b70ff4344420d83ea08341b0c66d145508361b18f4501e21d9c5d489f112de16ec17b8075055611345d08a1e83eb07d41b0820d0cda40e44af87db15dd1086226837d080e136c210836a89b70e8c5ed44d58dd6107c830436186c20b0410681f506c618c426a829b037a173412489b70c9e195421380ee89ab14d4140866d12be2ae422a886b04b621821b0c20d03ea0d8414d81bd0b9a09240fb81131c3640ca1b0cd130cda257c4328ab8841b03c410681f51a26118c06783630c623b643b38ba91fbe086c2e287af06c1122e33689d6891309047128c8486c3409c64286ed0e3601d42268477185611046b28466841b07d468984630cda3f7c4eb8ab9082e2d520face850dca12243f982c907a6177c2ea8535050218c424583c1053617342908b8d09a607d4435825b0e0208ec720836083eb17544a9892901260a9c11d83fd059e1bac37786d30d1e083406281b300da07d2245c5350502122c22a886b04b61c04430874c8917246c4a988551251122616686e50201121e1b0892888cf19b459b4417903a10da015c2a108c63b5c015426596aa19b45a8420b8d7a00d20bbc1b50c5e1b1413286530dae082a01bc0370c6205d420b8176887f29cc5138ab506622baa1e1c2830785072e156862f0cda289c4ad8a7302b2369c0e5852d087d111e24c84d3098e2ffa0b1c1631e7d0fc63e985ec875f0fc41d7879b1c7110fe1e08ab486fb0e8c1be443d858e15942138ef50c96160c2f84439852216fc6fb877d1f8110be1418233059e1bb434b8df6884724dc50388b5175505860b0867e86c327ec45a8a4485b7410414f838305b6085c13784231cce0d8432344238852151c38186430be216e220ec9d715de28ac74a8b6a8837281c02a8936882f2a4c0ab829b114d0f7e17e8f0887bb399c10c43d9800a05a21e7c5bf0ea90f260da882a878737dc11f8e34874b01547d28b6a86db10ac76a4331855208cc0da84e506bd072e22a805503961c0213ac44d05d214b442e83ce84c30c24023425d8c9238e426785610a4217aa0fcc40b1e7906866f68e010662326a0ccc4cd03f905e620685f317f103ce042801b007203ec1e440858036005c27f8017077e00e4079827500120214232817903421a94341819907fe0e9400b401b802e00e4004801b06da0e841ff83c31d0a0f240fc82c907a6175413086770506097456e426188960ffc561809304c22a3c4f78a0307aa3fcc45743c988722c243388b06878724cc33b894c87432c0c33b8b3e86db07e41df8016860f08ec78d88b084c32db434c868f0726098456141f9803635d20d0cdd109b905e64e38675135102165a08675160501de047826c8037006c00b8039001203dc2228c6703f205e423283ff010a01dc0d04085857a3f7c1e0824d179a109c04284c709a6069c0af8c5080ef06641838393131a2e2c3518697035601da0bcc949138211a42028ad9047a05e20fcc1ab0b1d05e64e0842f15b1006e07b8017057a00e400481f9003609340d781a7085a3da4052819906da0e84338817914cd0e860bc8a6486db2b743388ade8037002401c801703f20ffc804836d01260e844a7867100350e861c98c6711250e4e11b826c86db002401c81f907fe402413a8199060f2a0c492829d848609b213ace85002d09b62118b6c83f32d0433881af167d06862fb88e08333024c047899a821b01cc03a891681e7319c00b40e9849206f4068827519c2058c76085c70b25006e633894c802f00e400b801b169a03a433b8b0a81d303ec01c801b00122d0c07b8951139206ac50e81a7115e29a434a82b520d5006e00b8039003619bc44c401b81ee006a045c5cd136e0f0200dc0fb002e00e400d866b035627144a68a1b00bb0b8c024c5e3115d006e01c80090cd62cfa00bc445009200e402e801b08c6005c50e82a11c7214b432485bb00122d0c04580f31fbe2c2c556824100ea417438f87230d721a1c4e8408b8036017423182a10c9216ec004803900922d0c4e481af161637447ef86a303f22ab202ec0390092)) (q (ReplayFast.packedGroup 6 0x27c401588fb140e00644fd82a70785018e015801900c62a4c542891b054e020e11d82811c6a22ba031c063005624dc00c8ac708a21292031c027003200ac120806301b2009c00c802b00c606d41208075010606a44844083850e0d7c37686c9022a0762031c241125237dc34b86ed06be06a4522402b804e06a407880271db214fc3b382a108c6033c00c863104d60b2c072819f00c609ec1ec80828033009c0d7802703520064549802b126e01c4503811514a6090c0ac8287004e0e94582845f0aa20eec2dd818a805700645038a93022a294c1218159050e3b643b3852d0b7605cc03a86e8803300ac0c9802b048a006451b839b1235006601380a9003232141af833080333d3c01386ed0d9205c422f8551077601d42dd801882e3045437686c90d6a1a5c7a78081115e01d4484894b13a205640b8837306ee2d9c68d402b81e2091401380a91a261d9c2dd8ed90a5a0c4408482a108c6168c01584b9043627c44b78a1900ea11345d08607143d086e14082cf0dda1bbc35a86c90d1e1da47a1874f00da27444378a9e8057009c76c85a30622143c0158fad18a1064e4f889e311f60aa41e1408b926e106c22a80e0806f021c6c34027804e064c5af8a2701162c5410d8027006e022c1da8b1484372bac07d80f712b6274c0248f5e8327009c513808b162a03ec4ad828d0ea62d4407b819307fa274c3fc808f15d6079e11e86888327009c0458b150ea62d4451380fb12b60a3407b8d9b07fa274c0478688806f009c04580011629009e0458027006e03dc5034037804e03dc01b405994ee04ac5774037804e18c410d8193006e117c0ee40378116063c58c8193158e009c10d803701e224dc14d8b050a6a2dac02a86950d361c9438781e7010e0164586837d15f6103c79083050fae17a425a405988d601620c9c0270436022c01b80f1126e064c318829b171e055c146853510d5086e0458027006e063c078893714a622d4582845f0951063e72081b0806f009c07b8027011618c401b818f160a117c12e81dd858a034423f81e706b6086c0ee425d8116009c01b818f03272c1422f8164831f14d454980f1031e24da01bc08b15260a1c0138a5302b200dc58280f1126e032c0c98ac7036a0abc36781f30b76097458c862f033a1a546fb425d88be0f4c2aa83bb0a8a08620c9c08b004e294c01b8b0508be3d9c0714037916a03c449b40278116009c01b8a0712de064c0d3808b140e0ed44fd8a2b00a2278a0c9c08b032500de01b81a707c225fc12e8f451fbe239422f88b513850f8601b81a704ba009c1f08f451fbe117c20c83e71ebe1a8c35386970d8622bc35f8908883329dc4af88b516910f9e2438ada87c300dc12e83b5837a091c14a8b8084bb000401bc87f0116009c58c803702020a8423180cf0c6211dc76c8767099e06c41da825c86c31ac40aa41cb82162e6201bc9ad15262c34047846f0572040c03a82431791009e0458027006e281c4b780fb057a23ec03987f913f6072c77e8a1e83970234158846d07fa0f8201bc1cb0f26072c01b8027057a0a6c3188ee5095e39042c08647049a2e343b78e7309a631420e5c0270116072c529836103ea2c121b0c08b1e8a108a0e5c0270b92022c58288b51e8a24da01bc027053606f401b824701f619844ff81a7203a0dd46c88167801e000c7e74037806e022c4d681f5007e059c5298b0d126e0ad40248436806f022c58285350116059c49b841b051a2dac45a869b14a61ae401b4167804e0a6c23181ca804f059c000802682cf0004045816708be18c449b80cf05422e64177c47d06b60e24401844082cf022c0b381938002281a0b3c1670116064c0008a928327000406b8b050a6a063e20d8b6b0d361ae40ba416781161b9400089368117022c0b38b45144e0d840c789d308be0bbc575823b01e203644ad418f82ce0d84575818f01162d1422f8b5f08de0ab47388fdf1c26064c55a436182ce0d840458b4508be0594413816701162d1422f8fdf02ce063c5af82ad144e0a0455a8241059e059c120808b168a0a845cc806d144e1bb435a86c908323b6206cc2a705020b3c06c86ec86c3059c0458b4508be0f9c0c78b5f0c5e0d844e980f112b6032c254843e87cf059c0458b4508be0d844e983e701c5106629689d087cf059c1b08f6713a50d860b3808b168a063c5af8a730552117c1b086eb1c260b8c0e88b5086c33214177cfdf1569063e0b3808b0b922d120b3c16706c2059c04584a31431059e0b3808b05de0f9c0c79030876b0d6c7468441076a15c20c7c45f207240cc20c818e87cf12241f382ef02ce022c7f684e481b3032c06c44e59e9e252c56d848b854e08ec25843e785de12240b38f4f0116122c818845f07ce12a671d847f09510f9e5dc83e708be038a254c4c307e6159a1f3c94b01960f9a245c48b0947117c17784890c6200fc16481dc89170bbc0b3808b12962b6c531823b073710641af42ef8912022c245845f09460596248847f03ce0d6c1cd809b0ace1d5c0b28e4305de1e7a251c4890116122c22f84a301c711fc1ad80e30735128e7b3848889173d9c81840d980e206d406c43e792962a9c44a8adb00e232140da83e68913059c4134419980e1bb21f3c0d90dd90dae3e28ffa86630ab453b421b88820f9c2b341dd88fe0772106ca7706622bba0eec0d106b6) (ReplayFast.packedGroup 6 0x7540d58f67049d075604180f7010606dc10182c901a218cc00c85df0362065c078824f037f0a8c10a41b7877e020a0b6c5a30bbd05465088b350a722c8a0a6c14d0286053c63a414d9b8205046534147837e05340a3815118e105366de81451949052e0b681b70296053465241b79902053c6f040838106061e0d7800082db35ec6ce815118bd055e10c86de824b14e458b40a7814e0cbc0d040a786520cd419b8c8a81073904053816d02ae020c0d881871cae13dc6068003026e043c09285f5045209a45c1418782ae06c4053816d010606dc16185f50bfe138c1138269030e13342c441b78032055c01380a7016a020c0db81d50b3a14c47918da4804f2c5453989d3156a2d74575808d004d06de05a8cc7190232b40db8dd70096392c1e28dcd06de2c8a0eacb470ce62c120b6ce8502da068c7ab8157014e02d4041801903aa3144089821b162a2ad45ae8aeb0c76076a10dc59d1c41085e64d8fff064632420f9d093193107c67f781d5816a06fe6408de1029236aa0dbd00317ea02946a3416d9c8206c40abc157010614541ee86de82af020c5cb4135803e3c041b98cb7197a052460f40d58b521864309850f0a2a197432d826f04e210c421985b90719020e04180a79d0a093a041c019010606b405384c7119a1572053c0190106068c0d6888d014e3a1409b40a7814e020a05ac243048a2a4a053c18318a1020e00c85631e52168c0d485a71dc63a9c17b8ff1026e02945fa8d351a5e050c6a2407f9af200f46b940278c5a1db200cc01904ee009a030c0611d0d009e00c81a302ae03dc00c80271e9a055c16d8d95110603c47f8807f02da029c7ef8443084e0f042e6829f030607f40d9826f01de021c03f8fa904121b5436c86d70d2e1b0c3778083126e2c6458a856b00e6064412a80dc81071fec04140a78032009c7a6815711060b6c0788ff100fe05b475f813500da3f7c22183c101a218c40bf8183014e139c15281b7160a2c6458a80b50ad6294a05acb190782151c7ef8427085217442e68f4d037e2c347c3855b0e0603542078afb00960ba405a87c31ce9035630f84f501a902d61f783f50c3a0fcc05a8d6c837f030466c858a836f020c141883882db016409581d514a5029e00c80270782060c0ab82db110603c475f81351fbe10ac21385cd053e07dc83381bf01de029c1f88c5107ca0fac1ca4157803206ac0ab4083a066256a03fc083158d003e12381bd0c563fdc73a807f0b560dd40078d9082af04047a28027803206ac01381a30031020e0b68aea804f00640d68027036e2b1c0418a5302ae2c645498237036a2c542b58e91161a24dc3a08afb051208dc0cfc04b1a51055e16d801881072b1c549823700320a7c07884630e9e26b4036881716320f242378b0d03ae14ac23b83f70f0a0c3410f4027836e006401381ad150a08ec5dc8ab5010620f448d4083803219b440b8ab8804f00640d6801905b6009c0db8bb902ae020c3368b4510ca256a0abce19004f00643a781b70ece067c23180f1019e085c165885702ae0064231821703e203343b385bb04fe2ee4013862f0cda11bc6578aea804f0064231821703e21d3c0368b49004e11345d0826483e307cc04140278032118c10b802716bd06de00c81ad03e206dc5498b05135a03c449b84550582361c248808702060a720dbc1f1036e07cc3368ab513a609fc12082c112b6361c248808709b62d420f9c0f10cda274a0f8c1b701ce07c40808b050572194400c84630e9e01b476c87670f0a151c2dd85f9089a2e8458682d915f6101c17483cb0e32384c2888087098a21147c8861b0bcd07c60db80e7020200643a7806d08c60ae4237866d168a2ad412087670f0a1da42dd85f9089a2e845a881f1010e2f2420382d9166507c61868b71108a2ccc30d8617108106de0db81f116323d9c4d641f180320a7c0418f670cc23d1c4e1898f12fe272c2dd81d9889a0aa482e83790e45020e5a48ab914ee275c15480f1010506de0db8e85163106de1558e8516922ae45af827f04820b3c3758e13086e0994013808390ca257a013c2ab157209fc12082cf0dda1c6c3858b490e9e01b43b4802708ce103c79e40278842101c13a4019804e006414d8f250105038637686b506d5020e01381af010600640138a0707822dfc7a2860513f623ec7a78a2b04763e7434a87250182287c7c382f90a1e0c2c1fb840f101a012c5084083804e06bc01380190c0a3d145bf80e1160a2b6c4a588c9010503860ec81b700aa0a340f882b300323f7c221807301c21a5439280c1051a015401380191fbe110c03980e10d321a3c1e0854b0a7e17340f98f870ab60be428786210c3e08c4207870110de2bea0f9c7db1619030623580c0836f07c400c8f45126e08ec140802700323d140ec82b31fbe109c21483c10a9614fc2e681f312a63e1c2ad82f90a1e187c1fb840f1282012c16786ef0d1e031c04381b683e708ec14082b308d6176c04983871c3d07c601380191fbe10ac21383c10a5a3d145bf8ac71252369c76a8a4483b3009c00c86051e8a2dfc5a48aef12be076407b8b1920721f6a0ecc6051e8a257c5bf841d11362d520c9c45f0aa20eec2e28f2504ce15543cc82191f4604420c5c6e7071505c6146886a81b31bb41af40639d720e2c0f8864a8033009c0d78018805738bc0f9401980c6))) (q (q (ReplayFast.packedGroup 6 0x28dc542812b035a27c42d480d50a1e04dc6d5816f198100f60d48a37150a04ac00281ad004a062c2bd85a901aa143c09b8d62804b15342a08156804300847429002804300140d680210a5a062c00c803d140e2c5c08a863b004a0b2410183d3201e177c02d84f90ae6018c03e8c96804b006458b862d0352294c0d68a0702b20a1c08a89ad019a0ad40128eea807b006401e81ad145204540108651000a06b4296818b003e16441b186790f1a1c5c1d6403d800a06b4010852d031618ec01e82c904060f4c80785df00b613e42b98063029a318c03ecd9f029235ba01ec0210c7618b40d680050a5a06a406c803d013601f206cc52d13c604540ed8a4501373ae4770407d8af6047a01ecc1102b204541548019035a27d4002818b035200f44cf812b036a3bac5df8bbb1ce6035201ec005035a062c00f8159055200644fa80cd1dd606d42bd80d50b5235f428c8c530c2e2b4419b8d76804302d40d481ad0032008458b8a2914ea27d406c4021800a01f40d481ad0c5a0a2c0108a0714a626b408a8159019a0ad47738025836a304456340218516001403e81ad0042062c01282a9007a25bc08782cf0cc21bac2498a1e804b06a40d689e3022a009400f4021800a01f40d4811d004225fa03ec1a9035a080c1e9816d201e026c1eb818b00f9043e0d481ad13f604ac2bd80d50b5236ac287810f1ed100f608a8005035a062c01e411d835a00142d1854d0a82180c08e811f92de27ec17b8011143d047614580d9822a020e0ac807f82e61ad406c40218352168c7538021148900f600f81a9004b16446bd80d50b4a00f2010c1a90b460bdc0088a6a800b0014041801900021f2a002c1ad010606bc0d4811d000a16c42d285a700322adc7e28519016a045400f8019026a073c08a828700323f2428386130096055435686b5004a36840a890070041009629c83731f6629d2002c1af016a006404181af1f922adc0d68fc5050e045408e81a9004a2f0c03f86e71dc60484655811f0446126c3108005028e05a429c8b6114ea05640bb82c108fe03c4045c2a3183101fe0128019010606bc55b81ad1f8a04540d4807e804b006404181af156e06b408e81a901160094090811f093600140b4812482ef29d415b8aed1e4605dc5c9837717a904961278019058203446c380f1037d022e0458019035a06bc7e281a9022a00642c8801f007a049408a801f00323f1c1b8853916c229d415b886101e2257201ecd9d00fa3a8c6c4803d19c9022e00c81ad035e3f141438115035214b40a88b0514a605640b986bb0d0a03c449b80710115054600c8fc702a20ab41548a7682a30a1c00c815114ea05640b986b50dda32120a8c4530cd204f643080f112bd04760d6813d0b62169c08e81a9035e020c00c8ab71f8a146408a817d1af605440e7c04b18a504f60d481af035a020c00c8ab71f8a04f40bec115050e08fc5828a5316322c5c4d68c6f02b218bc29c80cd1dce05cc0e786b90ef504f600c8083035a06bc0d48097023a074c3738ee31956047c111817d0b52188400181470bf604f20e9c1af0032020c0d681a9023a2adc7e2811500ff1644628801f1d4601fc613413d8eae21040a8413583aa2bea04bd003012d04760d781ad010604742d385b10a0e08c400c8ab70a3204a45038b05162e2bec08a85390096317a094cab71a2627d47e181d5022a0b3c02583610de104760d681a9023a088c7518129027a08c400c8083035e06a40d68ab70b5215a409a8a07160a294c58b8287022a31bc0ac81cd0a721aca09acab703e20d442078134836f029c0f9411d846204f40d78083003206b40d4817d156e04740898cab0eca06dc5038b0514a62c6458b89ad15f60a1c63781590c5e14e4066804b1dce32a40e98c3a836f2adc1188d1313ea075416786ef0d1e0eaa0bec019010606bc55b81ad023a1b9c1a9840f026a281c5828b17109a2c3209acd1313ea3f0c7e382cf0dd6384c0db853916c227541718b52823b00640d781ad00fa04745038125824a2c1208ec019035a3f0c7e381150269025e55b811d0f0627d47e180970c5a19a44eb80cd0419025e5b089d514ea025c576411d940e0a1c08e413d827a00640d684ab1dc6168c0d78083156e05f42fd82150436281c58c8afb022a012c630865318c9086e7e181d5022a012c00f8c5d065636ec62a42158bf6103c10a417d810606bc0d6823100322adc296817d00322adc29681b780ea06da10ac3530c3e13442e941f19f86075408a804b003e317418f8c5683ab2cdc3348b3482fb05f458b41b79a2627d47e182cf0dda1ad436489d0833709a43b8417d96de2c3209ec1af049d04765038a5316322a4c4d68ac718de025e0ac80cd02ed020e04180f7012d026e0a3814b181a1264090409781063d9c00c8083036e025c101819b0136068c24082c91ef630341e981a3010606dc0ea8203010e0b2406886330baa071c0be8cad112216740788b45162a2ad44ad8aeb06e22ee43fa409b85920344319818502fe131c13d855d038e14845cd40978106066c0d181d5040607c404d8097027a1d145cd40978106080c0ea819b03e20b24068863318a217fc0be81c702c2162408e809683e3068c10182c901a218cc39a8c5102fa071c1e9419b810606dc0ea82030032158c7f781b1033607c42d88cac8337066c7c141d58106) (ReplayFast.packedGroup 6 0x37e04b887b08d205ec3a98a6f07fe023c07d89a5085a147452440b7817a02dc84e408b800e022c00b8657024222aa045c08b0906037c33a81010c0a260c06f84830156292411d808d08d2021414c84050f4e2f2a06fc979090602ac51f82b11df629447968bb08117022c04b80de811703d4045412d9e9a2dfa094c1270c3d02ae33080aa823b14b47ae410b9472319c51e40f594aa195c722408b8072293a003c0f701ea001c045810b152a04742e48671152d042e08580f4823b00e4547410b81e204a400d40f581ee001c045889d01ee001c0458017205221ca04dcabd0cce2aea027c66b1241001e04d808b000d00362e78794800f03c400d84810986161c1648d8706b60e5c4668007001a03d463b400d9f0e049c02740079d0a0b246c380f1003612041ad83970fe603dc2e48043119a0efc31980d1001a001c54588bb04fa0d64085837a812302447cd410b87fe0474338810b15950476564810b8126079a074c85f08be04b2070c7dd17cd026e045809b01ee005c0788657103502d61d98f648137022c04d80f710be005c0d6905900e63e6c34a86990f021c9434780b50cce03840d283b715fe34fc56540e188fe130c2b480e91622162c56540b581ee217c23f856705fa2c7c05a849f01d22a8c0498acc816b03dc0d283b7160234fc566408b811602d40858085025202d404580e0821f19dc24a405f80be06ea05ac08b016a19d40878039155502d608e82c90552022c09a80f10cee16d413e8193123a112c77e8f67155e02d40ff4135823a022c33b8675157604a62408fd6823b005c08e808b0cee19bc33a8abd124204960848abe823b0a0c1548f9b0d2e1bb4169408b824a022c0948135023a037e33b80de826b0efc094412d9fbe217a094c657024319bc33a8a7c81d33eac2ba87dd08fe159c16081bd0492361c34585190c42128460983bc809f11ec2b3830d061e013a045c08b01d20a6c2da810e81d304841df867501d1013e822804e81d303c4074867712c103a607482a9050604a433b83d315e22d5c2ea8093060d04a61668483108504861df8120824b03c400d4121859a120c0788d970cee19d4421803d15e22d5c4b080b58476024c1ff86888117026c166815d059a19bc46780b50cde0b3404580f11171022e166885f0cea19bc079847f011604845ad81e5048a1a2208fc23104920d7c08f8af482433eac2b488b704760d7c08fc20b0dd5022e20483ff01162d6a08ec29b0b69043e00d8fdd002d042e33b8a3881c319bc51e40df8cea29e206cc66f0cea2afa06ac675157502d614288768137195c00b40978b9a3f7c3b3845f0035022e0d28b3c810735247398d3480c73fa4716403d9ece1f2a010c25f209100160c380048023007c7718b72800b0044002803d01e224dc0d18a531526006458b80210f960f4c1018f670baa021c5639003041e06d436a86c9189d00f6010800500321f2c4218f6707a6080c0e38481059218cc2ef80f1001a0a8c60c8c2109d10016010801900c600143e58633007a040203fc1b502562e2c04a8fe480fb05d470880de80c700840088b150032281c3e589ad1526001403181f514a5018e00c8b170a660334145862d02b20ad47428ac7036a06743b9807e807b033c838846105dd0046010801900222e42013c4610395004600c80210f96004410183d31ece021c2ea802719862bb2013c67319862baa008c03d004200643e58005004e28a44ea80111d0a2bb2008c019055600445a9842f12ba41c4230810a804f00f401080190f9619cc51381a31d0a19cc00c8026807b008400c87cb0c6605ac0d882c7007a12042ef83d301e2065c045403d804200643e5816b036213bc11f803d13aa2d4c02dc2ab082d00f613f80210ce62d444e98025855614ea010c01900422adc0d68063140e04540108b190c5e06a45298159056e0a1c00c8b1710b60094002859106c601f40c5801f01e202d449b80cb00e2020c31d852f0a6e077c77586c70d9a06e435e86b1007a016a041c0811a0901f60d68063140e04540d48a5302b20a1c012852d02e61aec342807c80ff16fc5f8407d80322c5c078807c80c700840d680191f8600640d689f5004a00840d48005047e045477f82a902b2018c078895d10c2110c07082ce80c700640d480211dfe0aa408a823f035a27d40128669010618f409e4025816a006401081ad035200944d680cd163211bc3178a0714a6056415b8287022a2c5c42d80050b220d8c031818b003e01fc31d852f0a6e3bac0dc83ad0e261d24096856d039a1b0436186af0f12054c270865880ff05641438019162e05cc35d86851eba01f6808893680c700640d681a9004a281c5298159050e045458b852d02e61adc36585bf05b9016e1d687150e5d00f6096819109be054a012c23f0042344c00c81ad13ea06a4002859106c63f1404b8115040200f45b08a7513aa033423780250316007c02d856900c60f443fb82cf075a06e437581a50e221e0409a81290ade196428485e480c706b400c802113aa344c4fa853b16a5016e0d6801900423f140d48a75004a16a42838519025100f600c8021035a3f1408a81a9047e344c4fa80050cd229dc0ac803d059e1bb435a8f5d06d6257c2218860807b006401081ad1f8a06a453b802582b227d4296807e80433a140028021004a400c01e857b0352)) (q (ReplayFast.packedGroup 6 0xd7c2bf8120806f0774042815107fe112c04b81ad0f723e6c34c871d0d2a384c43981cd032e075458f82e31046090c16080370d11077668681db810a006a0eac197159507360498392826b0ecc1e7408581f604d404287670b760a840e681d5002e03c45cc882f00da05dc0ebc445174107563728084826b0214084801709fe021604280fb07fe120c3e581cd001e11940788127011e04d40ea8677039e3a143ce8aca83ab2aec03a8b1b17d22aea09ac671089219d452a8a9500ea16fc2bc41258ce22b2a042c1d1039a003c04280fb035a04d409289f504820094078882283a7074c58f8a5711522b2a0e9c62d0cce29648438acc826b07440e6800f01f621cc222807501e2208c0bb813483a3343404241cd9c8207320e7ca970ce22a520e6c0fb039a074c0e881ce83a7005c07d80e90212074c33380971531074e04b8a9681d303a444e41d18392073400b83ff01e203ec23283d10542042413b87671db21d3c41788c50b76172c2a2806d0b0a0a1c41081d71d3a230c15f83bd026208ac117823103661a444b341cd802e03c407d8097024a09040e681cf8352217a092c6750cde049408741cd802e0ffc23281090e9e20bc0368d2082df05bc480409d813a29641578acc83970a2480641c7855614a20dfc28d074902ae5be80aa837711447cb40a787ee029a0dcc1ad0da1065e22787ee82ef0aac0bb400f8392003a011c1c9004500e61b180388327109c43e41918a72232a0c5c2a91305061e11f89d082fb14cc5a7417785720ad452c41759c0e37b41bb8cce82df0454490409596220254565416d912e28720abc6f91615025e04b81c90352003a04bc0970392003c0ab8e4110bd055e07d815682d70d7442441578392003c0ab81a71ae905961468fb7212105763af86750cde2cf20abc1c9001e055c736801682af0724007857f01ee3fb40744151917219bc40d40f3864237f205ac61703f5018e0b281dc801f02d4011808b000e025c0318e85035e03ec41282b5086e1a8c38d806f08960a4c4ce800e80c702d4011808b000e06bc0318097049a209415a80fb01e601ba0a6c14d15e103ce04783ff089610dc35286830d461c6c07983d109060ecc5d88aa31f2e01cc2ea82fd0b760f1c311862105ce104c2898e491d3e0e2a0a6c66715e5018e63382bd012e03cc12681ab00c60f44079848308fa053416b406385be16540318eb881eb18cc23e839c816b02d4011808b000e03d424181010552054433a80851ea20ffc24188230156268c049823b02ae227c47441579ea222840d6806d12e603145ee835e81eb120c08080f5056a054604288a100da111409ac4370d4a1a3c351871b176217541e8848312ce3c1411885bb0c42188c28c841281eb120c0808483010a3d4441180ab025e04d439380f4826b021423082990766120c7a888230156265c09783d1014a26c4224862d07fe119438d8b9900da0f1c173838906aa10cc09586e102be2eba07acf2d07a902d6011808b000e03d46ba8127053203cc1ff82b5086e1a8c38d8461173201b422280b51c85049e09a8677070903d6003888e8047008c0d780f4823f01246954023800e03d408f8363059a008a08fc007011603d408f8097024e19c40a88b40824f049c5ab866716b2093415e842d1ed2029461e8ae482a3120c338866b16b63b941268e85070211f43ca8595029b173c09f86290ace111c20983410715049e09380391381049e32b809e80df1ea4338806e823f03d408f81af0116101400482b50ea6195c07d8469024e19c4333806f0f9e01cc57988812139049e00480fb056a1d4c32b844508d21ea4093814d0d461a5c45788be829b03ac73880870f822bc2093c657056a19ac63e87bb074e234c0a880870f822bd208fc0f5000e06bc00486570ea6209207ac11f0072001c07a811f024e05340ab86751681055e302866f168505360118b02824f002408fc0f5023e195c09386750cde34345ad41278cae2c44686849e823f049c07a808b1ea23e1c0a686750cde3bec23b81ad119e3a342b385690966047c28a8bc107c6214a0a6c14d1ea23bec40d81ad1df611dc7c382b508d2055c3338e8d0ace1f7425985150f9e0fa45668ea30492179a0abcefb1ea2233c0ac9059034a1d7c58f8e8d0ad23e6c03986950d321af4347803510de2b2c118854e82a311141e6414d9cc2069409ec461110e3d72093c0f5000e3d4409389ab0cea273a093cf511df6208a085cf870be61e8417b8573024e044428a861e81eb022c003810b01ea2c3c33a809716ad03d600480e90cae198477e82a5026a03d433a8af1027a2584234840504760baa09ec469080a08ec04684bf1792384c03686eb20e20d7c51640f581d2195c09a84691dfa0a943308b1b159203d43e78938826b0e1433a89d8821719dc085821d06f63d1432b8935074222d416d8a0482170024338867701d2195c3308efd05ee0e1456582a5088a03d449d84690be63e1c202808d00e60f345e483a704622bfc3ca840f0c4903d614c8026807f117c01f81d081bf11dc778408b8116037c07a8a3b0ce2199c08540f581ea022c06f9099147219ac2e48a3c81eb037c166808b000e008c51a40df811628cc33b866f0cea28e451e8a3b03260212045c08b000e06bc04b817b0ea621ec06f867114da0ffc04780fb134a0a4421681e7148d) (ReplayFast.packedGroup 6 0x18e713867a80bb0174031406f88b61e12031c2c700ad01764098ef6808b001c022404f800e3f0a026c1b7014e01340d0832d1be1013619c904c808b410c4eb403f87f62bfa01ec6730cd2276a013c0070ce6274a011c5330a62280a00dc4b90455005e155818a801308cc004400f89663a32004c27f1fd5001e00380170012006c01e8027001e069c011803f0135006e003801b002e002401e81a7007d006e01e8027000e006c07d806f1e321a54709804d008a00f40138007002e03dc41284690496069c0bd82b501d6021c06f8e8d0e8a179a026c03d004e001c69580e2808b22240a64017804e001c007803d008a0a5404b804d002e03ec22f88091232192478c85bb0d321b2c13b8577050e045412181de809b2abc3358ab2807b06bc0034027803617240e880070ea6003c04b803d001e001c3a981d101f6009c78c86951c2603dc04c809e807b2abc3388ab08037001c07d801a80730a2402a853500f9009e4038956800f001c02e804d004e025c0874027807200f4031804f0542009a027c05d000e0134120803d00c609dc462827f0cde19dc01c804f1e321a5c376835f14f601dc80c882e80ef112c23d82c5092203bc5798087080a0e4a031c04d002d0176003805d009a01da02ec039007a18c400381c9009a005c22f835b08ee034c72182e71ca6111403a84050e9e229478c86990e3a0f2c1e385bb07623a0c324404d807200f42e480088073003c003821d007a00e42e483a0807b001c00784830f960134277805d004600f433b81ce80bb001c241800f009a210c09387cb0cc21e74092404d86f619dc33a8b56800f06a400340378a52045412d81be800f00dc0268009000e19bc33a805d011629f40848d1d0482243c2dd900104b20f0a02ec037001e008c026800900ba40a406c405d80c6001c0268009006e40a4154805d02a1001e031804d000e120c248810080c700dc0078023009a00240d68109119e036408a81b908c201d40d2813d1c8605740168c2c800f01340048037000e022c4558a3f021234740da823720de241a003c00f004606b4031800700fe26244898a7f023e27b203fc063006e02740268009035a40a403f400780c600dc04e800f0046013400481ad000e01fc7928d1d010209f42dd8cab049e021431780d513f201d45ca40d5888a0354015c0730056339a06ac1b5088a23cc03a8237080a095a042c24f159a05bc11b906480ff0cf446781510f5a06d40ac80cb1e321a540ce862f0c5a2c7a031c037013a003c011804d001206b408480d9067a233c0788823019a34ac0e986a280bb112c430404d801e017401b90290099017601b8016809b127c242403784d63bec0078039006e19d40264037807200da026cd0d168100de6868b02801f003c0d3804d006e017433b806300ef03a400b4063810a013402e86770cd624f4225803710be18c400783f9002e117c031882f048601da02ec085006e0134027809700ba3c6434a8e1310be005c22f8631001e01fc6e88063105d01fe0428037012e0134027805d1e321a54709885f002e117c318800f163a0b8c03189ae80bb043c54a404f92c619bc49c404d9c82003a01ec0d51529003e03f800f007a00dc04281cd052a01340458007009e06ac02e866b132a006c03982b503a9017655e899100ba27ca0eac45f2116075a027c04f12390136042800f007a073414a807f03ba19ac026824b035641a40ed816f810205bc03a8b88809b00f40e6807f03ba19ac1ff8295010a013400d845f03a9013614a890f125e006c04982770c9a2404296804c83bb00f40e6829500fe00dc04280f703ba076e00d845f0c9216ec0ed41dd88ca258c485840511ce0adc03a8243011e2f220ead08b0f8d073603f800f006e073404dc09b0ce219ac55f41cd806e021403f806f089605ec01e875101c703dc412407f9d0a003c01b808500fe038c54386710036172454440e380fe0f4400380a5007a024c04582bd1ed204ac11e82d51a6901fe04281f300fe038c4bb890507fe023c225829c81c7038c3ce88d680ff02140f881f3006e02140ea807f0ce20774071c44b039901fe00780e300fe07944ec41d583ea19c449681d5134507d600784651342038c57880ad856a023c05641f381ee00f20f2c3ff0b590776474807f1259038e485891d125601fc473403d806e021401e800f03ba19dc33581e5089607cc00b8a591532117c3a880e3136507ce04281f1007907960f8893c83bb003c01e8037010a077433781e5089607c453d810f055221820f8c5c9003507361ff81cc83cb003c4858963123a0aa413f8241190a009437588e70da63d9c1e9892b0baa42b20eec00f007a00dc0428465152a24e452a83ff00363c6422587510d321a7c0e689af0e3a2b247b38b1d0c5e117c065807107660f1c21282e706aa0e220edc3f90f8d00f601b80850906076c225800f07fe07740f2867714f22aec0e68751007a2bc20f2c1dd07fe112c2418a57039e07343a8803d159507761ff844b090619c433a8a55152a07343a88ac9007b00f4093407f846a01fa092c4830f96077433b812483bb2f1457841db86b219dc33a896083ab112c3a84037835e00da090cf9b124101fe15a807e806f00dc81481da81b30364439403783ba021400d8151012e06b446787b91f361a5434b8e130dda00dc6e882451046)))) (q (q (q (ReplayFast.packedGroup 6 0x37dc34a828908e205b4043808d04ba27f20b6ce130a2228bc5be84ef13fa27940da82371ce2107c73f415d942e0b8c507414b8342052c07c88d482a311bc15c8f7d01d5052e0a8814b11e505460a888fd02ba19b4480415d82a223f40d084751dc2057447888f909de23b400488ef0c2219cc47f4009811a002426a876c82a305b40a8814b11e60684260845b11fe18b433489010112198408588ed11e223bc046876c82a3052c47982ab034223e45d883fd0baa1b7c48081510c2223bc12080750fa905b60d0848d07ee052c47982ab02da23e45d885d50dbe240420888f5046609044778fdf02a108ce047814b11e63744352817d8d1e012c063416d881a06820aec8fd034211d477088f10562374470986eb0ce623fc3088c8511dd054633488fe829703fc0d04137834e0b4416a81ab046605f406c80fb035e001400c8151027204dc08983911c3605741c58fb51fc639342918427071104de09c8233003208ac299816d029632b427b813682db00640b6826b19b63b92135cc51026f04dc606863e82fb05f40d7813882fb0064332822a82db12647f0405382da014c29a817c80a7014c5a6426591ee14cc4a7426391fa0dfc4a6425f911a307212dc127025608320e7c0ef01a619cc0e94059839e016407c8990814f11b40478d6a80b3029c48e8059152a0aac12d8aaf181210da12dc1cf081a073c02c8a95014e24747ce86951c263744557847104b62af42888f5f010e2a1c12ec5fb17d9096e02c8a95014e24747ce86951c26374455782830cc22a1c046823b0d12101c2f987d71541016607f81ce800f001c02c4005800e001200cc0070031095e003841a84ab001c5fa4001800e0002125c0072071091e0038ff0847f001c5dc4235800e2b8a119c00713c508be003897e8457001c53a4223800e0ea210fc00716b908760038b468437001c4ae4215800e2b42106c007158d082e0038aec840f001c5774205800e287a100c007165507fe0038b0c83eb001c5a841f3800e2d4a0f8c00716a9079600389b883bf001c4cf41dd800e26b20edc00713a5075e0038b1683ab001c58241d3800e2bea0e8c0071629073e0038ab4839b001c51441bf800e25ba0dcc007140d06de0038a268343001c47d418b800e24da0bdc00712bd05be003894082bb001c5314151800e24220a6c00714d504e60038a72824f001c5294125800e2d1208fc00712b5043e0038aea8213001c4ea40ef800e2cd2074c0071631038e0038b5e81bf001c5a440db800e2d8206cc00714ed03560038a2a81a7001c59940c5800e2cda05dc007153d02c60038a5a814f001c07e8ab4813f001c4948c850c22244204ec213069902661fe880c80d32ce47748afc807f001c58b803f00d210345884069800e2c5c04c8007011e11b401f83f701622bfc58b80fd127601a435186a50e361a3c341809d0766114403983c70636030a04ec3f71e1101a61718cdf013d00fe053809d162202c401f8068814f001c04e8b11162e03e404789b080d3001c053893b162e11cc04e8b1101f226c403980bb00d23afc0628ba506b603545844069800e027458b80f90162029c49d8073017626c45888069176e33d406a8b0908b20d6c13c4069800e01cc4d88b1708e62c4474e80a3174e2e8c5d2806901aa0d1c58440c59d7e33d402183968177354c0628d24813b027406980b115fe2c2417484070175034e0038b17013a394205dc04b191102760038b1708e202c457f8407013a123a058c007162e02c420584711a62001c0588305162e102c07c80bb17ca3ab42fd8eb1110902ee00380b1162e102c2388bea8163001c58b8411000e2c5c04c8007162e03f458880bb08ea02c4069848e81ab01cc22883fd076611b406680da81a7001c58883fd1276023c58d8b1708b22c240698d530b3e16742cb8d5b1aba357c2c084f281a701cc22883fd08da039c05284a7060239d42ea8d25174a2ec4131825101b9031675f8e9c8177001c58f80bb1362034c3c58b1701fa24ec06285690875031615c84370d4a1a3c351871b011e11ac32c85d50189034e35482e2818b0ff40dd8073097a031205dc00701f22c5a058c007162e11cc058842b1daa295c053893b01f226c415a8073017620a458840bb800e2c5c2218bb1174217542dd8b648163001c4078b16814f001c07e8b16813f081458f409d800e2c5c22c821308ba24ec584831305e60bd432f849900060274505805519aa308c19c8ccc813b068c09c8d668137131c181409981f226c204bc9b10cca26ba04acb110cca2c3a03fc0a5012d01f631a86370221017628b851308222df402e81371d6a0b5c286842908ba0a9416482bd0f9a026403f807d013626c45888095159604ac05283fd1a75026e052809712462b144cb8073025e377204bc12b047a34d40468093135501f628b84111d6a10a404c845d0a1a2df4289805d026e10a43e6851705ae0af4164826f0a320294122807d012e268c4968ae70506009204bc673178901f6122807c80ff145c2088eb50852026416b82bd059209bc22e850d00ba2df43e680a50a2604dc03f809681330b5c13786130c320b842dc8794812f292451f8977120a290c045c285048a021604784da80ff08f403ec8cd0a2e144c08882190b722ed42e3808100fa345c684820719dd01f605880bb188501de14282452031) (ReplayFast.packedGroup 6 0x68c00580f9013e091400b883c813f027c04e8009003a002c07c80fd035a068c0d580b3120e24cc01f88dd056a033423987e916fa02dc0af8923014a24d4095808d196610dc23683b31a721a8c1b38c16816f103405b40b381661034339866d12ca02de77e82f70be6219c11983030fae3074267861e816702cc33988e8816709141558673121a255c3368437011e00944b286a504a62df436b82091259027e005845b09820a7c005845b0c9216ec07c81ab032a155c04e801d01fa068c308806f0b8a027c46e88e111ae238c0ec88d8813f027c4838933122624d415a8f6e813f027c336838312b1027e12282ab086e11b404780250d4a384c129827f0dae1a0c37589031c3e19b410485d51242162404f409d801603e407e81ad0356027422d80b311ce24e412284c112aa1844012827f00b102ce04e829f003a06b4092800b01f2068c0d580b3135e295422d86490b760ad422a80731742130458740b3803a06b40928455013a002c07c81a30d0221843088058813b06b400580f901fa068c0d5809d135e239c34080e6813b06ac0d181ad001603f400e8125001202744b08939050a091403b80250de225543848471081a123c2f4882905fa3a8c4a1804b05d2101c636833f0286316a04ec1ab034606b400580fd01f2007407982b5024a002422a8111007e0a4408c8231048608f402c8ac9052e364c0de8b7d00da07dc58e8f890b7611bc34c86970d3e02dc84e871d0efe0f2c0598641013a0ddc6114119835604440d681a3001603f407c80f3007e0ad408c8b0f08e219ec03986990d2e1a3c04e886f091e20a457e4119814e00fa088c1ad0356068c00580fd01f203cc15a80e680f709140124009801603e407e81ad034606ac004807b01e726044858a5501cb0aac073407b803a06b400481810306002c07c80fd034606ac03d8681032a0394073896081cb1a040728245024a0a1434080f3004a084c24b811112aa101c0fc894282231a0441e40f3907a239a072c0e511ce039e122883c81cb039434b86ed00ee258412287fa81cb03947ce896081cb0a147ce8245081a00944aa407b81f226bc49c8195007e01ec1a7809d8d46337c2068b0e80f70d3c3518cdf08e610ec587848f1052084c03c8afc801306040c1801d001603e407e81ad034606ac0ca807b013a091407282a90ce603cc336821302522df441e892d02c2058c1c18009123e046408d821902220b847c3827712ae039c09e8e1d004904a641e896481e70aa441e88e881cb039415582a70e0a2df44bb40e5848a19cc41e890c813b16f43d18113048a0b3c37886b101ca03cc04e81530ce619b45338b4f02562df456f409d82921664283859f1b6e19cc751809d164d03ce0aa859f20f90396025850b02a901ee00580f9030206ac0c18195003a03f40d1803f00f610342088063009603cc4d48a4f01ca24ca079c53107463272031ca4d1262269c03982b500c5039e285817480f7002c239848f003a084c00580f9030206ac0c18195007e03f40d1843b0bd213ec03c807b13522bdc52789331e7a039615a80a7160501ee00e8213001610ec03c80f9030206ac0c18195007e03f40d681a3092e01f44d3807b126101f61a98f3d00ba0ff404a8b1280f7060c2768a4d0cca0ad403984391602018c54681630be604a203cc31309da0132035c1470b32167464d8db5028a3752031caf9126211b4047909c808f00c418f8c9e806700cc37e8222806306840178335063a3252017c339066e03ca00ec00b08b203f40d681a303561d0c5b48e51107613ac0bf8183030a15241f9879503c20d6c239801d04e60b5a00ec4fb00fa116410885b30b5e16dc1dc827b1d0e0b0c0fe824f0c41002e0d581a3035a002c00c801d004f03c43e582711086080c123808700c500760ee80270211002e0b08005052e00640d681a30356039c08087cb04e23d5c03c800b023201ec0728031097600bc178830304660b5a005c383119a039c035801d027a046c2e7800b06121d2c02387cd014904f617d821902220d342e381c50fe100764668517109208642e381c1038a16e43fe801c80d711f401781cf00d6097c256851b0c961334119406b8026013484a806b082501e6730813d18fa2e64052826100f109e6730813c80c7018c0eb818b03fe0a4426d4063847e018c10bc83d0435068610b8fff06760c946fd40d38342034a111c321044509de02e8ce88467099c797401384660c9c1a28012820b084c0fe84d1020909d66188c35065630e2138ce850f9501fe03f826b932e248c51f82b5014e2b12031c2850ce60b3c031811e84bb00f44ec4175874605d2119c32704660cb418a8c948467322c1908de8824b049411980ff160d08de20684d6846708cc0928237138a0974092840d18162cfa119c26b169a0494239884b046509ae092825d046e27140928b7d15ba023411d826b05061a242038b2500ba4012135c12516fa03e459f83fd15ba08ec0498125138a11b45e5807304bb03f44a6423781f20492119c6691695087e03a8058836b006410f41a181f20064077867301ee074a0b6c66d144206844b8816d029603f40db416d836e035c0b680590c2228b405382b9056a28bc72089e4834303e40db416d829605b41fb840d1442023c228829c82db052c6fb86951c2605b45108ea105c627f45be8a2e82db)) (q (ReplayFast.packedGroup 6 0x1c607e80b70cda19a40388283048a022c0428b2e811739dc3088b2d00b60162038c2450cda01c41408025165e005459640719426005450a406780ce02dc07e80c480cf2cc40628067167a1844552807105120ff47cd87c70d361a642dd86b90d9604ec74b8c591602285c296818680cf031403380ff1601019e59880c501161eda01bcf771f35006e13a801b1a360ce468f401b86660cb469340158c72164400a804708b63ad431c8591002a011c308845b003612e414a824e803718e42c88015008e104411b80f9014a39dc308845b006e38e479286490166185c0d781a91dc6019c07e8c510b86004c08d87b310f2006a033c6390b220054023861103d500de31c8591002a011c73b8611020a00dc2d48645035218842808ee318a100de31c8591002a011c30b85a718b1006e0918cf2802b04642a5853f077a006422d811f0252005428786170c3a0be432481c304ce089c11480410221005608c80190aa204a42088dbb07ee04b42a98ee3046e06bc08f845b015206a400d808701fa005400980a3046212e413e803700ce012c06381510d1a1a5c20a4067935623740258098806f1c14167817d0ddd005600c812d003608dc08f80fd0252104408c8553010e06a41fb8ee30aa206bc2a5853f077a02a408d80b70f66115401b817700ce08c4310801501473a8c6284067979209b4237846d1565005600c8237023e006c2538105035204642a5853f077a154c31885c50c8a0be428281330442019c05184b70029006e00c812d03d604642a9812d003206a42a5853f077a116c094801b1d4615442088dbb1dc608dc0d7801301fa02dc3d980dd051a0a0c500401b8336006a094c53d0031005613d801502d1047e07c8018823304140d480190232316471c85a90c32047a082c1050031047e30b860b04d2099c0ad4105820a168c62c40dd88220fdc73b861101f2046c22a80dd0d2a1a64709868f023e33dc675814f0185047e01b88790152023c0ae8af9038e2a7201bc98b134e00dc4b5411b95ee2a6c4da805b164104162e285cb096502de0b780b701fe24c205bc10511be02dc4a2816f0c22245413f8241004a08dc49f40b7816e24c407f816e816f02dc0b7811b16fa03da08dc0b70ce6250c31c8e1d020a237c0878efb127d043e11d8024820b03e40b740f7821e2b0408280f7042a03e44cc80fd021e2b0428683f70c2208dc54087b31ad22b3a07bc10f1582085407c80f6821f03fc10a410595aa041452f810f077e2662087c21514be32ec5208efb0dbe360456741058ce62b4a07bcad7042a0414540861101ed04164cc82150cd22b5411b805b159d03de3348ad481c70a4c52e408384ae075203ec285051e06e2023c01900fa075c02381090002020c0f980f1077e036c10d820b0bb60a0c04982a703520c1c1154089818238c47aa4083808e041203ec047003203dc0844047800206bc0008019007e082c02382a700323bec0f984370d4a384c36b86eb011a08ec153801901120b3c11582530411011e00c820b007e08ec15380db1ebe384c37582cf05020024027400180fa011c0e48000808f0164023810f00fa08f40d380f703b6046c023810f027204ac08f81f5014a337c35286d711623d542ea80e305be15a41268082823f011c08780f703b603ec08f81b50ea6038c23787d08237011c087808d023501f600c812903ea1f2c00484ef00fa04e2094c1b503a20a14023810f047604a4078802503b504a6023810f012606d40e8828500321f2c153810107a617541838e410271045e3ba86b5051e190479c8172815b0a3c08b853702e5011e00c80471ece03dc3e540478252006402380010f95011e0ed8129036a016433081f508da011c0d380fb027202b408f4129803209c409481a7085904a60da80e301ee03ec0ed811f071e0b8c288888103e9046e07b81da808f00641384031802e0efc0ff846b01d100be0d08031005e011c649411988b60062088c83f038a028a06ac1cd036e199406a4089855602241168d8103e5041600b810881e701cc03a89128177258c3348960816f19a44a340b385e636ec463409f813e049c15b80e8813f0ab415480d8813b02ec12081d2802f1fcc07880f7002e1244125809d0cd2006410d807f04150276125817b040e01fe11d883c80fb06240d840278cd203ba00ec18b02f619a410d4017803200fc078818b0522002c0e8831903a61244123819e801703dc00580190b22009a005ce4101ee00642c887ca8013027c00b81ab016600fc004801d001603e407e81ad034603cc03e89ab012e02dc4d9407d8356068c0d6800b01fa03e400e8009013a005c059803f013e0a4433d869f0efe03cc08886990d1e01cc332811916062c4c2988fc108722df42dd8a9104d63d5c052807f052e023411e812b1a7e33b469e81e31836018c08283f700f9046620680b70a4e2c2c580804b0746101c64c411194a2199405b8a5881e719ec34c871d0d2a384c039845707a20ff41d983c701e6029c66f8b8b02ee2df451f40f385ce26a4174809700c626cc02e841106a502ce00b809f001603e407e81ab1d2e01cc2dd81110c221a64059871d048606ec079411188a218447cd8df70c1209445d080f3846e2a42059c6990d1e1c7443781bb08e6212c20687b0802f027c00580f90346005c07382a506921c1200bc09d0ce6) (ReplayFast.packedGroup 6 0x772023c001035206bc093800903720564018820d01d20064003844f03aa14e4123805101e207740468f5f0d4e1a9436186d7008d01460dc801d01060592023c0350ca6083a018c005006203c4000829900a200640d4842d037a09240038009089e011c334804f008a03640ac80770dda047408b4047800e113c0188005053201445cc806d000206bc124800900fa3d7413c8047034a0ecc0ff4051800a00c40788299000206bc00c81a9085a027c0de82490012001c03e807f00f23e1c2fd80510c0101fe334804f048a036406f8159059e113c29c81170dd901e622780e90372049c0ee81d503fe040c0ac846f0a72023c1d981170e4e387c1ed85d505fa01440708398808f14b42d384a10c42189c2dd83f71d8900c600081af02020b040028001035e00640d4842d003a032c04f82490012001c03e862d01ce03a40dc8127006201e40ac88af1f561a542b487810d7a406c0ce4007800206a40d78019007e08ac1548007048a03c410b4007803200040d7803f048a00640848005000206a40038047085a036c1158009039a05640de8249035e00fc140807f0532406401286eb03e6153c7c385fb0ad201442a1407f8032042400280010352001c023842d01b608ac00481cd02b209240d7803f05520a0410d8701059e087437586ed1c26153c35a80ed0a2215a40c68653010e0e6425d8ea306d63dfc6d7811320ce182c62840798372075426c812680e3168c74c40278666009a037c32d004d01ae195802680d3100401340678642009a032c31f004d018e17f802680c30ce40134033864200ca02ec2871069016e308801880af1fb45ab404b939a00344aa8ae500962c3a006c05708f2103428180570fe613bc1a1840d16fa003423c87530be605e45748efb00b61684247842907da3ab463f8e47004e3ac4844824f0c4e026c03c805d043e04341d1849720f602f4783405d80ba342c61b81411a01017602e8d0f017e30d202ec337065230c202dc057081a2df400687530be6093c31140579df60002006cefb001a0002028c4c9178100362f9840d001a1fcc5be84790326123a006c5f3081a042c77e826f04ce0d0c7c3800d00ba13c428d85cf03310036006861e809b101c013404b84760ac441e4001800e0002020c04d06a6009a00dc3a3004d002e013801b0e6e30ca003c5910032001c3e58009031d001e00382bd000a069c0254007800a09340d381370012002c003824d0526069c00482bb037a03ec028804102ce147a020cea30082395c009839100c2038a028c1bd057609341498435044a17ec2538ff8800f3d5c028800700ad014600580190cca082c028810880af164400c80d501b6081c299823d0cc636ac2cb903f1b59012e23e864b05ae3a14126813f1ed2111c03540398096009a017c351005e009a009c34d0026009a015c15f1a7a34d469d85a30c2a196a013c02700b6074c0348b0100ae2be477e826704de13bc52687f316fa0bdc2f9840d007202dc0158aff05223e6c34f877f0af62ba40bc8afd0ec22bdc4278c7f087222d47e080a1151a28042dd81c5106207f202bc02700b601a458081d316fa015c1e8805b004e00ac57f8039016e03dc03389a717161a8c34b8b6b1402068c031405780b6009c57b802700b6074c22c83d1007202dc0158aff08ae0a440348b0108ea18cc03983fd1f361a5434c8e130e3a01bc0cb80d105922a3407a87d9179a0b5c3b0805705ca134c032860c80df016c01389a703a601a4580847519be1634526402b80de009c02d81d3007200aa037c02700b601a42e48b0080d3009c02d806901ee0acc0378af90bb6019c5d889a680df009c02d81d300de03e44d3406f80b6009c237806901ee00e405b806f0fa22bfa037c05b004e08dc0e9406980b6009c03389a703a600e40348aff0c220bb434a8e130a22021c1718af90bf610345fc406980b6009c03389a7057211bc0e98039016e01a457c85fb081a2fe40438d6a80d300e405380b680cf009c02d80f903a5016e07f81af003203bc000805b0cca031202dc0d303ca019c07b82b1007202dc00c80ef057a3bf402d4067807202dc00c80ef01a6079400081a701620ad433280c50cc2016e0538200807303f401380fb03a5009e01c805b004e2df452080f701fa01fc05b403980b600e40138a61055203f407380b680b7390401c802700ce016c11b8b3c80b700e43398b3b004e019c238836d098100e63368039002a009c02d846f004e01a423882ad081a123c07e80b71c3a3e6c34a8e1301d639c4043888b01ed01a6038802700b703e433489bc8073194401382cd00d208dc30880f9165a2a8402d89ba804f00640778027018a19cc00080391df6080201cc027018a00e472080b0807300640778285004e03143398001007203dc049806f03ca009c06283d3003203bc33980010baa0a1401c80f7010b0a9c183406f803203bc1428027018a19cc0008039021e03da01cc2cd0cc23d9c055820103ca027401240278032009a015c0f9016e1144015803901fe269c5268751046e2be201cc611007100ae308802b007303fc546402b816e114422d8df70d2a1a64709871d00723a5c307829f00de3cac07f843d0b76269c580802b20ba144407b8af9010e17e4098840d075e1d7201cc0b701fe005457e8af700722802038c66d0cd201c4000801501dd))) (q (q (ReplayFast.packedGroup 6 0x11cc1e8814b11c2235c47482450a7219a44758c11014a236c049812b0055001e02b807a800b001c047846d0002001400585110d4a1a0c5e383fd07bd002e0228005000e000c0d48001006a002440a800b1419001600180190009002e0478177127a01245c34005800a0fdc0038003035200d4004800101fa023c236800b056a337c351869702ae1b7c2ea8f9e8017241c4f08a59051a3cb40484005808a001c04785110d4a1a0c34786a30d6a0ae431783f708da033400181a9006a00240008015082200fc00281070016052c4838159003200e405683b31762305c06080310cfa24cc06185d90bae0d5c02f400b800e0ae4053400780060064004803500f225a400181a912f2056400389b30c5e11ac1fe83b313520114226896911ba407c065807302e21a5434c86e30e3a0da41e34007800201e401a800912d203f446e83fd00e622bc34c868f16fa04bc45e89968007000400180fd0045000e00080070822002400b805b0006158c010808f07a201e40228037094e00ec73a82f500fa007c0098043001602e464680271949007e72d804e800f0ff4000801f002e016c00180250042023c1e880790066129c0168007099600ba016c3d100f2005c010808f00b60094001800101fa00cc01d80090ac6010c74e802303de3282011c003004a005c02d802107a20024011805300da37440b686a30d2e2dac01640338012158c65a8d531aba0dcc0118053005b19b4092401f87a20084047800300d2007c5e38000803f1ffc02084f518ee352c6a9806f1891001e208834a8007000400b80fd00b6008404780790012000c003883b00e22da2003c411071638f4020849d02d5000e1b183d11ca207b400184a7007639d4003400380d20f440f6801f1bbe000c0168737007a013c6a78c4919ba018c019404f8c3a02d201ecd530c3a02ba00fc03d003e311c0a78d54807b00f401c8c4a807b01940308c3f188a1ce40a18c40804b005c02d80090002013c1e8807900022df40528021011e002400b805b0ac60094011803708220ff46ae4037989a355c01b806100ce1ffc32f8d50804b002400b805b0ac601141e8807900022df40528021011e015c02880250462313405f8d5d082200f2028cdd10d461a5c7ce806c807b1a7401bcd4d1aae01bc6264017800203f40008009006a008400b8037000a01ec01e814b0062244a01ec03501e6023c236909d1f120ae434c80510e3a065a00bc059007a01140008021025210441fb803501e6023c17180170d49016601e83d1008a0004010808f00f200d402c805d16fa029404080f319de1fac286405d80b20084022803d011e00d40048a0d127a0a3426d4059804211b4022803d0486014601a80090002244c4f68a99051a2df453f83171ce100f602280210012374402b86a3004a1a5c11d824100b219b401e800116fa3e6c488403d8482048201bc03f13ea009411d8241151201645be84028043008401e805d008a0f4403c80350002239c46e88e911b2090403588eb16fa029446d808100a2024c1fe803719e901ae01a80790cda237202ec02100f200d402288e70ce6237201ec02100f200d4000803d01fa237201ec021007a01e400080fd0ce6239a01ec07900b6000407e88e88043008402d805d001200d482c848b006a01e4000803d13b2268c3368b7d13b900f6339803d16fa2f1202ec05b00f200d402e80971365017601a8079135e00244b4803f0a660f440008b7d014a04bc1fe805d08221f242b18d5c80bb01e401a89af001225a401f853300d60024000805d1aad01ae000803500f226bc004801b009e26a202ec04f0ac50086035807f004100de3f58cee804300d403c8989001225a406b8051006e14b422886090d361ae402e81150486008203fc07900d6035c02880010506137403f8059130e19b45be899480ff000401b852d08b6114443082ad04823e7434c86cb0d361ae414180790012000400781870f6a25d2035c45107fa01e4004807f00d60904430813504b225cc08a81ca80ff01e401a8009135e25a44c49083007d00de228800108b6316471c85bb04fa00da035c0590ce6264a00cc0190001009e0358027193901f66eb8c8100de373203cc0f9000101d6122800e80db098c0a5853504c9008e01a8009007e008c50485330322049202bc2830502052a028c07300ea2362027c459107613ac466855e803311cc00c404781e602042ce85970b3e34146838d03101e1d62022c0fd000100d607f800080630a3c08a824300ea16fc7078196803b007404a866d00ad00765ad87ed1625006626185a31075005e34780390185003e02680391019001e70b81fa800b0a44147814a800300140068031001200040d7800700fa06a4123800f0372081411f883d004a052c07881be801f00040d781a9000e002403e8031000a091c0068001077e1b7c686847d04aa02942ea800f041a049c08181d5025614e4015400f84aa091c007808503be009411a400f845e00940a640058062002400081af000e01f431681a9000a006404f800f0cd2013c10380d902b208e4073801d019e0a6407882cb008a033403b80250dd607c435e819d1f0e00d40d985690a8631e45ba849b03d1003e0028001035e006401881a904b603a41068247011207fc7c38047001206e400b801d08c213ac0074017915e1a547098f5f002e) (ReplayFast.packedGroup 4 0x6a43f3800900ae12c2005c003000a00d449a8013000600240028035140a0a3400380010822002c00782431522016c00e400b800e00040018009000a00d4502828d00f226ac1fb8b7d158a02340f34007800a000c01a80090002011400589350026001c72080030016001401a800100120114502893500262c3c00e845b00b63f645488d43022a2c0c02380108027000c0048005006a28140d4801514a200fc0ac801906ca2c0a005c0450002002c00a8815048a00360d48079000a000c3f3883d12b219a44ab400b80f2000c0028035008a00040058b7d00960034339850d12ad00360028079000600a4073400b800a000c01a80010a7a0072003ca05161e24d452888b5101500160058005073e001a005c0050002001c00585a50875002e003800503520024020802f07223a8c0268d66800f001c002800108e200d400480fd091e116c22c800d105a002c3398665141a1fa4585805500360134666400b8012158c01a803f0cda014c5a7804d0036380a003c00101fa002c01a8079135e003458e82b908de001c01f8005000224e403987d1213a2b2404385fb17f1002e00080fd000e003405d800d00f2001c072825c800f001426b8000800b10340004003800a000c0d480790012000400c804507fa001c07382a5181e1c12003c015000e)) (q (ReplayFast.packedGroup 2 0x1e400288e3055600344aa800900ae001c00082450ce60b3c4ab86ef0d1e10441fb803900b62464064400d8016000c002800707ee000420880150022003c4ab8245007201dc00686ef16fa1a3c7ac8926801f002c122800e8023001c00084110012002c02b8005000601e403a88e2801f002c03c80050006) (ReplayFast.packedGroup 0 0x203f400580030012015c0038001082201d2001c00b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29116 : (runProg 6 (evenMask 217) (s29116,get4 s29116 0) p29116).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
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
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [12] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [12] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [12] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [12] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h12 h20 h42 h64 h72 h76 h80 h88 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29116 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4378,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1360,Z5454,Z1360,Z1360⟩,⟨(R u12 Z2251 12),(R Z6604 u104 104),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3042,(R Z7797 u104 104),Z3042,Z3042⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4575,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u29 Z1502 29),Z5588,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2424 109),(R Z6834 u68 68),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3327⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5101,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R Z1788 u39 39),Z5716,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2616 113),Z7208,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3645⟩,⟨⟨(R u88 Z1132 88),Z5231,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1950,(R Z6002 u68 68),Z1950,Z1950⟩,⟨(R u103 Z2827 103),Z7524,(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4447,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1403,Z5495,Z1403,Z1403⟩,⟨(R u45 Z2306 45),(R (R (R Z6723 u68 68) u70 70) u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨(R Z559 u76 76),Z4678,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1536 93),Z5613,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2510 113),(R Z6864 u68 68),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3460⟩,⟨⟨(R Z931 u84 84),Z5126,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1825,Z5755,Z1825,Z1825⟩,⟨(R u113 Z2708 113),(R Z7257 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3713⟩,⟨⟨(R u88 Z1229 88),Z5254,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2041,(R Z6204 u104 104),Z2041,Z2041⟩,⟨Z2867,Z7557,Z2867,Z2867⟩,Z4151⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4496,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u12 Z1425 12),Z5522,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2328 109),(R Z6766 u68 68),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3183⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4708,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1591 93),Z5653,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2528 49),(R Z6960 u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3539⟩,⟨⟨(R u20 Z992 20),Z5152,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1846,Z5805,Z1846,Z1846⟩,⟨Z2763,(R Z7345 u104 104),Z2763,Z2763⟩,Z3761⟩,⟨⟨(R u93 Z1287 93),Z5279,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u42 Z2152 42),Z6358,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u42 Z2966 42),Z7620,(R u42 Z2966 42),(R u42 Z2966 42)⟩,Z4203⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4536,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1478 29),Z5550,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2364 109),(R Z6802 u68 68),(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R Z3261 u128 128)⟩,⟨⟨Z696,Z5064,Z696,Z696⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5679,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2577 49),(R (R Z7087 u71 71) u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3591⟩,⟨⟨(R u93 Z1076 93),Z5188,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5868,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2783,Z7390,Z2783,Z2783⟩,Z3830⟩,⟨⟨Z1335,Z5420,Z1335,Z1335⟩,⟨Z2215,Z6426,Z2215,Z2215⟩,⟨(R Z3021 u60 60),Z7718,(R Z3021 u60 60),(R Z3021 u60 60)⟩,Z4251⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4402,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1381,Z5460,Z1381,Z1381⟩,⟨(R u12 Z2260 12),(R Z6620 u104 104),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3051,(R Z7810 u104 104),Z3051,Z3051⟩⟩,⟨⟨(R u12 Z513 12),Z4599,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1506 29),Z5596,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u64 Z2452 64),(R Z6841 u68 68),(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3373⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5110,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u103 Z1798 103),Z5723,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u20 Z2638 20),Z7216,(R u20 Z2638 20),(R u20 Z2638 20)⟩,Z3656⟩,⟨⟨Z1148,Z5236,Z1148,Z1148⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z6012 u68 68),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2831,Z7534,Z2831,Z2831⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4454,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1409,Z5501,Z1409,Z1409⟩,⟨(R u109 Z2314 109),(R (R Z6737 u68 68) u71 71),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R u124 Z3104 124) u128 128)⟩,⟨⟨(R Z563 u76 76),Z4690,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1555 29),Z5621,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2514 113),(R Z6875 u68 68),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3465⟩,⟨⟨Z936,Z5133,Z936,Z936⟩,⟨Z1829,Z5760,Z1829,Z1829⟩,⟨(R u113 Z2720 113),Z7273,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3719⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),Z5259,(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨(R (R Z2052 u8 8) u39 39),Z6210,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R (R Z2887 u104 104) u128 128),Z7582,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩,Z4170⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z4507,(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨(R u124 Z1443 124),Z5530,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2332 45),(R Z6772 u68 68),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3206 u128 128)⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4718,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1595 93),Z5659,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2550 113),(R (R Z6993 u70 70) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3564⟩,⟨⟨(R u20 Z999 20),Z5159,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1865 u104 104),Z5810,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2770,Z7349,Z2770,Z2770⟩,Z3767⟩,⟨⟨Z1307,Z5284,Z1307,Z1307⟩,⟨(R u42 Z2159 42),Z6374,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨Z2979,Z7690,Z2979,Z2979⟩,Z4211⟩⟩,⟨⟨⟨(R u65 Z447 65),Z4540,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1485 93),Z5558,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2386 45),(R Z6808 u68 68),(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u64 Z3268 64)⟩,⟨⟨(R Z745 u16 16),Z5071,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u42 Z1723 42),Z5697,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u49 Z2587 49),(R Z7165 u71 71),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3613⟩,⟨⟨Z1091,Z5211,Z1091,Z1091⟩,⟨Z1930,(R (R Z5958 u68 68) u71 71),Z1930,Z1930⟩,⟨Z2787,Z7495,Z2787,Z2787⟩,Z3854⟩,⟨⟨Z1344,Z5430,Z1344,Z1344⟩,⟨Z2235,Z6440,Z2235,Z2235⟩,⟨Z3025,Z7735,Z3025,Z3025⟩,Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4415,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1385,Z5468,Z1385,Z1385⟩,⟨(R u124 Z2285 124),Z6638,(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R u124 Z3086 124)⟩,⟨⟨(R u12 Z520 12),Z4606,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u29 Z1510 29),Z5602,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2490 49),(R (R Z6848 u68 68) u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3437⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5115,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1815,Z5741,Z1815,Z1815⟩,⟨Z2660,Z7243,Z2660,Z2660⟩,Z3689⟩,⟨⟨(R Z1170 u24 24),Z5243,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R (R Z1976 u70 70) u104 104),(R Z6022 u68 68),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z2840,(R Z7542 u104 104),Z2840,Z2840⟩,Z4123⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z4468,(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨Z1413,Z5508,Z1413,Z1413⟩,⟨(R u109 Z2318 109),(R Z6754 u68 68),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u12 Z569 12),Z4694,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1565 29),Z5641,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2518 113),(R (R Z6909 u70 70) u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3512⟩,⟨⟨Z980,Z5138,Z980,Z980⟩,⟨Z1833,Z5778,Z1833,Z1833⟩,⟨Z2748,(R Z7312 u104 104),Z2748,Z2748⟩,Z3735⟩,⟨⟨(R u88 (R Z1249 u84 84) 88),Z5266,(R u88 (R Z1249 u84 84) 88),(R u88 (R Z1249 u84 84) 88)⟩,⟨Z2083,Z6250,Z2083,Z2083⟩,⟨(R u113 Z2928 113),(R Z7589 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4175⟩⟩,⟨⟨⟨Z255,Z4518,Z255,Z255⟩,⟨(R u29 Z1468 29),Z5536,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 (R u42 Z2336 42) 45),(R Z6793 u68 68),(R u45 (R u42 Z2336 42) 45),(R u45 (R u42 Z2336 42) 45)⟩,Z3211⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4731,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5667,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u113 Z2554 113),(R (R Z7011 u70 70) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3570⟩,⟨⟨(R u20 Z1009 20),Z5164,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R (R Z1869 u68 68) u104 104),Z5853,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2774,Z7364,Z2774,Z2774⟩,Z3793⟩,⟨⟨Z1316,Z5302,Z1316,Z1316⟩,⟨Z2189,Z6406,Z2189,Z2189⟩,⟨Z2990,Z7699,Z2990,Z2990⟩,Z4231⟩⟩,⟨⟨⟨(R u12 Z471 12),Z4550,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1490 93),Z5576,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2409 109),(R Z6813 u68 68),(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u64 Z3278 64)⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5090,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1754,Z5703,Z1754,Z1754⟩,⟨(R u113 Z2602 113),Z7178,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3617⟩,⟨⟨(R Z1116 u24 24),Z5218,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1938,(R Z5978 u68 68),Z1938,Z1938⟩,⟨(R Z2813 u39 39),Z7512,(R Z2813 u39 39),(R Z2813 u39 39)⟩,Z3868⟩,⟨⟨Z1349,Z5438,Z1349,Z1349⟩,⟨Z2239,Z6510,Z2239,Z2239⟩,⟨(R u124 Z3030 124),Z7748,(R u124 Z3030 124),(R u124 Z3030 124)⟩,Z4351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4427,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1394,Z5476,Z1394,Z1394⟩,⟨(R u45 Z2300 45),Z6682,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u124 Z3093 124)⟩,⟨⟨Z551,Z4619,Z551,Z551⟩,⟨(R u93 Z1532 93),Z5607,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2506 113),(R (R Z6856 u68 68) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3454⟩,⟨⟨Z926,Z5121,Z926,Z926⟩,⟨Z1821,Z5746,Z1821,Z1821⟩,⟨(R u124 Z2671 124),Z7248,(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3707⟩,⟨⟨(R u88 Z1179 88),Z5248,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R (R u103 (R Z2026 u71 71) 103) u104 104),Z6182,(R (R u103 (R Z2026 u71 71) 103) u104 104),(R (R u103 (R Z2026 u71 71) 103) u104 104)⟩,⟨(R u64 Z2851 64),Z7547,(R u64 Z2851 64),(R u64 Z2851 64)⟩,Z4143⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4490,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z1418 20),Z5517,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2322 109),(R Z6758 u68 68),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3158⟩,⟨⟨(R u12 Z579 12),Z4703,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1569 29),Z5646,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2523 49),(R Z6948 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3531⟩,⟨⟨(R Z985 u84 84),Z5144,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1837,Z5784,Z1837,Z1837⟩,⟨Z2754,(R Z7324 u104 104),Z2754,Z2754⟩,Z3756⟩,⟨⟨(R u29 Z1261 29),Z5272,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2128 109),Z6278,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2942,(R Z7609 u104 104),Z2942,Z2942⟩,Z4187⟩⟩,⟨⟨⟨Z317,Z4531,Z317,Z317⟩,⟨(R u29 Z1473 29),Z5541,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2357 109),(R (R Z6798 u68 68) u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3237⟩,⟨⟨(R Z692 u16 16),Z5060,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5674,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2558 113),(R Z7029 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3577⟩,⟨⟨(R u29 Z1044 29),Z5182,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1880 45),Z5859,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2779,(R Z7373 u104 104),Z2779,Z2779⟩,Z3811⟩,⟨⟨Z1328,Z5308,Z1328,Z1328⟩,⟨Z2210,(R Z6418 u104 104),Z2210,Z2210⟩,⟨Z3016,(R Z7709 u104 104),Z3016,Z3016⟩,Z4239⟩⟩,⟨⟨⟨Z491,Z4565,Z491,Z491⟩,⟨(R u93 Z1496 93),Z5582,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2420 109),(R Z6830 u68 68),(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R u64 (R Z3285 u60 60) 64)⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5096,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R Z1762 u106 106),Z5711,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2612 113),Z7185,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3633⟩,⟨⟨Z1120,Z5224,Z1120,Z1120⟩,⟨Z1945,(R Z5992 u68 68),Z1945,Z1945⟩,⟨(R u103 Z2819 103),Z7516,(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3876⟩,⟨⟨Z1356,Z5443,Z1356,Z1356⟩,⟨(R u42 Z2243 42),(R Z6540 u104 104),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u124 Z3034 124),(R Z7769 u104 104),(R u124 Z3034 124),(R u124 Z3034 124)⟩,Z4366⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4379,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1362,Z5455,Z1362,Z1362⟩,⟨(R u42 Z2253 42),(R Z6608 u104 104),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3043,(R Z7798 u104 104),Z3043,Z3043⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4583,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1503 29),Z5589,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2435,(R Z6836 u68 68),Z2435,Z2435⟩,Z3333⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5102,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1789,Z5719,Z1789,Z1789⟩,⟨(R u113 Z2617 113),Z7209,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3649⟩,⟨⟨(R u88 Z1134 88),Z5233,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1956,(R Z6006 u68 68),Z1956,Z1956⟩,⟨Z2828,Z7526,Z2828,Z2828⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4450,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1406,Z5497,Z1406,Z1406⟩,⟨(R u45 Z2308 45),(R (R Z6724 u68 68) u70 70),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R (R u124 Z3101 124) u128 128)⟩,⟨⟨(R Z560 u76 76),Z4679,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1552,Z5615,Z1552,Z1552⟩,⟨(R u113 Z2511 113),(R Z6866 u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3462⟩,⟨⟨(R Z932 u84 84),Z5127,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1826,Z5756,Z1826,Z1826⟩,⟨(R u113 Z2713 113),Z7259,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3715⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),Z5256,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z2042,Z6206,Z2042,Z2042⟩,⟨(R u88 Z2870 88),Z7559,(R u88 Z2870 88),(R u88 Z2870 88)⟩,Z4155⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4498,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 (R u12 Z1427 12) 20),Z5526,(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨Z2329,(R Z6768 u68 68),Z2329,Z2329⟩,Z3201⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4714,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1592 93),Z5654,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2530 49),(R (R Z6963 u70 70) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3540⟩,⟨⟨(R u20 Z993 20),Z5153,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1847,Z5806,Z1847,Z1847⟩,⟨Z2764,Z7346,Z2764,Z2764⟩,Z3762⟩,⟨⟨(R u93 Z1293 93),Z5280,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u42 Z2156 42),Z6360,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R Z2968 u60 60),Z7625,(R Z2968 u60 60),(R Z2968 u60 60)⟩,Z4206⟩⟩,⟨⟨⟨(R u65 Z440 65),Z4537,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1481 29),Z5554,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2365 109),(R Z6803 u68 68),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3263⟩,⟨⟨(R u80 Z709 80),Z5067,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5693,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2578 49),(R Z7089 u71 71),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3593⟩,⟨⟨(R u93 Z1077 93),Z5189,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1924,Z5871,Z1924,Z1924⟩,⟨Z2784,Z7490,Z2784,Z2784⟩,Z3843⟩,⟨⟨Z1336,Z5426,Z1336,Z1336⟩,⟨Z2223,Z6430,Z2223,Z2223⟩,⟨(R Z3022 u60 60),Z7725,(R Z3022 u60 60),(R Z3022 u60 60)⟩,Z4252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4403,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1382,Z5462,Z1382,Z1382⟩,⟨Z2273,(R Z6624 u104 104),Z2273,Z2273⟩,⟨(R u124 Z3080 124),Z7825,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u12 Z515 12),Z4602,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u29 Z1507 29),Z5597,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2457 u16 16),(R Z6842 u68 68),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3385⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5111,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1799,Z5724,Z1799,Z1799⟩,⟨(R u20 Z2647 20),Z7220,(R u20 Z2647 20),(R u20 Z2647 20)⟩,Z3672⟩,⟨⟨Z1160,Z5237,Z1160,Z1160⟩,⟨(R (R Z1973 u70 70) u104 104),(R Z6014 u68 68),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨(R u103 Z2832 103),(R Z7539 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4462,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1410,Z5502,Z1410,Z1410⟩,⟨(R u109 Z2315 109),(R (R Z6742 u68 68) u71 71),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3105⟩,⟨⟨Z564,Z4691,Z564,Z564⟩,⟨(R u29 Z1556 29),Z5623,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2515 113),(R Z6876 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3467⟩,⟨⟨(R u20 Z941 20),Z5134,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1830,Z5774,Z1830,Z1830⟩,⟨Z2731,Z7275,Z2731,Z2731⟩,Z3722⟩,⟨⟨(R u88 (R u72 Z1241 72) 88),Z5262,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R (R Z2053 u8 8) u39 39),Z6214,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u49 Z2895 49),Z7583,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4171⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4510,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u124 Z1446 124),Z5531,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2333 45),(R Z6773 u68 68),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4719,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1604,Z5661,Z1604,Z1604⟩,⟨(R u113 Z2551 113),(R Z6994 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3566⟩,⟨⟨(R u20 Z1003 20),Z5160,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R (R Z1866 u68 68) u104 104),Z5812,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2771,Z7355,Z2771,Z2771⟩,Z3769⟩,⟨⟨Z1309,Z5298,Z1309,Z1309⟩,⟨(R u42 Z2160 42),Z6378,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u124 Z2983 124),Z7691,(R u124 Z2983 124),(R u124 Z2983 124)⟩,Z4214⟩⟩,⟨⟨⟨Z455,Z4546,Z455,Z455⟩,⟨(R u93 Z1486 93),Z5572,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2394 45),(R (R Z6810 u68 68) u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u64 Z3272 64)⟩,⟨⟨(R Z747 u16 16),Z5072,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1735,Z5698,Z1735,Z1735⟩,⟨(R u49 Z2589 49),Z7174,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3614⟩,⟨⟨Z1095,Z5212,Z1095,Z1095⟩,⟨Z1931,(R Z5962 u68 68),Z1931,Z1931⟩,⟨Z2796,Z7496,Z2796,Z2796⟩,Z3856⟩,⟨⟨Z1345,Z5431,Z1345,Z1345⟩,⟨Z2236,Z6444,Z2236,Z2236⟩,⟨(R u124 Z3026 124),(R Z7741 u104 104),(R u124 Z3026 124),(R u124 Z3026 124)⟩,Z4334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4418,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1388,Z5469,Z1388,Z1388⟩,⟨(R (R Z2290 u76 76) u106 106),Z6654,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,(R u124 Z3087 124)⟩,⟨⟨(R u12 Z522 12),Z4614,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1527 93),Z5603,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2492 49),(R Z6849 u68 68),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3439⟩,⟨⟨Z883,Z5116,Z883,Z883⟩,⟨Z1818,Z5742,Z1818,Z1818⟩,⟨(R u124 Z2662 124),Z7244,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3690⟩,⟨⟨(R Z1172 u24 24),Z5245,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2015 103),(R Z6049 u70 70),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2841,(R Z7543 u104 104),Z2841,Z2841⟩,Z4131⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4470,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1414,Z5510,Z1414,Z1414⟩,⟨(R u109 Z2319 109),(R Z6755 u68 68),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u12 Z573 12),Z4695,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1566 29),Z5642,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2519 113),(R Z6919 u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3527⟩,⟨⟨Z982,Z5139,Z982,Z982⟩,⟨Z1834,Z5779,Z1834,Z1834⟩,⟨Z2749,Z7318,Z2749,Z2749⟩,Z3737⟩,⟨⟨Z1254,Z5267,Z1254,Z1254⟩,⟨(R u45 (R u42 Z2084 42) 45),Z6254,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R u113 Z2933 113),(R Z7605 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4182⟩⟩,⟨⟨⟨Z264,Z4519,Z264,Z264⟩,⟨(R u29 Z1469 29),Z5537,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2337 45),(R Z6795 u68 68),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u64 Z3216 64)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4732,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5668,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u113 Z2555 113),(R (R Z7013 u70 70) u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3572⟩,⟨⟨(R (R u20 Z1011 20) u24 24),Z5178,(R (R u20 Z1011 20) u24 24),(R (R u20 Z1011 20) u24 24)⟩,⟨(R (R Z1870 u68 68) u104 104),Z5855,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2775,(R Z7370 u104 104),Z2775,Z2775⟩,Z3794⟩,⟨⟨Z1317,Z5303,Z1317,Z1317⟩,⟨Z2197,Z6408,Z2197,Z2197⟩,⟨(R Z2997 u106 106),(R Z7705 u104 104),(R Z2997 u106 106),(R Z2997 u106 106)⟩,Z4235⟩⟩,⟨⟨⟨(R u42 (R u12 Z472 12) 42),Z4551,(R u42 (R u12 Z472 12) 42),(R u42 (R u12 Z472 12) 42)⟩,⟨(R u93 Z1491 93),Z5577,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6814 u68 68),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,(R u64 Z3279 64)⟩,⟨⟨(R u80 Z806 80),Z5091,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1759 u106 106),Z5704,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2603 113),(R Z7180 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3618⟩,⟨⟨(R Z1117 u24 24),Z5220,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1940,(R Z5980 u68 68),Z1940,Z1940⟩,⟨Z2815,Z7513,Z2815,Z2815⟩,Z3873⟩,⟨⟨Z1350,Z5439,Z1350,Z1350⟩,⟨Z2240,Z6514,Z2240,Z2240⟩,⟨(R u124 Z3031 124),Z7749,(R u124 Z3031 124),(R u124 Z3031 124)⟩,Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4428,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1395,Z5477,Z1395,Z1395⟩,⟨(R u45 Z2302 45),Z6684,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u124 Z3094 124)⟩,⟨⟨Z555,Z4620,Z555,Z555⟩,⟨(R u93 Z1533 93),Z5608,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2507 113),(R (R Z6857 u68 68) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3455⟩,⟨⟨Z927,Z5122,Z927,Z927⟩,⟨Z1822,Z5748,Z1822,Z1822⟩,⟨(R Z2677 u84 84),(R Z7249 u104 104),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3708⟩,⟨⟨(R u88 Z1181 88),Z5249,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R (R u103 (R Z2027 u71 71) 103) u104 104),Z6190,(R (R u103 (R Z2027 u71 71) 103) u104 104),(R (R u103 (R Z2027 u71 71) 103) u104 104)⟩,⟨Z2852,Z7549,Z2852,Z2852⟩,Z4146⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4492,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u12 Z1419 12),Z5519,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2324 109),(R Z6759 u68 68),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u64 Z3169 64)⟩,⟨⟨(R u12 Z580 12),Z4704,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1580 93),Z5648,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2524 49),(R (R Z6951 u70 70) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3533⟩,⟨⟨(R Z986 u84 84),Z5146,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1838,Z5785,Z1838,Z1838⟩,⟨Z2756,Z7325,Z2756,Z2756⟩,Z3758⟩,⟨⟨Z1278,Z5273,Z1278,Z1278⟩,⟨(R Z2133 u106 106),Z6349,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2946,Z7612,Z2946,Z2946⟩,Z4188⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u39 39),Z4533,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1474 29),Z5546,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2358 109),(R Z6799 u68 68),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z693 u16 16),Z5061,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5675,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2574,(R Z7042 u71 71),Z2574,Z2574⟩,Z3578⟩,⟨⟨(R u29 Z1056 29),Z5183,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5862,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2780,Z7377,Z2780,Z2780⟩,Z3821⟩,⟨⟨Z1329,Z5309,Z1329,Z1329⟩,⟨Z2211,(R Z6420 u104 104),Z2211,Z2211⟩,⟨Z3018,Z7713,Z3018,Z3018⟩,Z4246⟩⟩,⟨⟨⟨Z502,Z4566,Z502,Z502⟩,⟨(R u93 Z1499 93),Z5583,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2421 109),(R (R Z6831 u68 68) u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3319⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5097,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R Z1763 u106 106),Z5712,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2613 113),Z7202,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3635⟩,⟨⟨(R Z1121 u24 24),Z5226,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1946,(R Z5994 u68 68),Z1946,Z1946⟩,⟨(R u103 Z2821 103),Z7517,(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3877⟩,⟨⟨Z1357,Z5449,Z1357,Z1357⟩,⟨(R u42 Z2244 42),Z6548,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u124 Z3035 124),(R Z7770 u104 104),(R u124 Z3035 124),(R u124 Z3035 124)⟩,Z4367⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4380,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1364,Z5458,Z1364,Z1364⟩,⟨(R u42 (R u12 Z2255 12) 42),(R Z6612 u104 104),(R u42 (R u12 Z2255 12) 42),(R u42 (R u12 Z2255 12) 42)⟩,⟨Z3044,(R Z7800 u104 104),Z3044,Z3044⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4587,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u29 Z1504 29),Z5593,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u64 Z2441 64),(R Z6839 u68 68),(R u64 Z2441 64),(R u64 Z2441 64)⟩,Z3337⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5103,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 Z1796 103),Z5720,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2626,Z7210,Z2626,Z2626⟩,Z3651⟩,⟨⟨(R u88 Z1136 88),Z5234,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1967,(R Z6008 u68 68),Z1967,Z1967⟩,⟨(R u103 Z2829 103),Z7528,(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4451,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1407,Z5498,Z1407,Z1407⟩,⟨(R u45 Z2312 45),(R (R Z6726 u68 68) u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u124 Z3102 124)⟩,⟨⟨(R Z561 u76 76),Z4686,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1553,Z5616,Z1553,Z1553⟩,⟨(R u113 Z2512 113),(R Z6869 u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3463⟩,⟨⟨(R Z933 u84 84),Z5129,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1827,Z5757,Z1827,Z1827⟩,⟨(R u113 Z2714 113),(R Z7265 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3716⟩,⟨⟨(R u88 Z1231 88),Z5257,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z2044,Z6207,Z2044,Z2044⟩,⟨(R u88 Z2873 88),(R Z7580 u104 104),(R u88 Z2873 88),(R u88 Z2873 88)⟩,Z4166⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4499,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 (R u12 Z1430 12) 20),Z5527,(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨(R u45 (R u42 Z2330 42) 45),(R Z6770 u68 68),(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,Z3202⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4715,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1593 93),Z5657,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2532 49),(R Z6966 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3559⟩,⟨⟨(R u20 Z997 20),Z5155,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1852,Z5807,Z1852,Z1852⟩,⟨Z2768,Z7347,Z2768,Z2768⟩,Z3763⟩,⟨⟨(R u93 Z1299 93),Z5281,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u42 Z2157 42),(R Z6370 u104 104),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u124 Z2973 124),Z7688,(R u124 Z2973 124),(R u124 Z2973 124)⟩,Z4207⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4538,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1483 29),Z5555,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2383 45),(R Z6804 u68 68),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u64 Z3266 64)⟩,⟨⟨(R Z722 u70 70),Z5068,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5694,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2579 49),(R Z7090 u71 71),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3594⟩,⟨⟨(R u93 Z1082 93),Z5192,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1925,(R Z5922 u104 104),Z1925,Z1925⟩,⟨Z2785,(R Z7493 u104 104),Z2785,Z2785⟩,Z3850⟩,⟨⟨Z1341,Z5427,Z1341,Z1341⟩,⟨Z2224,Z6432,Z2224,Z2224⟩,⟨(R Z3023 u60 60),(R Z7733 u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩,Z4326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4404,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1383,Z5463,Z1383,Z1383⟩,⟨(R u124 Z2274 124),Z6630,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3081 124),Z7835,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u12 Z518 12),Z4603,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1508 29),Z5598,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u80 Z2474 80),(R Z6843 u68 68),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3433⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5113,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 Z1808 103),Z5738,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2649 u60 60),Z7221,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3674⟩,⟨⟨Z1167,Z5238,Z1167,Z1167⟩,⟨(R (R Z1974 u70 70) u104 104),(R Z6016 u68 68),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R u103 Z2833 103),(R Z7540 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3891⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4466,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1411,Z5504,Z1411,Z1411⟩,⟨(R u109 Z2316 109),(R Z6750 u68 68),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u12 Z567 12),Z4692,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1557 29),Z5624,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2516 113),(R Z6878 u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3509⟩,⟨⟨(R u20 Z943 20),Z5136,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨Z1831,Z5775,Z1831,Z1831⟩,⟨Z2734,Z7285,Z2734,Z2734⟩,Z3724⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),Z5263,(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R (R Z2054 u8 8) u39 39),Z6218,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R u113 Z2921 113),Z7584,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4172⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4514,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u124 Z1452 124),Z5532,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 (R u42 Z2334 42) 45),(R Z6774 u68 68),(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4720,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1606,Z5662,Z1606,Z1606⟩,⟨(R u113 Z2552 113),(R (R Z7009 u70 70) u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3568⟩,⟨⟨(R u20 Z1004 20),Z5161,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R (R Z1867 u68 68) u104 104),Z5813,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2772,Z7357,Z2772,Z2772⟩,Z3771⟩,⟨⟨Z1310,Z5299,Z1310,Z1310⟩,⟨(R u42 Z2161 42),Z6382,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u124 Z2985 124),Z7692,(R u124 Z2985 124),(R u124 Z2985 124)⟩,Z4215⟩⟩,⟨⟨⟨Z459,Z4547,Z459,Z459⟩,⟨(R u93 Z1487 93),Z5573,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2395 45),(R Z6811 u68 68),(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u64 Z3273 64)⟩,⟨⟨(R Z748 u16 16),Z5088,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1750,Z5700,Z1750,Z1750⟩,⟨(R u49 Z2590 49),Z7175,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3615⟩,⟨⟨Z1101,Z5216,Z1101,Z1101⟩,⟨Z1936,(R Z5966 u68 68),Z1936,Z1936⟩,⟨Z2805,Z7497,Z2805,Z2805⟩,Z3861⟩,⟨⟨Z1347,Z5432,Z1347,Z1347⟩,⟨Z2237,(R Z6504 u104 104),Z2237,Z2237⟩,⟨(R u124 Z3028 124),(R Z7742 u104 104),(R u124 Z3028 124),(R u124 Z3028 124)⟩,Z4347⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4422,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1389,Z5471,Z1389,Z1389⟩,⟨(R u45 Z2298 45),Z6656,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u124 Z3088 124)⟩,⟨⟨Z531,Z4615,Z531,Z531⟩,⟨(R u93 Z1530 93),Z5604,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2496 49),(R Z6850 u68 68),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3451⟩,⟨⟨(R u20 Z894 20),Z5117,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1819,Z5743,Z1819,Z1819⟩,⟨(R u124 Z2665 124),Z7245,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3691⟩,⟨⟨(R u88 Z1175 88),Z5246,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z6072 u70 70) u104 104),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u64 Z2842 64),(R Z7544 u104 104),(R u64 Z2842 64),(R u64 Z2842 64)⟩,Z4138⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4471,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z1415 20),Z5512,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2320 109),(R (R Z6756 u68 68) u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u12 Z574 12),Z4696,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1567 29),Z5643,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2521 113),(R Z6925 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3528⟩,⟨⟨(R Z983 u84 84),Z5142,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1835,Z5781,Z1835,Z1835⟩,⟨Z2750,Z7321,Z2750,Z2750⟩,Z3739⟩,⟨⟨(R u29 Z1255 29),Z5268,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2121 109),Z6266,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2934 113),(R Z7606 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4183⟩⟩,⟨⟨⟨Z267,Z4520,Z267,Z267⟩,⟨(R u29 Z1470 29),Z5538,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2338 45),(R Z6796 u68 68),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3228⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5058,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u88 (R u80 Z1649 80) 88),Z5670,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u113 Z2556 113),(R Z7016 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3574⟩,⟨⟨(R (R u20 Z1015 20) u24 24),Z5179,(R (R u20 Z1015 20) u24 24),(R (R u20 Z1015 20) u24 24)⟩,⟨Z1871,Z5856,Z1871,Z1871⟩,⟨Z2777,(R Z7371 u104 104),Z2777,Z2777⟩,Z3795⟩,⟨⟨Z1321,Z5305,Z1321,Z1321⟩,⟨Z2199,Z6409,Z2199,Z2199⟩,⟨Z2999,(R Z7706 u104 104),Z2999,Z2999⟩,Z4236⟩⟩,⟨⟨⟨(R u42 (R u12 Z475 12) 42),Z4552,(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,⟨(R u93 Z1493 93),Z5579,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2411 109),(R Z6815 u68 68),(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R u64 Z3280 64)⟩,⟨⟨(R u80 Z807 80),Z5092,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1760 u106 106),Z5707,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2604 113),Z7181,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3619⟩,⟨⟨(R Z1118 u24 24),Z5221,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1941,(R Z5986 u68 68),Z1941,Z1941⟩,⟨(R u103 Z2816 103),(R Z7514 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3874⟩,⟨⟨Z1354,Z5441,Z1354,Z1354⟩,⟨Z2241,Z6518,Z2241,Z2241⟩,⟨(R u124 Z3032 124),Z7751,(R u124 Z3032 124),(R u124 Z3032 124)⟩,Z4354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4430,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1400,Z5480,Z1400,Z1400⟩,⟨(R u45 Z2303 45),Z6690,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u124 Z3098 124)⟩,⟨⟨Z556,Z4675,Z556,Z556⟩,⟨(R u93 Z1534 93),Z5611,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2508 113),(R (R Z6858 u68 68) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3456⟩,⟨⟨Z928,Z5123,Z928,Z928⟩,⟨Z1823,Z5749,Z1823,Z1823⟩,⟨Z2681,Z7250,Z2681,Z2681⟩,Z3710⟩,⟨⟨(R u88 Z1183 88),Z5252,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R (R u103 (R Z2028 u71 71) 103) u104 104),Z6193,(R (R u103 (R Z2028 u71 71) 103) u104 104),(R (R u103 (R Z2028 u71 71) 103) u104 104)⟩,⟨(R u64 Z2854 64),Z7552,(R u64 Z2854 64),(R u64 Z2854 64)⟩,Z4147⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4494,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 (R u12 Z1421 12) 20),Z5520,(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R u109 Z2325 109),(R Z6761 u68 68),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u64 Z3172 64)⟩,⟨⟨(R u12 Z581 12),Z4706,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1583 93),Z5649,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2525 49),(R Z6953 u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3536⟩,⟨⟨Z988,Z5147,Z988,Z988⟩,⟨Z1840,Z5788,Z1840,Z1840⟩,⟨Z2757,Z7327,Z2757,Z2757⟩,Z3759⟩,⟨⟨(R u93 Z1281 93),Z5275,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u42 Z2150 42),Z6350,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u42 Z2956 42),Z7618,(R u42 Z2956 42),(R u42 Z2956 42)⟩,Z4195⟩⟩,⟨⟨⟨(R (R Z325 u8 8) u39 39),Z4534,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u29 Z1476 29),Z5547,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2359 109),(R Z6800 u68 68),(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R Z3259 u128 128)⟩,⟨⟨(R Z694 u16 16),Z5062,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5676,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2575,(R Z7061 u71 71),Z2575,Z2575⟩,Z3579⟩,⟨⟨(R u29 Z1057 29),Z5185,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 Z1905 109),Z5864,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2781,Z7378,Z2781,Z2781⟩,Z3823⟩,⟨⟨Z1330,Z5312,Z1330,Z1330⟩,⟨Z2212,Z6422,Z2212,Z2212⟩,⟨Z3019,Z7715,Z3019,Z3019⟩,Z4247⟩⟩,⟨⟨⟨(R Z506 u76 76),Z4571,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1500,Z5586,Z1500,Z1500⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6832 u68 68),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3321⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5098,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1765,Z5713,Z1765,Z1765⟩,⟨(R u113 Z2614 113),Z7204,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3642⟩,⟨⟨(R u88 Z1122 88),Z5229,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1947,(R Z5996 u68 68),Z1947,Z1947⟩,⟨Z2822,Z7519,Z2822,Z2822⟩,Z3878⟩,⟨⟨Z1358,Z5450,Z1358,Z1358⟩,⟨(R u42 (R u12 Z2246 12) 42),Z6554,(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,⟨Z3037,Z7776,Z3037,Z3037⟩,Z4368⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4399,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1380,Z5459,Z1380,Z1380⟩,⟨(R u42 (R u12 Z2257 12) 42),(R Z6616 u104 104),(R u42 (R u12 Z2257 12) 42),(R u42 (R u12 Z2257 12) 42)⟩,⟨Z3045,(R Z7803 u104 104),Z3045,Z3045⟩⟩,⟨⟨Z512,Z4588,Z512,Z512⟩,⟨(R u29 Z1505 29),Z5594,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u64 Z2443 64),(R (R Z6840 u68 68) u104 104),(R u64 Z2443 64),(R u64 Z2443 64)⟩,Z3339⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5104,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 Z1797 103),Z5721,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2628,Z7211,Z2628,Z2628⟩,Z3653⟩,⟨⟨(R Z1146 u70 70),Z5235,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R Z1971 u104 104),(R Z6010 u68 68),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u103 Z2830 103),(R Z7531 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4452,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1408,Z5499,Z1408,Z1408⟩,⟨(R u109 Z2313 109),(R (R Z6734 u68 68) u71 71),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R u124 Z3103 124) u128 128)⟩,⟨⟨(R Z562 u76 76),Z4687,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1554 29),Z5620,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2513 113),(R Z6871 u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3464⟩,⟨⟨Z934,Z5132,Z934,Z934⟩,⟨Z1828,Z5759,Z1828,Z1828⟩,⟨(R u113 Z2719 113),(R Z7266 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3718⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),Z5258,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z2047,Z6208,Z2047,Z2047⟩,⟨(R u88 Z2879 88),Z7581,(R u88 Z2879 88),(R u88 Z2879 88)⟩,Z4167⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z4506,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨Z1440,Z5528,Z1440,Z1440⟩,⟨(R u45 Z2331 45),(R (R Z6771 u68 68) u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3205 u128 128)⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4716,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1594 93),Z5658,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2549 113),(R Z6987 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3563⟩,⟨⟨(R u20 Z998 20),Z5156,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1858,Z5809,Z1858,Z1858⟩,⟨Z2769,Z7348,Z2769,Z2769⟩,Z3764⟩,⟨⟨Z1304,Z5283,Z1304,Z1304⟩,⟨(R u42 Z2158 42),(R Z6372 u104 104),(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u124 Z2976 124),(R Z7689 u104 104),(R u124 Z2976 124),(R u124 Z2976 124)⟩,Z4210⟩⟩,⟨⟨⟨(R u65 Z446 65),Z4539,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1484 93),Z5557,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2385 45),(R Z6807 u68 68),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u64 Z3267 64)⟩,⟨⟨Z724,Z5069,Z724,Z724⟩,⟨Z1712,Z5696,Z1712,Z1712⟩,⟨(R u49 Z2586 49),(R Z7122 u71 71),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3595⟩,⟨⟨(R u93 Z1083 93),Z5209,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1928,(R (R Z5956 u68 68) u70 70),Z1928,Z1928⟩,⟨Z2786,Z7494,Z2786,Z2786⟩,Z3852⟩,⟨⟨Z1343,Z5429,Z1343,Z1343⟩,⟨Z2230,Z6434,Z2230,Z2230⟩,⟨(R Z3024 u60 60),Z7734,(R Z3024 u60 60),(R Z3024 u60 60)⟩,Z4327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4406,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1384,Z5467,Z1384,Z1384⟩,⟨(R u124 Z2276 124),Z6634,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3082 124),Z7844,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u12 Z519 12),Z4604,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1509 29),Z5599,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z6845 u68 68),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,Z3434⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5114,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 Z1809 103),Z5739,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u124 Z2659 124),(R Z7240 u104 104),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3675⟩,⟨⟨(R Z1169 u24 24),Z5242,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1975 u70 70),(R Z6018 u68 68),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2835,(R Z7541 u104 104),Z2835,Z2835⟩,Z4122⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4467,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1412,Z5505,Z1412,Z1412⟩,⟨(R u109 Z2317 109),(R Z6751 u68 68),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u12 Z568 12),Z4693,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1564 29),Z5639,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2517 113),(R Z6901 u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3510⟩,⟨⟨Z979,Z5137,Z979,Z979⟩,⟨Z1832,Z5777,Z1832,Z1832⟩,⟨Z2743,Z7309,Z2743,Z2743⟩,Z3733⟩,⟨⟨(R u88 (R u72 Z1247 72) 88),Z5264,(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R (R Z2055 u8 8) u39 39),Z6241,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u113 Z2927 113),Z7586,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4174⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z4515,(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5533,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 (R u42 Z2335 42) 45),(R Z6777 u68 68),(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,Z3209⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4730,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5666,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2553 113),(R (R Z7010 u70 70) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3569⟩,⟨⟨(R u20 Z1005 20),Z5163,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1868 u68 68),Z5816,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2773,Z7363,Z2773,Z2773⟩,Z3773⟩,⟨⟨Z1311,Z5301,Z1311,Z1311⟩,⟨(R u42 Z2162 42),Z6386,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u124 Z2987 124),Z7694,(R u124 Z2987 124),(R u124 Z2987 124)⟩,Z4219⟩⟩,⟨⟨⟨(R u42 (R u12 Z463 12) 42),Z4548,(R u42 (R u12 Z463 12) 42),(R u42 (R u12 Z463 12) 42)⟩,⟨(R u93 Z1489 93),Z5575,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2398 45),(R Z6812 u68 68),(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R u64 Z3274 64)⟩,⟨⟨(R Z776 u71 71),Z5089,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1751,Z5701,Z1751,Z1751⟩,⟨(R u49 Z2591 49),Z7177,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3616⟩,⟨⟨Z1114,Z5217,Z1114,Z1114⟩,⟨Z1937,(R Z5974 u68 68),Z1937,Z1937⟩,⟨(R Z2810 u39 39),Z7498,(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3866⟩,⟨⟨Z1348,Z5434,Z1348,Z1348⟩,⟨Z2238,Z6506,Z2238,Z2238⟩,⟨(R u124 Z3029 124),(R Z7743 u104 104),(R u124 Z3029 124),(R u124 Z3029 124)⟩,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4426,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1391,Z5472,Z1391,Z1391⟩,⟨(R u45 Z2299 45),Z6676,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u124 Z3092 124)⟩,⟨⟨Z550,Z4618,Z550,Z550⟩,⟨(R u93 Z1531 93),Z5606,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2505 49),(R Z6853 u68 68),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3452⟩,⟨⟨(R u20 Z896 20),Z5118,(R u20 Z896 20),(R u20 Z896 20)⟩,⟨Z1820,Z5745,Z1820,Z1820⟩,⟨(R u124 Z2668 124),Z7246,(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3694⟩,⟨⟨(R u88 Z1178 88),Z5247,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R (R u103 (R Z2025 u71 71) 103) u104 104),Z6170,(R (R u103 (R Z2025 u71 71) 103) u104 104),(R (R u103 (R Z2025 u71 71) 103) u104 104)⟩,⟨(R u64 Z2848 64),Z7546,(R u64 Z2848 64),(R u64 Z2848 64)⟩,Z4139⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4479,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u12 Z1416 12),Z5516,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2321 109),(R Z6757 u68 68),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u12 Z575 12),Z4702,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1568 29),Z5645,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2522,(R Z6946 u70 70),Z2522,Z2522⟩,Z3530⟩,⟨⟨(R Z984 u84 84),Z5143,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1836,Z5782,Z1836,Z1836⟩,⟨Z2752,Z7322,Z2752,Z2752⟩,Z3741⟩,⟨⟨(R u29 Z1260 29),Z5271,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2122 109),Z6267,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2939 113),(R Z7607 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4186⟩⟩,⟨⟨⟨(R Z268 u8 8),Z4530,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u29 Z1472 29),Z5540,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2339 45),(R Z6797 u68 68),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3229⟩,⟨⟨Z671,Z5059,Z671,Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5671,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2557 113),(R Z7017 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3575⟩,⟨⟨Z1042,Z5181,Z1042,Z1042⟩,⟨(R u45 Z1879 45),Z5858,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2778,(R Z7372 u104 104),Z2778,Z2778⟩,Z3799⟩,⟨⟨Z1322,Z5306,Z1322,Z1322⟩,⟨Z2209,Z6412,Z2209,Z2209⟩,⟨Z3011,(R Z7707 u104 104),Z3011,Z3011⟩,Z4238⟩⟩,⟨⟨⟨(R u42 Z478 42),Z4555,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u93 Z1494 93),Z5580,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6829 u68 68),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,(R u64 Z3284 64)⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5093,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1761,Z5708,Z1761,Z1761⟩,⟨(R u113 Z2605 113),Z7182,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3620⟩,⟨⟨(R Z1119 u24 24),Z5223,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1943,(R Z5990 u68 68),Z1943,Z1943⟩,⟨Z2818,Z7515,Z2818,Z2818⟩,Z3875⟩,⟨⟨Z1355,Z5442,Z1355,Z1355⟩,⟨Z2242,Z6536,Z2242,Z2242⟩,⟨(R u124 Z3033 124),Z7761,(R u124 Z3033 124),(R u124 Z3033 124)⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨Z35,Z4435,Z35,Z35⟩,⟨Z1402,Z5494,Z1402,Z1402⟩,⟨(R u45 Z2304 45),(R (R Z6717 u68 68) u70 70),(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨Z557,Z4676,Z557,Z557⟩,⟨(R u93 Z1535 93),Z5612,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2509 113),(R Z6863 u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3458⟩,⟨⟨(R Z930 u84 84),Z5125,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1824,Z5752,Z1824,Z1824⟩,⟨(R u49 Z2682 49),Z7251,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3712⟩,⟨⟨(R Z1200 u71 71),Z5253,(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨(R u103 (R Z2029 u71 71) 103),(R Z6201 u104 104),(R u103 (R Z2029 u71 71) 103),(R u103 (R Z2029 u71 71) 103)⟩,⟨(R u64 Z2857 64),Z7554,(R u64 Z2857 64),(R u64 Z2857 64)⟩,Z4148⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4495,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z1424 20),Z5521,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2326 109),(R Z6765 u68 68),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3176⟩,⟨⟨(R u12 Z585 12),Z4707,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1590 93),Z5652,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2527 49),(R Z6954 u70 70),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3538⟩,⟨⟨(R u20 Z991 20),Z5151,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1842,Z5803,Z1842,Z1842⟩,⟨Z2762,Z7330,Z2762,Z2762⟩,Z3760⟩,⟨⟨(R u93 Z1286 93),Z5276,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u42 Z2151 42),Z6357,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u42 Z2965 42),Z7619,(R u42 Z2965 42),(R u42 Z2965 42)⟩,Z4202⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4535,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1477 29),Z5549,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2363 109),(R Z6801 u68 68),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z695 u16 16),Z5063,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5678,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2576 49),(R Z7084 u71 71),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3589⟩,⟨⟨(R u93 Z1070 93),Z5186,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5865,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2782,Z7379,Z2782,Z2782⟩,Z3824⟩,⟨⟨Z1333,Z5419,Z1333,Z1333⟩,⟨Z2214,Z6424,Z2214,Z2214⟩,⟨(R Z3020 u60 60),Z7716,(R Z3020 u60 60),(R Z3020 u60 60)⟩,Z4250⟩⟩,⟨⟨⟨(R (R Z507 u76 76) u106 106),Z4572,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u29 Z1501 29),Z5587,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6833 u68 68),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3325⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5100,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1773,Z5715,Z1773,Z1773⟩,⟨(R u113 Z2615 113),(R Z7207 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3644⟩,⟨⟨(R u88 Z1125 88),Z5230,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1948,(R (R Z6000 u68 68) u104 104),Z1948,Z1948⟩,⟨(R u103 Z2823 103),(R Z7523 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3879⟩,⟨⟨Z1359,Z5453,Z1359,Z1359⟩,⟨(R u12 Z2249 12),(R Z6572 u104 104),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3038,Z7789,Z3038,Z3038⟩,Z4374⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29116 ok29116)
