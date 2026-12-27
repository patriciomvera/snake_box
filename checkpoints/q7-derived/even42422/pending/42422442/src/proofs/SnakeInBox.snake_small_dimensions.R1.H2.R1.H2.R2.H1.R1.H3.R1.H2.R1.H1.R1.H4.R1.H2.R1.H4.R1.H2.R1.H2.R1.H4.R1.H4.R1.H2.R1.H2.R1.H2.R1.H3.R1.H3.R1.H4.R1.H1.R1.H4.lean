import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s11819 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008923978503880856) (lf 954875276826345539) (lf 882780298318929928)) (node (lf 117108525703317) (lf 1080994218402152652) (lf 8855247886883911794712) (lf 117108525703317)) (node (lf 62125695688749) (lf 3227943) (lf 1080949679992602652) (lf 62125695688749)) (node (lf 57729259987013) (lf 83567380529176) (lf 123151745286190) (lf 57729259987013))) (node (node (lf 11074117765) (lf 6241820701) (lf 131952335110256) (lf 9445795890026731372552)) (node (lf 3825410069) (lf 16443662517) (lf 7896107267041817853976) (lf 3825410069)) (node (lf 65424633258023) (lf 3506497) (lf 123157382692916) (lf 65424633258023)) (node (lf 1679437) (lf 954848888547205148) (lf 1008905279020466228) (lf 1679437))) (node (node (lf 42334217805837) (lf 12987084341976450695248) (lf 10201071640) (lf 9445795923012080205892)) (node (lf 4362313753) (lf 1711438234393477180) (lf 10469425180) (lf 4362313753)) (node (lf 4362575917) (lf 3440987) (lf 963864884029014060) (lf 4362575917)) (node (lf 62128917192781) (lf 1335422) (lf 109959619084342) (lf 62128917192781))) (node (node (lf 11812307080) (lf 15369543845) (lf 810731499300438040) (lf 11812307080)) (node (lf 3154485291) (lf 8657838145) (lf 1008892084880785436) (lf 3154485291)) (node (lf 1663171) (lf 3416479) (lf 8855446056262632734764) (lf 1663171)) (node (lf 12618104422856248672326) (lf 116553870237750) (lf 1008923970718318656) (lf 12618104422856248672326)))) (node (node (node (lf 1138823) (lf 778267) (lf 1080976071694614604) (lf 6051198663690790535176)) (node (lf 117108525670533) (lf 1957999) (lf 918817891968008216) (lf 117108525670533)) (node (lf 16107577516) (lf 3359023) (lf 900805695837372444) (lf 16107577516)) (node (lf 57729259970569) (lf 963853888912908312) (lf 109959619084334) (lf 57729259970569))) (node (node (lf 7231862348606289805445) (lf 15101305045) (lf 702645107840745496) (lf 8707691946493453205524)) (node (lf 12416393353) (lf 69826975031351) (lf 7822338305145354944536) (lf 12416393353)) (node (lf 31339772813337) (lf 3490125) (lf 13690830912) (lf 31339772813337)) (node (lf 100344827939109294114947084) (lf 85770363232284) (lf 8265060178308352278580) (lf 100344827939109294114947084))) (node (node (lf 95118293049483) (lf 1925349) (lf 10201579544) (lf 95118293049483)) (node (lf 158336117080088) (lf 1720445434923499614) (lf 123155772080156) (lf 158336117080088)) (node (lf 499765) (lf 3408225) (lf 94562295398444) (lf 499765)) (node (lf 16309199059) (lf 918828887084392492) (lf 954873077803057216) (lf 16309199059))) (node (node (lf 10109185075051814354963) (lf 16040911047) (lf 918817891967942680) (lf 10109185075051814354963)) (node (lf 90673421238059478307602444) (lf 3449251) (lf 8264952078723155656732) (lf 90673421238059478307602444)) (node (lf 46734412128261) (lf 3539325) (lf 98964502642734) (lf 46734412128261)) (node (lf 15101255881) (lf 112155286855744) (lf 123153758814272) (lf 15101255881)))) (node (node (node (lf 1335435) (lf 14765670602) (lf 1008922871206674499) (lf 8559955857719852957704)) (node (lf 1253523) (lf 131957436268774) (lf 83571339870232) (lf 1253523)) (node (lf 64325255864357) (lf 3424567) (lf 7896161312436369653788) (lf 64325255864357)) (node (lf 13490512009) (lf 10940022812) (lf 116556688949294) (lf 13490512009))) (node (node (lf 13355786375) (lf 14832803997) (lf 7379400274593406222360) (lf 9445795906519405789222)) (node (lf 237595) (lf 2007273) (lf 8855392002071987912728) (lf 237595)) (node (lf 12416614552) (lf 3539285) (lf 1032256) (lf 12416614552)) (node (lf 1062962225558880396) (lf 1335350) (lf 112155286831158) (lf 1062962225558880396))) (node (node (lf 11611119757) (lf 1990891) (lf 774702703086764056) (lf 11611119757)) (node (lf 1368227) (lf 8658083953) (lf 7822194192156302082076) (lf 1368227)) (node (lf 4362575929) (lf 3375473) (lf 963864884029161516) (lf 4362575929)) (node (lf 12544200348022960848916) (lf 1080958476085649452) (lf 954875276826345536) (lf 12544200348022960848916))) (node (node (lf 29139004497941) (lf 7584194637) (lf 1080947480969199640) (lf 29139004497941)) (node (lf 1062946280693858444) (lf 3391763) (lf 954848888547098652) (lf 1062946280693858444)) (node (lf 8412670172896167502018) (lf 3441023) (lf 116553870131246) (lf 8412670172896167502018)) (node (lf 1761433) (lf 123156241842240) (lf 1008916276150272072) (lf 1761433)))) (node (node (node (lf 9463472261) (lf 794717) (lf 1080981565829988419) (lf 7305739390291907379208)) (node (lf 1761415) (lf 141303419363505) (lf 963853888912883736) (lf 1761415)) (node (lf 134152768102548) (lf 3506491) (lf 963856090620674076) (lf 134152768102548)) (node (lf 5167996939) (lf 89620667170844) (lf 900818886352961588) (lf 5167996939))) (node (node (lf 900803497552822404) (lf 8523620447) (lf 8855139800492854706200) (lf 9445615772429915291704)) (node (lf 10537304204) (lf 1908921) (lf 1008889887871205400) (lf 10537304204)) (node (lf 417835) (lf 3490135) (lf 131956428636256) (lf 417835)) (node (lf 1949898) (lf 14228414548) (lf 8456241206) (lf 1949898))) (node (node (lf 112711552966797) (lf 7852564517) (lf 7895981166252251250712) (lf 112711552966797)) (node (lf 125906229502117) (lf 70927023743041) (lf 85765531222044) (lf 125906229502117)) (node (lf 614467) (lf 3449251) (lf 8265042159511796252716) (lf 614467)) (node (lf 12618104422856248672326) (lf 963869282075697204) (lf 963886874261880896) (lf 12618104422856248672326))) (node (node (lf 86321931657363) (lf 132507057873101) (lf 7379508360984463310872) (lf 86321931657363)) (node (lf 61026049777679) (lf 3490077) (lf 918820090991345692) (lf 61026049777679)) (node (lf 8412670172895966150788) (lf 702645109250031640) (lf 109955995140142) (lf 8412670172895966150788)) (node (lf 1843401) (lf 10939777088) (lf 8855446073854818779212) (lf 1843401))))) (node (node (node (node (lf 1106053) (lf 778333) (lf 963882476215304259) (lf 891787497707888648)) (node (lf 99516071190661) (lf 1080994218401956012) (lf 810731504266543128) (lf 99516071190661)) (node (lf 62126769446959) (lf 3375405) (lf 85770363207708) (lf 62126769446959)) (node (lf 40136939708425) (lf 900803493190197272) (lf 8456241198) (lf 40136939708425))) (node (node (lf 13221601413) (lf 761933) (lf 131949851967555) (lf 8707745985290935238668)) (node (lf 3825410057) (lf 16443547829) (lf 8265042148516679974936) (lf 3825410057)) (node (lf 1396180759429439538) (lf 3522881) (lf 13422362678) (lf 1396180759429439538)) (node (lf 44535388921925) (lf 963856087936163868) (lf 1080962874132135988) (lf 44535388921925))) (node (node (lf 10537246859) (lf 17181712604) (lf 112160387203096) (lf 9445795924111591833670)) (node (lf 6509797401) (lf 1711431637323710524) (lf 10469507100) (lf 6509797401)) (node (lf 4362575901) (lf 3490139) (lf 1008900880973807660) (lf 4362575901)) (node (lf 62128917192777) (lf 94568939257900) (lf 1008918473160097846) (lf 62128917192777))) (node (node (lf 1147016) (lf 9003074085041038983332) (lf 83566507966488) (lf 1147016)) (node (lf 90673421238059478307651620) (lf 17248952545) (lf 85770363060252) (lf 90673421238059478307651620)) (node (lf 1728707) (lf 3441021) (lf 1008900882987483180) (lf 1728707)) (node (lf 1761479) (lf 123151745310774) (lf 1080981565829988416) (lf 1761479)))) (node (node (node (lf 1204359) (lf 680011) (lf 1080976068271767619) (lf 6789068426640514777096)) (node (lf 117110136348821) (lf 69826572574767) (lf 963853888912801816) (lf 117110136348821)) (node (lf 3691421747) (lf 3457327) (lf 7822338307344378200092) (lf 3691421747)) (node (lf 13490512069) (lf 1008889885857701912) (lf 963882476215304238) (lf 13490512069))) (node (node (lf 1105927) (lf 15101305037) (lf 6641530511643681980440) (lf 9002893894868871446548)) (node (lf 1253513) (lf 65427854778423) (lf 7896125281440327368728) (lf 1253513)) (node (lf 35737953558553) (lf 3375445) (lf 14362001472) (lf 35737953558553)) (node (lf 100344827939107644646129676) (lf 11544059948) (lf 8855446060660679245876) (lf 100344827939107644646129676))) (node (node (lf 10537246853) (lf 1876131) (lf 774702701878804504) (lf 10537246853)) (node (lf 303139) (lf 1720445434923434078) (lf 131951865233436) (lf 303139)) (node (lf 4094009373) (lf 3490145) (lf 900814488306368556) (lf 4094009373)) (node (lf 8929188018558074372242) (lf 963864884029186092) (lf 963880277192015936) (lf 8929188018558074372242))) (node (node (lf 1220755) (lf 15638241481) (lf 954846689523777560) (lf 1220755)) (node (lf 97318390243469) (lf 3514795) (lf 85766202376220) (lf 97318390243469)) (node (lf 117111747322053) (lf 3359103) (lf 4295409710) (lf 117111747322053)) (node (lf 1843415) (lf 116559171977280) (lf 131949851967552) (lf 1843415)))) (node (node (node (lf 1335443) (lf 1810525) (lf 1080980466318344259) (lf 8707529810309797806088)) (node (lf 1253511) (lf 1974385) (lf 900803493190172696) (lf 1253511)) (node (lf 93091568025198314593337364) (lf 3522871) (lf 8265096193911231774748) (lf 93091568025198314593337364)) (node (lf 13490495625) (lf 85766403637276) (lf 117656200593454) (lf 13490495625))) (node (node (lf 1630343) (lf 14832738461) (lf 7526974227183351070744) (lf 9445795912016963928112)) (node (lf 221203) (lf 2007225) (lf 8265105198911463276568) (lf 221203)) (node (lf 499763) (lf 3359063) (lf 123158993305676) (lf 499763)) (node (lf 1062970472097464460) (lf 1335360) (lf 116553870213174) (lf 1062970472097464460))) (node (node (lf 13758603405) (lf 1925283) (lf 7379472332187444281368) (lf 13758603405)) (node (lf 1351717) (lf 8658083937) (lf 7895981168451274506268) (lf 1351717)) (node (lf 11806492703664571351088) (lf 3408241) (lf 1008900880973955116) (lf 11806492703664571351088)) (node (lf 12544308438262509879316) (lf 112155286855726) (lf 963882476215304256) (lf 12544308438262509879316))) (node (node (lf 46731190542357) (lf 7584194605) (lf 83571339804696) (lf 46731190542357)) (node (lf 129754184654988) (lf 3375389) (lf 1008892084880850972) (lf 129754184654988)) (node (lf 7822338331541218279556) (lf 3473791) (lf 117653515976750) (lf 7822338331541218279556)) (node (lf 1843413) (lf 123151745310784) (lf 7896161338824648720460) (lf 1843413)))) (node (node (node (lf 10000343173) (lf 6510321693) (lf 117656200593475) (lf 8560117987306438590472)) (node (lf 117657945915526) (lf 2007157) (lf 1080947480969347096) (lf 117657945915526)) (node (lf 134152566636692) (lf 3522875) (lf 1008892086894460956) (lf 134152566636692)) (node (lf 1679563) (lf 85766403784732) (lf 918833285130879028) (lf 1679563))) (node (node (lf 13624254603) (lf 8523604055) (lf 702645113209454616) (lf 8560181064089500958776)) (node (lf 120956816359564) (lf 1711438234930479196) (lf 1080947481909264408) (lf 120956816359564)) (node (lf 417819) (lf 3539287) (lf 15033417824) (lf 417819)) (node (lf 1949894) (lf 14362632278) (lf 954873077803057206) (lf 1949894))) (node (node (lf 7527046286980775231620) (lf 15906676901) (lf 8264916047727113371672) (lf 7527046286980775231620)) (node (lf 1026915284114751620) (lf 70927023611969) (lf 85766202310684) (lf 1026915284114751620)) (node (lf 680003) (lf 3219847) (lf 900814491930394668) (lf 680003)) (node (lf 1540282755446358086) (lf 1008905279020490804) (lf 1008922871206674496) (lf 1540282755446358086))) (node (node (lf 99516339626131) (lf 132507057823949) (lf 7527082313574408159256) (lf 99516339626131)) (node (lf 11142328842871013457958) (lf 3522845) (lf 954848888547180572) (lf 11142328842871013457958)) (node (lf 1630279) (lf 10939990040) (lf 112155286831150) (lf 1630279)) (node (lf 15101141145) (lf 8456265792) (lf 1008918475173527628) (lf 15101141145))))) (node (node (node (node (lf 1204357) (lf 761931) (lf 1008918477656555596) (lf 1107982273275625499)) (node (lf 117110136316053) (lf 1067481769849749676) (lf 83567179120664) (lf 117110136316053)) (node (lf 62126769446957) (lf 3391789) (lf 7896107269240841109532) (lf 62126769446957)) (node (lf 57729259986953) (lf 918817891968114712) (lf 963880277192015918) (lf 57729259986953))) (node (node (lf 13221666949) (lf 6241755165) (lf 85772107743256) (lf 1107982273275625486)) (node (lf 10268876937) (lf 16443416757) (lf 8855337958876459368472) (lf 10268876937)) (node (lf 1515577) (lf 3547567) (lf 15033172022) (lf 1515577)) (node (lf 42336231399437) (lf 1008892084880957468) (lf 98964502741044) (lf 42336231399437))) (node (node (lf 11610988683) (lf 106994141370981130044981282) (lf 117657945423896) (lf 9445795942803289505896)) (node (lf 6510092317) (lf 14093889002893308969054) (lf 112160655638556) (lf 6510092317)) (node (lf 532541) (lf 3318163) (lf 810742495222071340) (lf 532541)) (node (lf 5839167571) (lf 94562496806956) (lf 1008923970718318646) (lf 5839167571))) (node (node (lf 1441932) (lf 7449927719) (lf 83567179055128) (lf 1441932)) (node (lf 90673421184014633310388236) (lf 17248944352) (lf 810733699129049116) (lf 90673421184014633310388236)) (node (lf 46734412161093) (lf 3473789) (lf 98960341893166) (lf 46734412161093)) (node (lf 15101255893) (lf 109962102112320) (lf 117656200593472) (lf 15101255893)))) (node (node (node (lf 1335431) (lf 12765570287955020955674) (lf 112158642372675) (lf 7231790284410349322248)) (node (lf 7822122132367603810436) (lf 16175194347) (lf 1008889885857595416) (lf 7822122132367603810436)) (node (lf 1482805) (lf 3424565) (lf 8265060165114212745244) (lf 1482805)) (node (lf 110514274869385) (lf 1080947480969371672) (lf 1008918473160097838) (lf 110514274869385))) (node (node (lf 2617368583) (lf 15101304989) (lf 702645108377616408) (lf 1098959680724140052)) (node (lf 1515673) (lf 135805928259798) (lf 8855355973274968883224) (lf 1515673)) (node (lf 35737953542169) (lf 3391829) (lf 15033172032) (lf 35737953542169)) (node (lf 1062970472097464516) (lf 1335342) (lf 1008905281033994292) (lf 1062970472097464516))) (node (node (lf 11610988677) (lf 1990887) (lf 6641602569237720039448) (lf 11610988677)) (node (lf 319523) (lf 1720444884563640414) (lf 774704901438930972) (lf 319523)) (node (lf 499757) (lf 3514795) (lf 1008900880973873196) (lf 499757)) (node (lf 1744981) (lf 1008900880973979692) (lf 1008916274136809536) (lf 1744981))) (node (node (lf 1728659) (lf 16040960235) (lf 963853888912736280) (lf 1728659)) (node (lf 130304007577741) (lf 3547567) (lf 900805692213346332) (lf 130304007577741)) (node (lf 125907840344261) (lf 3383707) (lf 109955995058222) (lf 125907840344261)) (node (lf 1761481) (lf 116553870237760) (lf 8265060189303468556360) (lf 1761481)))) (node (node (node (lf 7158066364012550996100) (lf 6510321749) (lf 116556688949315) (lf 9002677715489687502856)) (node (lf 1761433) (lf 111225898279995991998988336) (lf 918817891968090136) (lf 1761433)) (node (lf 101167217803412) (lf 3359035) (lf 954848891365916700) (lf 101167217803412)) (node (lf 1663051) (lf 810733699330375708) (lf 98960341909556) (lf 1663051))) (node (node (lf 10268778629) (lf 1008927826794610844) (lf 7895909108658213191704) (lf 7305793459875714990136)) (node (lf 1286173) (lf 2105577) (lf 8855401009271242670104) (lf 1286173)) (node (lf 499755) (lf 3408215) (lf 123159530176596) (lf 499755)) (node (lf 1062970472097415308) (lf 13423108168) (lf 117653516058678) (lf 1062970472097415308))) (node (node (lf 13758734477) (lf 1990819) (lf 7527046284777389129752) (lf 13758734477)) (node (lf 10773348927598900822020) (lf 8658083905) (lf 774704906270769180) (lf 10773348927598900822020)) (node (lf 565315) (lf 3482023) (lf 94566456229932) (lf 565315)) (node (lf 134704470204565) (lf 123151745310766) (lf 1008918473160097856) (lf 134704470204565))) (node (node (lf 46732801155093) (lf 62129722466349) (lf 810731499434704920) (lf 46732801155093)) (node (lf 129753983254668) (lf 3391773) (lf 85770363125788) (lf 129753983254668)) (node (lf 8412634141899923931268) (lf 3506559) (lf 123151745204270) (lf 8412634141899923931268)) (node (lf 1745097) (lf 131952334995520) (lf 8265096220299510841420) (lf 1745097)))) (node (node (node (lf 11074084997) (lf 6241820749) (lf 123156242088032) (lf 8707691939896383438856)) (node (lf 1253401) (lf 7852679253) (lf 83571339952152) (lf 1253401)) (node (lf 31339772796967) (lf 3375425) (lf 123156845821996) (lf 31339772796967)) (node (lf 1663115) (lf 900805692213452828) (lf 954862082686713908) (lf 1663115))) (node (node (lf 13557137547) (lf 1843297) (lf 10200924184) (lf 8707755023276515573828)) (node (lf 14765236372) (lf 1711438234930479164) (lf 94568469331996) (lf 14765236372)) (node (lf 1414163271698956314) (lf 3359067) (lf 94561624244268) (lf 1414163271698956314)) (node (lf 53331750395977) (lf 15033720928) (lf 963880277192015926) (lf 53331750395977))) (node (node (lf 148437156880390) (lf 16443547845) (lf 8855211858086892765208) (lf 148437156880390)) (node (lf 1026919682161262724) (lf 8657969249) (lf 954848888547033116) (lf 1026919682161262724)) (node (lf 1614019) (lf 3375485) (lf 8265060173910305767468) (lf 1614019)) (node (lf 1540295950055694418) (lf 1080962874132160564) (lf 1080980466318344256) (lf 1540295950055694418))) (node (node (lf 86321931657349) (lf 132507057627309) (lf 7896017195049270280216) (lf 86321931657349)) (node (lf 1450033) (lf 3211553) (lf 963856087936139292) (lf 1450033)) (node (lf 14430052551) (lf 774702703288090648) (lf 116553870213166) (lf 14430052551)) (node (lf 1843353) (lf 963880277192015939) (lf 1008923972731666518) (lf 1843353))))) (node (node (node (node (lf 1335429) (lf 761883) (lf 1008918473160097859) (lf 891820483057057819)) (node (lf 99516339626117) (lf 1080994217999302828) (lf 900803493190090776) (lf 99516339626117)) (node (lf 16174686381) (lf 3457325) (lf 8265042150715703230492) (lf 16174686381)) (node (lf 44535120437257) (lf 954846689523949592) (lf 1008916274136809518) (lf 44535120437257))) (node (node (lf 13221798021) (lf 761885) (lf 6346382606463792283672) (lf 1153051255569743886)) (node (lf 1253525) (lf 1103514964915290292) (lf 900803496814116888) (lf 1253525)) (node (lf 35737953558581) (lf 3457357) (lf 16107044918) (lf 35737953558581)) (node (lf 100344827939109294114947140) (lf 1080949679992627228) (lf 8265042163909842763828) (lf 100344827939109294114947140))) (node (node (lf 13758472331) (lf 1892581) (lf 123155503644696) (lf 9445804952201567518828)) (node (lf 6510092313) (lf 1720445434923499630) (lf 117658213859356) (lf 6510092313)) (node (lf 4094074925) (lf 3375457) (lf 8264952087519248678956) (lf 4094074925)) (node (lf 14430150867) (lf 918828892922937388) (lf 123153758814262) (lf 14430150867))) (node (node (lf 1441928) (lf 15638257863) (lf 900803493190025240) (lf 1441928)) (node (lf 90673421238059478307651596) (lf 3293443) (lf 7822230220953321111580) (lf 90673421238059478307651596)) (node (lf 55531042086981) (lf 3506557) (lf 1008905279020367918) (lf 55531042086981)) (node (lf 1761493) (lf 112161125400640) (lf 1080987063388209216) (lf 1761493)))) (node (node (node (lf 1204363) (lf 1810635) (lf 963886874261880899) (lf 7305577260705321746440)) (node (lf 7822230218758660702340) (lf 16175194343) (lf 1080947480969265176) (lf 7822230218758660702340)) (node (lf 64324987412517) (lf 3522869) (lf 918820094346887196) (lf 64324987412517)) (node (lf 15638012103) (lf 83571339976728) (lf 963886874261880878) (lf 15638012103))) (node (node (lf 1122439) (lf 14832804045) (lf 702645109048705048) (lf 9076590809066900946982)) (node (lf 10268876937) (lf 2105589) (lf 918817895323631640) (lf 10268876937)) (node (lf 12416622745) (lf 3424597) (lf 16107044928) (lf 12416622745)) (node (lf 990904631520952460) (lf 12080930868) (lf 109955995140150) (lf 990904631520952460))) (node (node (lf 13758472325) (lf 1892515) (lf 774702702415675416) (lf 13758472325)) (node (lf 1351843) (lf 2105473) (lf 774704902110019612) (lf 1351843)) (node (lf 499741) (lf 3309923) (lf 954857684640202796) (lf 499741)) (node (lf 12544308438262509879364) (lf 1080958479508570156) (lf 109959619084352) (lf 12544308438262509879364))) (node (node (lf 1220629) (lf 1941613) (lf 1008889885857529880) (lf 1220629)) (node (lf 96768634421388) (lf 3244303) (lf 918820090991263772) (lf 96768634421388)) (node (lf 125908377247941) (lf 3408255) (lf 112155286749230) (lf 125908377247941)) (node (lf 14430052505) (lf 117653516083264) (lf 918844283602698312) (lf 14430052505)))) (node (node (node (lf 2483134469) (lf 6510321741) (lf 1008923970718318659) (lf 7231952413996934955016)) (node (lf 1761427) (lf 132507192107185) (lf 954846689523925016) (lf 1761427)) (node (lf 134152768102564) (lf 3391803) (lf 8265105201110486532124) (lf 134152768102564)) (node (lf 7181279307) (lf 85766403702812) (lf 900818886352879668) (lf 7181279307))) (node (node (lf 13490135177) (lf 6510338135) (lf 8264843990133075312664) (lf 8560172056890246201400)) (node (lf 85837127663780156267462668) (lf 2105529) (lf 963853891597418520) (lf 85837127663780156267462668)) (node (lf 499739) (lf 3424599) (lf 123159664394326) (lf 499739)) (node (lf 1654982) (lf 13691543628) (lf 123151745286198) (lf 1654982))) (node (node (lf 95118293049477) (lf 8929278100447367282850) (lf 7822194189957278826520) (lf 95118293049477)) (node (lf 99517413499013) (lf 70927023743073) (lf 810733698323693596) (lf 99517413499013)) (node (lf 581699) (lf 3252619) (lf 7896107278036934131756) (lf 581699)) (node (lf 1761367) (lf 98960543318068) (lf 112158642372672) (lf 1761367))) (node (node (lf 46732801187861) (lf 7315497005) (lf 810731500105793560) (lf 46732801187861)) (node (lf 25841409253391) (lf 3440925) (lf 900805692213428252) (lf 25841409253391)) (node (lf 8412670170696942895236) (lf 3539327) (lf 8456159278) (lf 8412670170696942895236)) (node (lf 1745049) (lf 8456241187) (lf 8265105227498765598796) (lf 1745049)))) (node (node (node (lf 13221568645) (lf 761941) (lf 123153758814275) (lf 9445615746041636225032)) (node (lf 1677893641) (lf 7852433461) (lf 7822320290746845429784) (lf 1677893641)) (node (lf 65424767508519) (lf 3408193) (lf 15033172014) (lf 65424767508519)) (node (lf 15772246155) (lf 918820090991370268) (lf 963869282075672628) (lf 15772246155))) (node (node (lf 1155085) (lf 8657838161) (lf 10200989720) (lf 1062957271447371844)) (node (lf 14765236364) (lf 1711438234930348092) (lf 98966515908636) (lf 14765236364)) (node (lf 4362575925) (lf 3391835) (lf 954857684640055340) (lf 4362575925)) (node (lf 62127843418185) (lf 15033172035) (lf 1008916274136809526) (lf 62127843418185))) (node (node (lf 11879424137) (lf 16443547813) (lf 774702707247513624) (lf 11879424137)) (node (lf 10847144907794593103878) (lf 8657969217) (lf 963856087935991836) (lf 10847144907794593103878)) (node (lf 1630403) (lf 3391869) (lf 8265105209906579554348) (lf 1630403)) (node (lf 1540295950055694406) (lf 4496818230) (lf 116556688949312) (lf 1540295950055694406))) (node (node (lf 99516339658901) (lf 130307497500845) (lf 8264952076524132401176) (lf 99516339658901)) (node (lf 35737416622125) (lf 3195173) (lf 1008892084880932892) (lf 35737416622125)) (node (lf 8486466154191170060422) (lf 83567380447256) (lf 117653516058670) (lf 8486466154191170060422)) (node (lf 1646745) (lf 109959619084355) (lf 1080987064327864416) (lf 1646745))))))
set_option maxRecDepth 524288 in
private def p11819 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb4c33746378cb619ba31ac21f038a01d40e9462d806e019a30dc29f0c59185e0288064830b061431b861a830b185c0c281890c690a960a482a486d708e4352426186d609020b0c22704c20a120afc15f02c206da355c14d04e6086416046a9850e14c4169852c8d4f01ac0f180a706111a9616d82c88673066c19c40af805e02ba351c3b10766049c1d746a186de0d7c142469f895a117402084388d3b042c06e469b820a054a341c12702a5074e18a829f03a50cf610c833c839705140e542bf829a0afa31dc08301ae0452014c0d7005118660a286828c2f185c0c086188c6f18dc0c1863a804f009c0ae4699863e054a34bc217042a174213dc02302b908ce10d8217042a142a013c0270465008e04380230171013e0278014849b092c13d4029810600a2119c0250235058e0bf824d02c5014e0298232801f08dc0ec40098012003a34ac23104b10d6e0cd805506b51a4e1b6865b04c51a46085810e8d0f149429081270a59198e02b807d80fa02e2327c64f058d15860a28127054b196418a4085854a0212089c13f022510760a282c0827b024c00a410f81c2051c09e40e3860a04f408780e286230c441388662862310742b0430d853e087c03a830c859b08ec16640dd85520c44163401d81de096c00e80dc8637009c18d45f98d0e14b220ec2770bf10fc61f882d508390b3615482cc84bf0c5c0ec411984760aa416381c503b9008608c80210229046608a825f02310c26019809a82430c2409041ad845e06b2345c0d70d151a3e0438057017104761ae864b058d03de08e80f685df0dbc16340f7823e03dc177468d805e026a345c01901dd1a2611d836c8d0f111c095852481e309f40784121824203ea333c0930ccd1a1613980e101c51a0e1af82c08cef034c08a427f80f6021c00a416d84fe05b2331c2730ab90cf611182270a19003e007809a851b0c1c33d426384e219da0b6c16d04c50816146828f04ad068e10281a2816708dc32b4069816601a218ac21f0cc5022e118808a858f08ec19e420980a20bea05dc0530175048632582cb058e08240908314846708cc05f41c7845e066c0e34681805e01ac052809a850b089c0a782c084f7094c142427984f209ec12b467f812e026400a4135847202c410d817281d308dc11c85e481cb03a409a80e483970b7c0e5467d83e6172233dc14101fe19ea0d1c20b0346074205dc0810175192610b834b0c9119ee07080e68397072c160467986e20b221b1c2d506a9074e0e9836285f701fc05c429583820a52161c14b066e0a7c17d836905850636126818c8cef088c1604675845a090a339c1c1048119c6070810101cd0b0e13b8223058519be11186488cdb08b4334466b80de07420e9c32f03a506760ce803c8cd30b8c121466382920a7c15f41dd862e0772329c28b06a50d86026836086db0a2c1654361808a00520e5c1cb06cd0d560a986530581098613081a6861b052418682be869f08b412c434d80a202e2042c08502310d2e1b3832704810a5614a82ca868b198c071430d861a044a045c08b01790d0e18b82cc8683072c1ba433f865e073a19ec2a905910cde0a3821d008201dc05b4317866e0dd2130c31706cd096602880be81b708b405f40218042036a0bcc261004e05e2065c11104b2032a194c32f04190c9602a80de838f071c108431b84c20372177c31b058d06d603f81b1846602f206fc1b1041e06d2066c26902fd017606682ef00b9035602180148197032c06a40b7816202da066c0cd01bd0c4e192831285f70c9417d41cb869a072a193c34d06950c5e1a6832880030d1400042f186aa0c9a0b9c36102e504f61b0813c80d30d8403442e786da0b9a122c34f048908361a0820c85cf0cf410641cb868608320b9c33f041904f618b813c80d30bc4034400185ce000206ec0cf01b9036e06780da82bb05740b9417982ba05e20bfc15f02fd058e0b181ca82e305740b8417582ba05d2333c091002902a601780a900710cb610781b88633083c0db42f985f204f41a683188367066c0d9426786c20cb20c7c033031d02be0578266862b0db418a813c84cf006c01c417782ba05da05dc231017509460cd81b8831f099c0af818f0ccd06361288290803f057c0c6801e86af02ac180c02f00710bbe180835705dd199e0f1817e850f0b8416a853a8507066c0db4249850e0924141466581ce198e1b2830786aa0c1a123c24704920a42330c06b011d0d660ae8229045605e218dc377027a0c9418d431182460dc41ac831083ab057412e81790462075405e465f82f606da32ec1cf06c60cbe1ac832e803f007c0bb41af828a0af2046c06b011905ae117816b035d19260a68277058117fe10a824086a7088c13883528bcf17fc2f482d10bcd17fe16f82d50bfd0dae325834686b708bc0d9435180d6026a19cc22f042105d6130802702e90bfe1ad82fe861f08c432442ed85da0c3a199c36d06650c161b08304866f0d3419c42e985d20cda02cc23300b10a561a88294861b0c341ac836286a30dac1b683508cab052c32a465b8c960d7217ac36105e9196632981528caf07140ee4655844e09cc160465386be0c7a328c07f0179193e1bb864d82a60c8e176832286170d54185430986da0c221a9c29505820d4c1afc36106bd192e1b6836a80b3016405f42eb85d60be2324c0810179) (ReplayFast.packedGroup 6 0xb541f94023839a05e40aa815b0046075409e832b03a201bc08d413d8476056c0ab833303b50356054813d03ae07340c3823b043e03520c3c07302aa055c30386010322080209ec0a9043e08ec0aa815b02ae027c09e81da830302a40e681d700e605540ab8181030e181c1008191031618020c3c1cd03ae01cc10080a90302055c0c3818b842a05540ad8157013e04f433f41878316064c3014181842a08ec06a417f818e0e6a054c073083e031c1fd4073815201cc0fe838080e702a40f583ef03020e6c058817f044201cc0aa815b03a20cac1fd815b02b208ec173418182fe05540ad8181030e0cd413381a7843e07420c3c1eb01520fbc1fd823b02b6055c0ed4181845a01bc05e417f815207cc1f640d582b6055c06a40a983fa06040bf80a901820ea2054c1810152056c0ab80c1073e08ac334827f03d60e4c0c382cf07461a2411d8371034e0ba40ec41a787460aa41cb417f834e0e341c7818106f207cc1c3822103d60e2405882d902fe0dfa0d3c0a9070a08ac334418183e602a40c08053080106060f580a90cea0b8c0c080530805060633a82cf069e02a4029840b079210341e98689043e09cc30c836e82c305540ad8315053e1972054c0a903020ea411681610cd2108a0c0c181015307ac0544187834e0e9a054c16103e602a4209818705c6030433a83a0815307cc0fe81610152072c33a822d034207e40aa8157059e0b8c20c8635069e0f741e88249017a09ec13b86a70c79072e0b0866d071902a610e815b02ae02a41c48379047602c406a40a982c207e406083a707460b8c16a80a90c960b1c1cb40a981820e8c31a8395043a06840aa815b0656073c0e8829b0142027c01386390152187a0d3c0c10719061e0fe838682c305840fc815502b209c416f8223028a098c1b282f1034e06ac0df803f01b60e720bfc15b02b2061a0b0c2df03f205840bf83fe830f08ec1a082c682c3030411280b103f2056c0ac82710396058411d8383012a0ff20c0c1fd01820e3a0bfc27102c305540ac81bf02c1035606a833503b5057e1b282f1035504f619a826703a104460ad81570552078201bc03700c503e6138828481ef0cfc10640d582b2056c0b940d182821a6a054c31b0151001e0038256819f001c06a4047800e011a04dc00702bd01d6003813c80bb001c333402d800e081200ac00706c1004e00382788023001c157400d802a001e006801307660eac0a08007061a036c1e0803f05aa0042009c3ab076603fc1d6401180a60eb41db80e1002500361d98007069e0c32003c3b3001a0f041de8007049e034412a80c700ea07ec1bd8051028a02541d583ad07620ab41dd80ff05520b1c31286050c5e0ddc07b864c801b001c1d98061077a031c0fd837b014a02e2003c0f900220034167824b000e0d641214011801a0b3c0038011005a017408380cf01f208f412186750452016c186829907d60f0c04d82770c4607e41f240f986720032067c00d059e09fc19c4075877a0b6c1e0402d805a041c02ec181001900b61268251052e094c127817e801b01d4006827f00a607ea006c18700ea0034129824f049603440678291050200b4088805101e900b631886270c8e00b413280f900b900360c38253049e0a4400681fa80eb061c03a41e5807e199203ac0cf00ea0adc0f2429987ce0c34202407580ea0b920bfc29104a1026e1e1839900820f9a009c2770cca19ba006c00d002606ec0bf81e30135061e08380fd019e0eac1d9814105320c741ae8153024a0ec435183c1022e04ac14d837b030e07f41de4299875a041c1d580e10766050407e864b05320f041d88121058e0a241dd81b9012a0fd41bd80c707790a661d983ad020e0eac14c8251076e19bc13b8365060e19ec01f83b8868b0534337827706890ce619c83f087f308641a5831486730b8416983f88393072419c431b800a000c04d40df8636037a1fac20f04850f3e094869c8563040415840f1820e03c21e3c2d70d590e4616e86aa81c7051c07140f781f203da158c14d0d0909ee045827a810b04bc04240f180aa03c20fdc3b3072203141de418183020ac20bfc24f001a02540fd817f0375044e093810b02250ee6127800d0026018c0dd83b9013600dc0bf43b9800e003404a817d00710ed616982c6875f041c03242b382360acc08a430d83fa0e44060837a85f3042c18642bf84720b2a15cc0e1054f0a2c090418784320b4c15f417785f20cda088c111079e09c41e3411184ee09cc20440758496001c009825503fa07cc153808f057207e40bb837b022201d41d7411183e60ee203ac07507ea0ed408881870c350446127800d019e07ac0bf811087eb0a7c31542b9800e00340fc803885630fd416883f883030b5416f84208223183c30686090302184415c82b10c16044430a43e582ca0f92359c0330631179e10f817284db03fc0a942698bce0b8416e852e84af09b41348256868708ec1a181e080db066c11581eb03fa0844141806d061119fe0e2823703b509fe115824282bf057c13f413d82be04f2333c15f0ccd08160af820486c3057c33f427982be09e2157c15f06c1095e0af8256802b057c00a41e5855e045a0e9c1c5043e074a087c01b005e01ac04d81e5011d013e087831e808f057c023804e81ab057c02580d48d63070c357c26106d91ab611c836c8d4b)) (q (ReplayFast.packedGroup 6 0x63623182a908d9062e21682a90869061e0fc8356830302f403d80cf017d01ae021806a82ff049c216417d82fa127416f84ba82fb0b4416a849a82f311b40bbc2c708c505b611180d882d700040b580c70bad05ae11c800100360b4c06380c30ba613e42d882c7079e0aa41b8859b05d2022c32b85d0805700ac1634159865a06ec00480bd0066026a074c2a90cad0006000808f847a1aa2035c051020e05c405c4001818e0002034c63706d500ae15481dc8003006c035816b02b203a42f581c1000219242aa400181d217942dc8217038209041a4835f04ce0d1c19983f700a21a5404780b90bbe082c0cb819904e2098c15d806f06a202cc0e88133053a00ac15580690001023e1af86950bbe098c0e2808e82b305ac0358217003608e40ac81c102da09041a3864b078e0b1c2b5416d8afe070411c82170d5d056629385e3058e0aa41e783710b460ba404586570bb901ae298801b02d605b40748217022605dc05e806b06a20c240dd828905960dbc1b8837506be0ba4193815904820aa41e781bd0cae05e4045866f0a9d05e600181f50b3105de1968319051205ec165836f06e20d7c17481590552077a0b8c68100c105b607485e502261544337835d0c960b2c144832d037602f4035830882d7006c07480c30a06030c27e821709d60b1c154837106ea0ba419380b3048213ec0de81f502bd05a6169850282cf006401c415b86be1a9209bc1c10c9104a603280670032016a08dc23904c20b12043c66f08b9006e00d808705c2031c06284330086122405d847b012e02642548561019e03f4032410f85a21a4a011c0050045006e0d0801a81b30b7c0ad4007831a001a052c0a5021d006e043801b037a070411f80c5018e03640f6843108ce010c2438479012e0264093813701ee114a06cc4a5009610e2043c11b092a16c406c80c309f2010c05d80868237006c0f681bd0926173c16985af02be010c05d859901021722025c129017e012c08d415f8926030c27b415b84e21072000c16902ce00020acc66f0a91055e09580f682ab03fc22e413581c204d209ec42901f211c200dc13d012e026400d413d827a031c06284248297050413640f7828a03da09ec0970132006c09e80c30985006e067819d0172005400d8062827b127411c82d3027a010c05d847707f2125a09ec49508ca12741698099012e08e410b842f029e1a4c24d813708a219bc020827706ba0d9432582f1059606a41448195037104de00883ae817708c405d804b017d021e2cd80810ba1010e043804b008504d60a580b1021605da02bc057017d001e123800681c703cc0718280825305f418c411183c60c62071c0f304b603ba024c00d009200f206cc2d30bad035616985a4804f05c412e802681530364151826b02d9023e09b85e680af083c01e40498092015a044c1bd0bfd020609482f88007002c001808e80af015c006400f843e088c2f940018002003c1224001801e000203fc2a1054600b203ec35f083a06bc10380e280e7051416f810306a5008e067807c801f003c01180c3018a056c0ac838107f608e409a8335012a0fbc08883de804b066c0b5402380e60efa007c00f0046057c03f80810152009404a8089069a0df2044c025036202541c2821905a608e40aa815b02ae056435282770c920d741b281bd05ce0bc41c181ab02fa00fc303819300c5009611c8089004a025c04c8015019e067205dc2310235022603780d5017608c4044811b808602fa06ac15502ae06040f18606817702541c340a985a60204054811b018e0f5c02983e90176021e05f80b9041e021c0d340bb843200fc028813d078902a605480c707d902a60f3808185a602041ec811b081e0c3c054408185a60204201821907de031c1c482fb041200fc09e83ca81030204054c389018e0fba040c1b507b2046c0fb840e80ff057c011800f00e6105c0c3838b07e601cc16a80bb080e02a403f80b900e600fc028817f01a901fe039807f010205e20c3c07307e601cc16a818707aa062c1e6869500a20964208820f02360f6c34781a7807a00520c5c14505aa01cc07f8153063e0d7c3378053080d061e039812b07c506060ad8159043e0ca40aa815b034d05fe13b83cc8087010c00a40bb80e602ec0da81798822046c1ed415f801e106c1fd8073083e07c4063838e8227041c30b40f78cde03fc32c40238736003c1d18073074a031c04a8378801f003c1cd800f00e60e941d482db00460e5a06ac15502b2057c20e40238476056c0ab82a904be0b1a007c023061e003a054c07304320352007c023001e084c10182070432194407b400f82f201bc0aa815b001e0744195833106660bb403f806f00e602a41ed829f07c6044c1f940a982ae19fa007c07308220f8405484150552003a0bcc0b902c3012c021805c827b05540ac827703560bc41b2866f0d4a0b841fd40f780e6104407b83da8237087c0b040f782aa056c0ac821f053e03da011c02300e60e2c08d838f05a6003a08dc38f05520dfa007c23702b6055c00782e90cf102a616984148047008c05480c705a60fea011c023015205fc0ab815b046e076c19a835f018e0fb434a83c50cde014c1f440a9804601cc1d284110152107a06ac223080d02a6039808b07b60fcc16a83cf07c5008e03980a903020e9406a807300a6087c01183db02c2) (ReplayFast.packedGroup 6 0x7c000805309b6030c232400188ca00042bd401f80fe007c01685a30b4a01e41e3823906ea0c9c04280250a8a0124272821b015219cc2cd40a9808e0212012c025008e166a03fc01f005a0354042817d010a007c01685a50a8a007c01680470b3602542cf859500fe0b1a042c01f005a11dc0b5847700a6030c27240798b460b5c2d2401f8042007a012c1010165008609780850106029c010401f805a01e400f849d05a6007c2178053092a010c24c849d0152009422840a98116014c34b849500861264035849b090a0a2c0e082a902350096352835d0c9601ea00fc16b00a605a410c816b00a6140c11c80cf0a020f1c1b7837506be0c9c1c884cf00aa09040e184f7000e0094054801f0505033e0b58053019e034c009c01309f5034e02984fd0a0608e40e2802b09d5033e0b581e3050501ee163848480f300b403ac0c30881004e009825080af0a24128402d805a01e402b80c50046135a02bc079005a031c23040238122024c067802300ae01d203cc07b005a03140694049869a09643318079041e0122069c0910126020c06784be8107018c0ce817880f700b4062807b003605ac241842b08f6020c23e40b384720a2c13a8294810708e40a2810f090211d408983b5089a01fe0ad836e80f703140168053018e10aa016c07b005a01fc04180f103ee031426f84d909ba138c15482db01b1020e03f80c502d610a4234846d08e6085c11b82db010611c40e08241068e192c0c6836a810701ac22586a506ba192c0bb407f83e2006a016c04700a601ec06280c70851004e147819b039200b4009816f035901ee170807f01060314063807f00f610ec10c814500d6010c02984bb096e12bc0e082370696098a03dc0c5018e01fc11c81450166034c00d80df069a014403d868d00c5037e21c810f0865034e02c8424816701ac21240858c7604f2041c13d0106035c097811480ff0b84062807f01e2051404284d501fe03840f88519046e011c287866f04ee19241b281bd060e142409980e6810b01fc07880c5010a07c40fb84d309a2036c266408580fe034c07880c5012a131c059808501bd02ce07d836f06e20d7c174866f01660aa427740fb857e0ed414484ef0cde06ec1ae817b066619fa06fc50b010e13c2069c07f008f02540488093008d01fe06280c701be117c21d80ff01c2010c02984b7095e08dc07b83450c92049406981c10976056403f811681bf031406380df084e010c045845908ae036c22740df823e0484045801b018e037c144815881bf006c07080ff02820afc1b7837106e60ddc1af82e906160c8c33780fb02a6122425580df0951048600d80c5018e10cc337835d0c96062c1b5411f818a031c029842481e3058417d40478506011c12880370199037e08f80b281b70aa406cc2c7062e02ca05dc05504fa037c078404f8a5a013c06c80db0176015402c84e9018211fc0a18037012a032200fc325003e018a05dc04f01b6151c05d80d900a6159c0a285ab09d219541ae80c108fe04842d640db81b2036c02c868701b602ec02780d9027e03f415280fd02a60c7c1af805502aa0a14137835b0a690556289822f0285036e0278108817709a4027c5210a5a041c28e86a9028a147c29d80fd0d0e149402782a50c9e02c429a853701761322027c52d0d0e0554027814a81b3065406c80fd01b5065608386a90d0e1474296853301ee147a04fc61d013e18a206dc19501b614ca0cac2690a5a14842998145025a032a0c9c0e9062e0b320bec107023905e601a805c81d308ec074417381fe147a0aac521021614920a8c69106dd050e0d9800784a2001c14141218c96041415c8120823b04f401a811c81b30364299407d828a049c03e8698826700fc01b40d98a5a14e429d8269002e088c06c835d0c96048416381328093024c024413d8122024c02e8011033904ce04a8536824315d434480950b890476048809301cb004403040db84e214e2065c22306a901062a9804109fd005e223801705c607e40f5824301931acc19680cd063101be13b806f0cdd021e08e866e80df0a341b24017888e005c03784ad069e10cc058846903d612bc0f9848909560a2c25482a9059a089c11d81c506de0d0c0b9817b032a06da037c06f088e005c24d849d069e10bc23281eb093201ce0a7823b021d01be2238017069e01bc21c8225069e10e405881eb097607cc247817d096a12c411d82a9058e07141b7837102e60ba40ca865f03c101be00b844700de11cc16c844708e60d3c0f5813d0cb605e2037c34f00de07ac0be8449088a08ec087813302a20372037c491085a0a2c0a1810f00e608ec0df848b03d2121a00bc447002e12b424d845d08e209dc0be808706ca0c1c33d803f01b61a7a00bc447002e12542288465029a055424e817d021e194c11d81bf093207a42494017828a0b7c037845508d2041413980e1095e0a2c244812106060c741ae867b0562052c32a82bd002e032406582ff05f901be22382df028a01bc22f844b051605541a981bf03f2114a037c14505be098c1b4832306ce0bac1b2830706ba09c411181050326034409281970852118c02080b7024e0394037867708c1065e08280e10cf6010421682a70875064e0a282df04c60d94183835d0c9609c411681eb017e00fc338817908e505560c981550935064e081810108a1))) (q (q (ReplayFast.packedGroup 6 0x1de019807500ee0d3c28480590182129a03bc07b0a12156c03b85c100ea0164113807880f7014c2ad80770b8201d42f78059044601e602484a680ef0b7c03ac0330b9e00ac14581eb0b5e172c0c9867c80d304ac06084ec80b307f4019c03300ed0126139814d020a01fa019c033028201a4062811b0206012403a80e104e601f403c80f100a6042c0ab807a809301a4062811b028a040c0a0803304b20164024821300f6042c138807f82560d52034c14f028200cc08d810300d201d432a835d057201fa034c11b004e0304085403385be046a015c1fd005607ac0f9859108d615f42c7857105b204ac16383770646030406884dd069e14fa015c0db005607ac0fe859308da0b6401984df069e150403480d1063e014c1af816d0b1501a60958572806707f4060846c805707f4015806d002d00ae06d81d703fa0c6c16f81cd0c6a00ac2bb856902560304271822d00da19d405e818103f20ad415b815d0d0200cc0c285888057036c16f81d703fa0c6c0e281cd0056030426c806d069e07e42b7815d0142028c0b2806881b715ac2c182d103d604642bf40a38b0a15b42bc823b038a0aa416c81dd0591028629e8541023214fa04fc0c1097900d60a682c10caa087c05d4029813e028c05086128007036c00180d4804f04740ff8047006a013c013813d009a00a201ac035027903ce0a28354803b00740794001800205ca027c001009d005e000801680830004020416180020c420afc0010bf1056e00085c482b3000422d41558002150a0a8c00108dd052e0008574828f000427941438002170a0a0c0010b7d04fe00085b6826f00042e34135800217d2099c0010bb504be000855e8253000428b4127800217da092c0010bc1048600085fc823f00042ea411b8002173208bc0010b41044e00084b282230004246410f800212e2086c001086d042e00084a281ff00042a640fb8002157206fc0010aa50376000844681b7000429b40d98002147a06ac0010a39033e00084fe818f000428d40c58002141a061c0010a1902fe00084e88177000428940b3800214d2058c0010a65026e0008538812700042c6408f80021382044c0010b01021600085e8810700042fd40818002158a03fc0010be101ee00085ec80f300042d340778002161a03ac0010ab101be088824280d30a4c0df8275049218fa02bc22d0179007e00f801a807700042af85430d12158a00fc1fd007600040a2804f008e04742fb85fb0b5215742c6801f0b8500ee00081fd03ee068411a804f023a020c04880930c5a04a401d821102c606da012c001099100860008520803f0b5404d401b800214b2009c2d50c9d000e00085250a76021c2994001811e000c0108001063a192c02b82be80030004062801f018e006c214807b0856004c216808f0006052c06780fb020602ec21c4021811e000c00d8001018e0314029843a8003006c03a801f09b6007c00d807b09ca023c2178021000213f4275808103ce13ea010c01f003601ec27285030472023c10c850106da0dbc1af831509f607d4358815e803f023c00f401b811e01fa009c12d02fd0006000801f0036030c06386350026000a00dc0010036007e0298002803701fc0a480db003603ec00f80b1018a12140a88078803f10bc21d809b0859006e001810700aa0192001c00100d20354010806f01fa01fc00d80b30006007c03b84aa803f01fc059801b004a022400f80dc800701fc03d801b069a000c1a8406f80d203540108695021101a6010800101aa01a403f80b3020e03f400d843d0886111403f80b300f6006c18d806f0cc2051c070866f04ee079405c40698042000403480d480df117c2288085089d01a603f80b301fa041c012807700d208c400d80bf007e0374037844080ef12bc24a8085091101a6059806908e5008606c800100ee01fc000807b0036037c18d80210cc20d3206fc07f0166000400d8113004a03740a3843f087a112404d844080ef01fc059801b01be10940628077092d0086124823d05ca006c05980dd01120e44139835d0c66192c0828020811312d424d84bb0112149a034c0b300d211a207dc451018a109a06fc499018a10d2010c0790041037622f845908a2022422740db8852031423240d980fe006c06a823100ce1a0405e4069803602cc232844b031a01a2012c01b016611b424c8459004a122c070827701fe01f206ac07f01660354062844081ab01fc0598424804f07dc013407f80fe034e09e8035009a018a010c01b004100ae11d802a819f04fc341402580360092059c09d02d502a6022819c80ef01dc0e940898216049c06e407f83ee01fa042c13f011101fe01180850152031403f80950bb101fe05480c5010a177c058807b0b3a15f42d9807f05dd02a60428515012a144427d807b09ce13440a384dd09e2026e07f8089824e193a042c047046602140628089000202542e985510afe04d42da4089816208dc0e28089000201dc06d85b10a920cdc17982f705ea0b9c197834903460902044c07b0bae155416185a4810b011c0428095098d0216000808501b61302042c2370a1e135427a850309c6049c0a58321064e02240ff850880ff153c34885b280f70434000401f846e007a03cc07b093900b604d80b8804b05ac255402182d6126200fc2dd026d0006016801f000200842b24001805a) (ReplayFast.packedGroup 5 0x740178273002a05140188129028e031c32782b902560d7408681f7006900c60038053011600c410f8223026900c600380f1005a0a4c006802b05be00740178273002a0514160804906ba056c3258689026d00be0a284bd01fe03c4029802d02c203ec09580ca805b01a4086401d85be001c0068155003a023c078805302a2024c111804902950076060815103fe007a00ac015003a001c02182df0182051c024821f067a071c05d4015803a001c00a804305be0514006802b021a054432a835d02220ae4087401d802a00340ac8007001a010c04f4007803a013c006802b05260b94134804700a6001c319827300b212f200ec04f001a00ac149816104920b941348632801b0034018804b067a0a4c1348011004e005c01d811f022e033c07c814900e20d9c17580b7007e0074030401583de007a006c00d0152004404b8099002a1a2c072400d8062012c017800d008a013402e8017006603040168054805f022408f8085024a01cc067400d80960a4c018802f001a024403c402f8022035c077400d802200f4030802f0019012e02f8051069a004402580af00c1017e028834d002205c202ac33d05be05141aa82710182030a01dc0c105be051419e808f018602fc0818271025a0d52018c05500220192016c12b028d00a601d86a1097900460148011069e00c4069802d002e14a406084c4806307ac008c0290152041c02780310132025c00a801101ae03d400380b0806300a4058802d80aa0a0c12880630062064406640298152034c014804f00be096402886b30059017e0d080788053017c06981a1002e041c1a781eb03e607e418d808d01920d5c1218063056e03b4060802904e2132a02fc05f03e6006a02fc0d30342005c083807b00a2017c02680eb01da02341598131005209c4297407b81a601f418d807b0512018c0dd819106ad01f60f5801a80f7034c18d852b00f6061c031407b827e02140c9813280f3005c03bc01b00eb0304012403d808a00f40cf80e280d3014c00b402b8056037c081815480b3037c06081588067040c04780c102a100ae08081050111007e015829303fa009c0238023012a09a417281610492007c05380ad0156045431081750c8206240c18645031e190a015c077006600ac145805900d2121c0f581f30942064c24f406980f201d403b82d9006600ac1458103028a01a40a9831d0c960b2c344820306aa09cc0f5855680d301e403a814500ee0b64019802b025604b42cb854b04e607cc2dd821f058201a41ae80430c961a242de407980ea01e4095852280f300cc1a7807500ee0b64015810300f213b40a2864f03d6141203cc0c100e9)) (q (ReplayFast.packedGroup 4 0x3fc00f800d025d00c6058802f808e014c03b80dc805b0034027802d011602ca016c02d03ee02ca016c01b005a04440608146805b03f435480110026057c0168113018204a2016c64f018e0304087400b80de0032000c00101a90016002800b007100ae3408066805307f400b4021803604b4010401d8082047a007c06b0026014c007813f028603fc09b822304ee0b540af8354801f01ac009815f001d004e0a2814d01bd003e021805300d6022c05a802d001e007408f801301050076021805300d6022c05a802d001e00a414382230266037c042801d038a09dc07482a9066a0cec18282670626048c09c813b01ce179c01f81a50cd602e2014c01f0052037a00fc22306aa193c13b8080801f0494093812f001e04840a2812b04ee0d8a00ec00d024a08ec042401580220422006c015009e003200ac01b008601d404a80dc801b07b404a806700ca02640b34007801a005406f8007003a007c06780530086047c092813f0053021c042401f803a005400680df029a0224015865506ba021415c813e803b0a4c134401585be005400e802f00521954060835d0c96007c0898689021d007e0148273003a051416f802f0caa0d941838671007e00dc00f4029805e02d400a82df001a0a4c01480c102c2011c0ac402f85260034015800705be) (ReplayFast.packedGroup 3 0x40028067000a02ac180801900c900060fc8001004e000435481f1008e000a000c01b0002009406080dc800300040038057000a010c0154007800208b405e80a5000a019a000c04b0036008c029801700120004003800f0135002601080b101aa036435480f6800b00340368015000a0b8c0064005801a00a400680050cea004404e800b00120c6c02d400580c6003400980ab000a07ac346401383f2003601786a9009e004407e8013001a047c06f82770cde001c1b2808901360c1c07080e7003a03c4007400d801a00bc354801102be07c4001400d8022004c016821f0d5203f4079803104ee))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11819 : (runProg 5 (evenMask 217) (s11819,get4 s11819 0) p11819).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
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
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h20 h62 h72 h79 h80 h84 h103 h104 h108 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u103 (R u79 (R u72 Z335 72) 79) 103)
  have u8 := (R u72 Z353 72)
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u75 := (R (R (R u79 (R (R Z772 u71 71) u77 77) 79) u80 80) u111 111)
  have u95 := (R (R (R u79 (R (R Z774 u71 71) u77 77) 79) u80 80) u111 111)
  have u94 := (R u95 (R u93 Z1484 93) 95)
  have u89 := (R u95 (R u93 Z1489 93) 95)
  have u85 := (R u95 (R u93 Z1490 93) 95)
  have u125 := (R u95 (R u93 Z1492 93) 95)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u95 (R u93 (R u79 Z1582 79) 93) 95)
  have u91 := (R u95 (R u93 (R u79 Z1591 79) 93) 95)
  have u87 := (R u95 (R u93 (R u79 Z1593 79) 93) 95)
  have u127 := (R u95 (R u93 (R u79 Z1595 79) 93) 95)
  have u11 := (R u75 Z512 75)
  have good : Claims4 f s11819 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R u108 Z2290 108),Z4595,Z5989⟩,⟨Z498,(R Z2781 u126 126),Z4987,Z498⟩,⟨Z1205,Z3501,(R Z5144 u96 96),Z1205⟩,⟨Z1821,(R Z4079 u96 96),(R (R Z5537 u87 87) u96 96),Z1821⟩⟩,⟨⟨(R u65 Z67 65),(R u45 Z2336 45),(R Z4718 u127 127),Z6877⟩,⟨(R u16 Z577 16),(R u124 Z2976 124),Z5015,(R u16 Z577 16)⟩,⟨Z1375,Z3618,(R (R Z5347 u20 20) u84 84),Z1375⟩,⟨Z1924,Z4163,(R Z5603 u96 96),Z1924⟩⟩,⟨⟨Z267,(R Z2456 u44 44),(R (R (R Z4941 u20 20) u84 84) u96 96),Z7762⟩,⟨(R u16 Z789 16),(R u62 (R Z3182 u61 61) 62),(R (R (R Z5076 u20 20) u84 84) u91 91),(R u16 Z789 16)⟩,⟨(R u29 Z1502 29),Z3737,(R Z5425 u87 87),(R u29 Z1502 29)⟩,⟨Z2044,(R (R (R Z4310 u20 20) u84 84) u127 127),(R (R Z5671 u91 91) u127 127),Z2044⟩⟩,⟨⟨(R (R u72 (R Z400 u71 71) 72) u80 80),(R u113 Z2558 113),(R Z4966 u87 87),(R (R u72 (R Z400 u71 71) 72) u80 80)⟩,⟨(R u29 Z1044 29),(R u62 Z3280 62),(R Z5110 u87 87),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z3875,Z5499,(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2215 u11 11),(R Z4487 u91 91),(R Z5738 u96 96),(R Z2215 u11 11)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u45 Z2305 45),Z4606,Z6750⟩,⟨Z503,Z2787,(R Z4993 u91 91),Z503⟩,⟨(R (R (R Z1249 u84 84) u87 87) u96 96),Z3536,(R Z5156 u127 127),(R (R (R Z1249 u84 84) u87 87) u96 96)⟩,⟨Z1834,Z4099,(R (R Z5550 u87 87) u127 127),Z1834⟩⟩,⟨⟨Z87,(R u109 Z2356 109),(R Z4907 u87 87),Z7243⟩,⟨(R u75 Z599 75),Z3018,Z5022,(R u75 Z599 75)⟩,⟨Z1416,Z3677,(R (R (R Z5364 u20 20) u84 84) u96 96),Z1416⟩,⟨Z1948,(R Z4187 u127 127),Z5620,Z1948⟩⟩,⟨⟨Z281,(R u113 Z2507 113),(R (R (R Z4951 u20 20) u84 84) u127 127),Z281⟩,⟨(R u16 (R (R Z799 u8 8) u15 15) 16),(R (R Z3234 u31 31) u61 61),(R (R Z5083 u20 20) u84 84),(R u16 (R (R Z799 u8 8) u15 15) 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z3759,(R (R Z5443 u91 91) u96 96),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2115 109),Z4335,(R Z5710 u96 96),(R u109 Z2115 109)⟩⟩,⟨⟨(R Z429 u11 11),(R u113 Z2613 113),(R Z4970 u87 87),(R Z429 u11 11)⟩,⟨Z1121,Z3333,Z5122,Z1121⟩,⟨Z1730,Z3879,(R (R Z5520 u87 87) u127 127),Z1730⟩,⟨(R u108 Z2273 108),(R Z4519 u96 96),(R (R Z5746 u96 96) u127 127),(R u108 Z2273 108)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z4655,Z6758⟩,⟨(R u79 (R u75 Z539 75) 79),(R (R Z2835 u87 87) u127 127),(R (R Z5001 u91 91) u127 127),(R u79 (R u75 Z539 75) 79)⟩,⟨Z1322,Z3575,Z5172,Z1322⟩,⟨(R u108 Z1853 108),(R (R Z4126 u20 20) u84 84),(R (R Z5571 u87 87) u127 127),(R u108 Z1853 108)⟩⟩,⟨⟨(R u65 Z118 65),(R u109 Z2362 109),Z4911,Z7626⟩,⟨(R u45 (R u29 Z628 29) 45),(R u124 (R u108 Z3092 108) 124),Z5038,(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R (R Z1460 u84 84) u91 91) u96 96),Z3715,(R (R (R (R Z5372 u20 20) u84 84) u96 96) u127 127),(R (R (R Z1460 u84 84) u91 91) u96 96)⟩,⟨(R Z1973 u104 104),(R (R (R Z4266 u20 20) u84 84) u91 91),(R (R Z5654 u91 91) u96 96),(R Z1973 u104 104)⟩⟩,⟨⟨(R u72 Z287 72),(R u113 Z2515 113),(R Z4955 u96 96),(R u72 Z287 72)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u62 Z3266 62),Z5095,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u16 Z1618 16),Z3826,(R Z5458 u96 96),(R u16 Z1618 16)⟩,⟨(R Z2158 u44 44),Z4355,(R Z5718 u96 96),(R Z2158 u44 44)⟩⟩,⟨⟨Z471,(R u62 Z2748 62),(R Z4975 u87 87),Z471⟩,⟨(R Z1144 u85 85),Z3403,(R Z5131 u91 91),(R Z1144 u85 85)⟩,⟨Z1759,Z3883,(R (R Z5525 u87 87) u91 91),Z1759⟩,⟨(R u124 (R u108 Z2278 108) 124),(R Z4534 u96 96),(R Z5782 u127 127),(R u124 (R u108 Z2278 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u62 (R u45 Z2332 45) 62),Z4679,Z6830⟩,⟨(R u79 (R u75 Z556 75) 79),Z2875,(R Z5006 u96 96),(R u79 (R u75 Z556 75) 79)⟩,⟨(R (R Z1356 u89 89) u94 94),Z3595,(R Z5182 u127 127),(R (R Z1356 u89 89) u94 94)⟩,⟨(R u45 Z1880 45),(R Z4146 u96 96),(R Z5598 u96 96),(R u45 Z1880 45)⟩⟩,⟨⟨(R Z191 u84 84),(R u45 Z2385 45),Z4917,Z7696⟩,⟨(R (R (R Z718 u77 77) u80 80) u94 94),(R u124 (R u108 Z3098 108) 124),(R Z5050 u127 127),(R (R (R Z718 u77 77) u80 80) u94 94)⟩,⟨(R u29 Z1477 29),Z3722,(R (R Z5408 u20 20) u84 84),(R u29 Z1477 29)⟩,⟨(R (R (R u103 (R Z2027 u71 71) 103) u104 104) u111 111),(R (R Z4286 u20 20) u84 84),(R (R (R Z5662 u91 91) u96 96) u127 127),(R (R (R u103 (R Z2027 u71 71) 103) u104 104) u111 111)⟩⟩,⟨⟨Z293,(R u49 Z2531 49),Z4960,Z293⟩,⟨Z927,Z3273,(R (R Z5103 u87 87) u91 91),Z927⟩,⟨(R u49 (R u1 Z1678 1) 49),Z3861,Z5468,(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2210 u44 44),Z4447,(R Z5732 u96 96),(R Z2210 u44 44)⟩⟩,⟨⟨Z486,Z2763,Z4981,Z486⟩,⟨Z1167,Z3456,(R Z5139 u96 96),Z1167⟩,⟨Z1763,Z4051,(R (R Z5532 u87 87) u96 96),Z1763⟩,⟨(R u124 (R u108 Z2285 108) 124),(R (R Z4550 u96 96) u127 127),Z5807,(R u124 (R u108 Z2285 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u45 Z2297 45),Z4599,Z5993⟩,⟨Z499,(R Z2784 u126 126),(R Z4990 u127 127),Z499⟩,⟨Z1210,Z3527,(R (R Z5147 u96 96) u127 127),Z1210⟩,⟨Z1822,Z4083,(R (R (R Z5541 u87 87) u96 96) u127 127),Z1822⟩⟩,⟨⟨(R u65 Z68 65),(R u62 (R u45 Z2337 45) 62),(R Z4719 u127 127),Z6996⟩,⟨(R u16 Z582 16),(R u124 Z2987 124),Z5016,(R u16 Z582 16)⟩,⟨(R (R Z1383 u11 11) u31 31),Z3619,(R (R (R Z5353 u20 20) u84 84) u91 91),(R (R Z1383 u11 11) u31 31)⟩,⟨Z1925,Z4167,(R Z5604 u96 96),Z1925⟩⟩,⟨⟨(R u72 Z275 72),(R (R (R Z2485 u80 80) u104 104) u111 111),(R (R Z4943 u20 20) u84 84),Z7790⟩,⟨(R u16 Z790 16),(R u62 (R Z3183 u61 61) 62),(R (R (R Z5077 u20 20) u84 84) u96 96),(R u16 Z790 16)⟩,⟨(R u29 Z1503 29),Z3739,(R Z5426 u87 87),(R u29 Z1503 29)⟩,⟨Z2047,(R Z4326 u96 96),(R Z5675 u91 91),Z2047⟩⟩,⟨⟨(R (R (R u72 (R Z401 u71 71) 72) u80 80) u104 104),Z2574,(R (R Z4967 u87 87) u91 91),(R (R (R u72 (R Z401 u71 71) 72) u80 80) u104 104)⟩,⟨Z1117,(R u124 Z3307 124),(R (R Z5114 u87 87) u127 127),Z1117⟩,⟨(R u113 (R u65 Z1705 65) 113),Z3876,(R Z5502 u127 127),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u108 (R u75 Z2224 75) 108),(R Z4495 u91 91),(R Z5739 u96 96),(R u108 (R u75 Z2224 75) 108)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u45 Z2306 45),Z4607,Z6753⟩,⟨Z504,Z2796,(R Z4996 u91 91),Z504⟩,⟨(R u29 Z1255 29),Z3540,Z5158,(R u29 Z1255 29)⟩,⟨(R u108 Z1846 108),Z4103,(R Z5553 u87 87),(R u108 Z1846 108)⟩⟩,⟨⟨Z88,(R u109 Z2357 109),Z4908,Z7254⟩,⟨(R u108 (R u75 Z600 75) 108),Z3019,Z5023,(R u108 (R u75 Z600 75) 108)⟩,⟨Z1419,Z3707,(R (R (R Z5367 u20 20) u84 84) u96 96),Z1419⟩,⟨Z1949,(R (R Z4254 u20 20) u84 84),Z5643,Z1949⟩⟩,⟨⟨(R u72 Z284 72),(R u113 Z2510 113),(R Z4952 u87 87),(R u72 Z284 72)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z3235 u31 31) u61 61),(R (R Z5084 u20 20) u84 84),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1508 29),Z3762,(R Z5444 u91 91),(R u29 Z1508 29)⟩,⟨Z2133,Z4347,(R Z5711 u96 96),Z2133⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),(R u124 Z2668 124),(R Z4972 u87 87),(R u75 (R u65 Z434 65) 75)⟩,⟨Z1133,Z3337,(R (R Z5127 u91 91) u96 96),Z1133⟩,⟨Z1749,Z3880,(R (R (R Z5521 u87 87) u91 91) u96 96),Z1749⟩,⟨(R u124 (R u108 Z2274 108) 124),(R Z4526 u96 96),(R (R Z5749 u96 96) u127 127),(R u124 (R u108 Z2274 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2329,Z4659,Z6759⟩,⟨(R u79 (R u75 Z543 75) 79),Z2840,(R Z5002 u96 96),(R u79 (R u75 Z543 75) 79)⟩,⟨Z1330,Z3579,Z5173,Z1330⟩,⟨(R u108 Z1859 108),(R Z4135 u87 87),(R (R Z5576 u87 87) u127 127),(R u108 Z1859 108)⟩⟩,⟨⟨(R u75 (R u65 Z129 65) 75),(R u109 Z2364 109),Z4912,Z7681⟩,⟨(R u45 (R u29 Z637 29) 45),(R u124 (R u108 Z3094 108) 124),Z5042,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1469 29),Z3716,(R (R Z5385 u20 20) u84 84),(R u29 Z1469 29)⟩,⟨(R Z1974 u104 104),(R (R (R Z4270 u20 20) u84 84) u96 96),(R (R Z5656 u91 91) u96 96),(R Z1974 u104 104)⟩⟩,⟨⟨(R u72 Z288 72),(R u113 Z2517 113),Z4956,(R u72 Z288 72)⟩,⟨Z883,(R u62 Z3267 62),Z5096,Z883⟩,⟨(R Z1628 u31 31),Z3827,(R Z5459 u96 96),(R Z1628 u31 31)⟩,⟨(R Z2159 u44 44),(R Z4387 u87 87),(R Z5719 u96 96),(R Z2159 u44 44)⟩⟩,⟨⟨Z472,(R u62 Z2749 62),(R (R Z4978 u87 87) u127 127),Z472⟩,⟨(R (R Z1145 u85 85) u94 94),Z3451,(R Z5133 u91 91),(R (R Z1145 u85 85) u94 94)⟩,⟨Z1760,Z3884,(R (R Z5526 u87 87) u91 91),Z1760⟩,⟨(R u124 (R u108 Z2280 108) 124),(R Z4535 u96 96),Z5796,(R u124 (R u108 Z2280 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u45 Z2333 45),(R Z4691 u127 127),Z6833⟩,⟨(R (R u75 Z562 75) u91 91),Z2946,(R Z5008 u96 96),(R (R u75 Z562 75) u91 91)⟩,⟨(R (R Z1358 u89 89) u94 94),Z3596,(R Z5186 u127 127),(R (R Z1358 u89 89) u94 94)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z4147 u96 96),(R Z5599 u96 96),(R u109 (R u103 Z1899 103) 109)⟩⟩,⟨⟨(R u65 Z227 65),(R u45 Z2394 45),(R Z4920 u127 127),Z7699⟩,⟨(R (R Z719 u77 77) u80 80),(R u62 (R Z3179 u61 61) 62),(R Z5053 u127 127),(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1478 29),Z3724,(R (R (R Z5411 u20 20) u84 84) u127 127),(R u29 Z1478 29)⟩,⟨(R (R (R u103 (R Z2028 u71 71) 103) u104 104) u111 111),(R (R Z4290 u20 20) u84 84),(R Z5665 u91 91),(R (R (R u103 (R Z2028 u71 71) 103) u104 104) u111 111)⟩⟩,⟨⟨Z298,(R u113 Z2555 113),Z4961,Z298⟩,⟨(R Z932 u84 84),Z3274,(R (R Z5104 u87 87) u96 96),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z3868,(R Z5472 u127 127),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2211 u11 11) u44 44),Z4451,(R Z5733 u96 96),(R (R Z2211 u11 11) u44 44)⟩⟩,⟨⟨Z491,Z2772,Z4982,Z491⟩,⟨(R Z1170 u31 31),Z3458,(R Z5141 u96 96),(R Z1170 u31 31)⟩,⟨Z1765,(R (R Z4058 u20 20) u84 84),(R (R Z5533 u87 87) u96 96),Z1765⟩,⟨(R u108 Z2286 108),(R (R Z4551 u96 96) u127 127),(R Z5810 u127 127),(R u108 Z2286 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u45 Z2299 45),Z4602,Z6485⟩,⟨Z501,(R Z2785 u126 126),(R (R Z4991 u91 91) u96 96),Z501⟩,⟨Z1216,Z3528,Z5151,Z1216⟩,⟨Z1828,Z4087,(R Z5545 u87 87),Z1828⟩⟩,⟨⟨(R u65 Z70 65),(R u45 Z2338 45),(R (R Z4905 u20 20) u84 84),(R Z7116 u71 71)⟩,⟨(R u75 Z593 75),(R u124 Z2988 124),Z5017,(R u75 Z593 75)⟩,⟨Z1413,Z3620,(R (R (R Z5358 u20 20) u84 84) u91 91),Z1413⟩,⟨Z1931,Z4171,(R (R Z5607 u96 96) u127 127),Z1931⟩⟩,⟨⟨(R u72 Z276 72),(R u49 Z2505 49),(R (R Z4946 u20 20) u84 84),Z7836⟩,⟨(R u16 Z793 16),(R Z3232 u61 61),(R (R Z5079 u20 20) u84 84),(R u16 Z793 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z3756,(R Z5432 u96 96),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2084 45),(R Z4327 u96 96),(R Z5693 u91 91),(R u45 Z2084 45)⟩⟩,⟨⟨(R (R (R u72 (R Z403 u71 71) 72) u80 80) u104 104),(R u49 Z2588 49),(R (R Z4968 u87 87) u96 96),(R (R (R u72 (R Z403 u71 71) 72) u80 80) u104 104)⟩,⟨Z1118,(R (R (R Z3314 u96 96) u126 126) u127 127),(R Z5116 u96 96),Z1118⟩,⟨Z1723,Z3877,(R (R Z5510 u87 87) u96 96),Z1723⟩,⟨(R u108 Z2269 108),(R Z4514 u96 96),(R (R Z5742 u96 96) u127 127),(R u108 Z2269 108)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R u45 Z2312 45) u61 61),(R Z4619 u127 127),Z6754⟩,⟨Z507,(R u103 Z2816 103),(R Z4997 u91 91),Z507⟩,⟨Z1307,Z3566,Z5160,Z1307⟩,⟨Z1848,Z4107,(R Z5554 u87 87),Z1848⟩⟩,⟨⟨(R u1 Z100 1),(R u109 Z2359 109),(R Z4909 u91 91),(R Z7269 u104 104)⟩,⟨(R u108 (R u75 Z601 75) 108),(R (R Z3051 u91 91) u127 127),Z5025,(R u108 (R u75 Z601 75) 108)⟩,⟨Z1425,Z3708,(R (R (R Z5368 u20 20) u84 84) u96 96),Z1425⟩,⟨(R Z1971 u104 104),(R (R (R Z4258 u20 20) u84 84) u87 87),(R Z5646 u127 127),(R Z1971 u104 104)⟩⟩,⟨⟨(R u72 Z285 72),(R u113 Z2512 113),Z4953,(R u72 Z285 72)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z3237 u31 31) u61 61),(R Z5090 u91 91),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z3763,(R Z5449 u91 91),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2136,Z4351,(R Z5712 u96 96),Z2136⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),(R u113 Z2708 113),(R Z4973 u87 87),(R u75 (R u65 Z447 65) 75)⟩,⟨Z1137,Z3339,(R Z5128 u91 91),Z1137⟩,⟨Z1750,Z3881,(R (R Z5522 u87 87) u91 91),Z1750⟩,⟨(R u124 (R u108 Z2276 108) 124),(R Z4527 u96 96),Z5756,(R u124 (R u108 Z2276 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u45 Z2330 45),(R Z4671 u127 127),Z6761⟩,⟨(R u79 (R u75 Z545 75) 79),Z2864,(R Z5003 u96 96),(R u79 (R u75 Z545 75) 79)⟩,⟨(R (R Z1354 u89 89) u94 94),Z3589,(R Z5177 u127 127),(R (R Z1354 u89 89) u94 94)⟩,⟨Z1871,Z4139,(R (R Z5587 u91 91) u96 96),Z1871⟩⟩,⟨⟨(R u72 Z178 72),(R Z2381 u126 126),Z4915,Z7688⟩,⟨Z671,(R u124 (R u108 Z3095 108) 124),Z5043,Z671⟩,⟨(R u29 Z1470 29),Z3718,(R (R Z5398 u20 20) u84 84),(R u29 Z1470 29)⟩,⟨(R Z1976 u104 104),(R (R Z4274 u20 20) u84 84),(R (R Z5657 u91 91) u96 96),(R Z1976 u104 104)⟩⟩,⟨⟨(R u72 Z289 72),(R u113 Z2519 113),Z4957,(R u72 Z289 72)⟩,⟨(R Z907 u20 20),(R u62 Z3268 62),(R Z5101 u127 127),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3830,(R (R Z5463 u96 96) u127 127),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2182,(R Z4403 u87 87),(R Z5720 u96 96),Z2182⟩⟩,⟨⟨Z475,Z2750,(R Z4979 u91 91),Z475⟩,⟨(R (R Z1146 u85 85) u94 94),Z3452,(R (R Z5137 u91 91) u127 127),(R (R Z1146 u85 85) u94 94)⟩,⟨Z1761,Z3885,(R (R Z5527 u87 87) u91 91),Z1761⟩,⟨(R u124 (R u108 Z2282 108) 124),(R Z4538 u96 96),Z5797,(R u124 (R u108 Z2282 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u45 Z2334 45),(R Z4706 u127 127),Z6834⟩,⟨Z565,(R u62 Z2952 62),(R (R Z5011 u96 96) u127 127),Z565⟩,⟨Z1362,Z3614,(R (R Z5322 u20 20) u84 84),Z1362⟩,⟨(R u109 (R u103 Z1912 103) 109),Z4151,(R Z5601 u96 96),(R u109 (R u103 Z1912 103) 109)⟩⟩,⟨⟨(R (R (R Z244 u71 71) u77 77) u85 85),Z2435,(R (R (R Z4938 u20 20) u84 84) u87 87),Z7736⟩,⟨(R (R (R Z720 u77 77) u80 80) u94 94),(R u62 (R Z3180 u61 61) 62),(R (R Z5073 u20 20) u84 84),(R (R (R Z720 u77 77) u80 80) u94 94)⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),Z3733,(R (R Z5419 u87 87) u91 91),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩,⟨Z2041,(R (R Z4294 u20 20) u84 84),(R Z5666 u91 91),Z2041⟩⟩,⟨⟨(R (R (R Z325 u8 8) u15 15) u39 39),(R u113 Z2556 113),Z4962,(R (R (R Z325 u8 8) u15 15) u39 39)⟩,⟨(R Z933 u84 84),(R u62 Z3278 62),(R Z5108 u87 87),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3873,Z5476,(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2212 u11 11) u44 44),Z4455,(R Z5734 u96 96),(R (R Z2212 u11 11) u44 44)⟩⟩,⟨⟨Z496,Z2776,Z4985,Z496⟩,⟨Z1201,Z3470,(R Z5142 u96 96),Z1201⟩,⟨(R u103 Z1796 103),Z4063,(R (R Z5535 u87 87) u96 96),(R u103 Z1796 103)⟩,⟨(R u124 (R u108 Z2287 108) 124),Z4567,(R Z5856 u127 127),(R u124 (R u108 Z2287 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u45 Z2301 45),Z4603,Z6533⟩,⟨Z502,(R Z2786 u126 126),(R Z4992 u91 91),Z502⟩,⟨(R u72 Z1243 72),Z3531,Z5152,(R u72 Z1243 72)⟩,⟨Z1831,Z4095,(R Z5546 u87 87),Z1831⟩⟩,⟨⟨(R u65 Z71 65),(R u62 (R u45 Z2339 45) 62),Z4906,(R Z7166 u71 71)⟩,⟨(R u108 (R u75 Z595 75) 108),(R Z2997 u126 126),(R Z5020 u127 127),(R u108 (R u75 Z595 75) 108)⟩,⟨Z1414,Z3675,(R (R (R Z5359 u20 20) u84 84) u91 91),Z1414⟩,⟨Z1945,Z4175,Z5612,Z1945⟩⟩,⟨⟨(R u72 Z277 72),(R u113 Z2506 113),(R (R Z4947 u20 20) u84 84),Z7845⟩,⟨(R u16 Z796 16),(R (R Z3233 u31 31) u61 61),(R (R Z5082 u20 20) u84 84),(R u16 Z796 16)⟩,⟨(R u29 Z1505 29),Z3758,Z5438,(R u29 Z1505 29)⟩,⟨(R u109 Z2110 109),Z4334,(R (R Z5701 u91 91) u127 127),(R u109 Z2110 109)⟩⟩,⟨⟨(R (R (R u72 (R Z404 u71 71) 72) u80 80) u104 104),(R u113 Z2604 113),(R Z4969 u87 87),(R (R (R u72 (R Z404 u71 71) 72) u80 80) u104 104)⟩,⟨Z1119,Z3325,Z5120,Z1119⟩,⟨Z1729,Z3878,(R Z5516 u87 87),Z1729⟩,⟨(R u124 (R u108 Z2271 108) 124),(R Z4518 u96 96),(R Z5743 u96 96),(R u124 (R u108 Z2271 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u109 Z2315 109),Z4651,Z6755⟩,⟨Z509,(R u103 Z2819 103),(R Z4998 u91 91),Z509⟩,⟨Z1316,Z3570,(R Z5164 u127 127),Z1316⟩,⟨(R u108 Z1852 108),(R Z4119 u127 127),(R Z5566 u87 87),(R u108 Z1852 108)⟩⟩,⟨⟨(R u75 (R u65 Z116 65) 75),(R u109 Z2360 109),(R Z4910 u96 96),Z7576⟩,⟨(R u108 Z606 108),(R u124 (R u108 Z3090 108) 124),(R Z5028 u127 127),(R u108 Z606 108)⟩,⟨(R u124 Z1455 124),Z3710,(R (R (R Z5369 u20 20) u84 84) u96 96),(R u124 Z1455 124)⟩,⟨(R Z1972 u104 104),(R (R Z4262 u20 20) u84 84),(R (R Z5653 u91 91) u96 96),(R Z1972 u104 104)⟩⟩,⟨⟨(R u72 Z286 72),(R u113 Z2514 113),(R Z4954 u91 91),(R u72 Z286 72)⟩,⟨(R u113 (R u65 Z866 65) 113),Z3264,(R Z5091 u96 96),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z3773,(R Z5457 u96 96),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R Z2157 u44 44),Z4354,(R (R Z5716 u96 96) u127 127),(R Z2157 u44 44)⟩⟩,⟨⟨Z459,Z2734,(R Z4974 u87 87),Z459⟩,⟨(R (R Z1142 u85 85) u94 94),Z3385,(R Z5129 u91 91),(R (R Z1142 u85 85) u94 94)⟩,⟨Z1755,Z3882,(R (R Z5523 u87 87) u91 91),Z1755⟩,⟨(R u108 Z2277 108),(R Z4531 u96 96),(R Z5760 u127 127),(R u108 Z2277 108)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u45 Z2331 45),Z4675,Z6829⟩,⟨(R u79 (R u75 Z551 75) 79),Z2870,(R Z5005 u96 96),(R u79 (R u75 Z551 75) 79)⟩,⟨(R (R Z1355 u89 89) u94 94),Z3591,Z5178,(R (R Z1355 u89 89) u94 94)⟩,⟨(R u45 Z1879 45),(R Z4143 u91 91),(R Z5588 u91 91),(R u45 Z1879 45)⟩⟩,⟨⟨(R u72 Z185 72),(R u45 Z2383 45),Z4916,Z7691⟩,⟨Z696,(R u124 (R u108 Z3097 108) 124),(R Z5046 u127 127),Z696⟩,⟨(R u29 Z1471 29),Z3719,(R (R Z5403 u20 20) u84 84),(R u29 Z1471 29)⟩,⟨(R (R (R u103 (R Z2025 u71 71) 103) u104 104) u111 111),(R (R Z4278 u20 20) u84 84),(R (R Z5658 u91 91) u96 96),(R (R (R u103 (R Z2025 u71 71) 103) u104 104) u111 111)⟩⟩,⟨⟨Z290,(R u113 Z2521 113),Z4959,Z290⟩,⟨Z926,Z3272,(R Z5102 u87 87),Z926⟩,⟨(R u49 (R u1 Z1675 1) 49),Z3854,Z5467,(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2189,(R Z4427 u96 96),(R (R Z5724 u96 96) u127 127),Z2189⟩⟩,⟨⟨Z478,(R u62 Z2754 62),(R Z4980 u96 96),Z478⟩,⟨Z1160,Z3454,(R Z5138 u96 96),Z1160⟩,⟨Z1762,Z3886,(R (R (R Z5531 u87 87) u91 91) u127 127),Z1762⟩,⟨(R u124 (R u108 Z2284 108) 124),(R (R Z4549 u96 96) u127 127),Z5802,(R u124 (R u108 Z2284 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u62 (R u45 Z2335 45) 62),(R Z4707 u127 127),Z6847⟩,⟨(R u16 Z576 16),(R u62 Z2965 62),Z5014,(R u16 Z576 16)⟩,⟨Z1369,Z3615,(R (R (R Z5335 u20 20) u84 84) u87 87),Z1369⟩,⟨(R u109 Z1917 109),Z4155,(R Z5602 u96 96),(R u109 Z1917 109)⟩⟩,⟨⟨Z247,(R u16 Z2455 16),(R (R (R Z4940 u20 20) u84 84) u91 91),(R Z7743 u104 104)⟩,⟨(R (R (R Z721 u77 77) u80 80) u94 94),(R u62 (R Z3181 u61 61) 62),(R (R Z5075 u20 20) u84 84),(R (R (R Z721 u77 77) u80 80) u94 94)⟩,⟨(R u29 Z1501 29),Z3735,(R Z5424 u87 87),(R u29 Z1501 29)⟩,⟨Z2042,(R (R Z4295 u20 20) u84 84),(R Z5667 u91 91),Z2042⟩⟩,⟨⟨(R u72 Z391 72),(R u113 Z2557 113),(R Z4965 u127 127),(R u72 Z391 72)⟩,⟨(R Z959 u20 20),(R u62 Z3279 62),(R Z5109 u87 87),(R Z959 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3874,Z5494,(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2214 u11 11) u44 44),(R (R Z4471 u91 91) u96 96),(R (R Z5737 u96 96) u127 127),(R (R Z2214 u11 11) u44 44)⟩⟩,⟨⟨Z497,Z2779,Z4986,Z497⟩,⟨Z1203,Z3489,(R Z5143 u96 96),Z1203⟩,⟨Z1815,(R Z4075 u91 91),(R (R Z5536 u87 87) u96 96),Z1815⟩,⟨(R u124 (R u108 Z2288 108) 124),(R Z4587 u127 127),(R Z5865 u127 127),(R u124 (R u108 Z2288 108) 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11819 ok11819)
