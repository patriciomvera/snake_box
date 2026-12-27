import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s24317 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 878307492533633076) (lf 548871) (lf 548871)) (node (lf 8633859947400709554314) (lf 9298167906335885885470) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8117540287063797563540) (lf 129752775065608) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1148555360443678942) (lf 1062958376059191352) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 13624254603) (lf 139651063988296) (lf 13624254603) (lf 13624254603)) (node (lf 65424767508519) (lf 819749695013699628) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101305045) (lf 882796796832153638) (lf 15101305045) (lf 15101305045)) (lf 3244337)) (node (node (lf 954862087519248516) (lf 1134999475544096796) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4094074925) (lf 8264961099116549947444) (lf 4094074925) (lf 4094074925)) (node (lf 15638241477) (lf 936830095480487944) (lf 15638241477) (lf 15638241477)) (lf 3219847)) (node (node (lf 123158188507292) (lf 783718704742776862) (lf 123158188507292) (lf 123158188507292)) (node (lf 126458200121538) (lf 1135012667535720512) (lf 126458200121538) (lf 126458200121538)) (node (lf 16443662517) (lf 127557308678164) (lf 16443662517) (lf 16443662517)) (lf 1008913529518686238))) (node (node (node (lf 7158066364012550996100) (lf 1135014320561684532) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 25841409253391) (lf 819754099502661684) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804250415255) (lf 130852286726156) (lf 135804250415255) (lf 135804250415255)) (node (lf 3195139) (lf 1098992671441977412) (lf 3195139) (lf 3195139))) (node (node (lf 112710479093893) (lf 138546787237955) (lf 112710479093893) (lf 112710479093893)) (node (lf 9076653869361651925158) (lf 1008900880974069804) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8523604055) (lf 130854233006136) (lf 8523604055) (lf 8523604055)) (lf 3350935)) (node (node (lf 963870385950048390) (lf 9371729701549977747484) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564735) (lf 7822338320538517733428) (lf 1564735) (lf 1564735)) (node (lf 16577847527) (lf 129756331835400) (lf 16577847527) (lf 16577847527)) (lf 810737553593761820)) (node (node (lf 125906229469349) (lf 9297933719155262193694) (lf 125906229469349) (lf 125906229469349)) (node (lf 12249052438445024641036) (lf 9371900858127027437632) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 13798700558169410289718) (lf 1044936278686498838) (lf 13798700558169410289718) (lf 13798700558169410289718)) (lf 107215269986368))) (node (node (node (lf 13221601413) (lf 1008913531129298998) (lf 13221601413) (lf 13221601413)) (node (lf 3691421747) (lf 1008911880922333248) (lf 3691421747) (lf 3691421747)) (node (lf 761939) (lf 1130504671472320532) (lf 761939) (lf 761939)) (node (lf 3244301) (lf 1108015263993741382) (lf 3244301) (lf 3244301))) (node (node (lf 1171593) (lf 1135024764781297750) (lf 1171593) (lf 1171593)) (node (lf 12416639145) (lf 9371756733043346669614) (lf 12416639145) (lf 12416639145)) (node (lf 15101305049) (lf 118760544624710) (lf 15101305049) (lf 15101305049)) (lf 3391829)) (node (node (lf 1269899) (lf 7896026204447548293148) (lf 1269899) (lf 1269899)) (node (lf 12819226783) (lf 9372080995515052818484) (lf 12819226783) (lf 12819226783)) (node (lf 139104127639725) (lf 6789068429939049660430) (lf 139104127639725) (lf 139104127639725)) (lf 1008895937198424092)) (node (node (lf 96218610196615) (lf 7084369466302363254814) (lf 96218610196615) (lf 96218610196615)) (node (lf 43435743043599) (lf 7896161338824648720460) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577896665) (lf 1108015260772515862) (lf 16577896665) (lf 16577896665)) (lf 954857689941966892))) (node (node (node (lf 10134610055) (lf 963875879145463872) (lf 10134610055) (lf 10134610055)) (node (lf 93091568025198314593337380) (lf 1144031964371599446) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 2056403) (lf 127553751924758) (lf 2056403) (lf 2056403)) (node (lf 3440927) (lf 134156258050164) (lf 3440927) (lf 3440927))) (node (node (lf 3557007381) (lf 6641539521041959993372) (lf 3557007381) (lf 3557007381)) (node (lf 1548443) (lf 1135002771931070510) (lf 1548443) (lf 1548443)) (node (lf 1990887) (lf 15973613691) (lf 1990887) (lf 1990887)) (lf 3408225)) (node (node (lf 86441664369572064459407374) (lf 7822338307344378200092) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1613893) (lf 9371864823832450269238) (lf 1613893) (lf 1613893)) (node (lf 131407344877742) (lf 1062939681945321492) (lf 131407344877742) (lf 131407344877742)) (lf 878301993499017246)) (node (node (lf 128105521160357) (lf 1008893184392626206) (lf 128105521160357) (lf 128105521160357)) (node (lf 1744981) (lf 9371954912317672259668) (lf 1744981) (lf 1744981)) (node (lf 2072827) (lf 7231952430489609371686) (lf 2072827) (lf 2072827)) (lf 95668450951214)))) (node (node (node (node (lf 1204357) (lf 918833285130903604) (lf 1204357) (lf 1204357)) (node (lf 130303739076749) (lf 864785697729937452) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834291348) (lf 1107970729612066824) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9408965512754617893054) (lf 127557845844024) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 9887797112474035109892) (lf 1008918477656555596) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 93694038668630720082395158) (lf 7527136367765052981292) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14832804045) (lf 114360350629926) (lf 14832804045) (lf 14832804045)) (lf 3424565)) (node (node (lf 3691241495) (lf 6715389547731715719196) (lf 3691241495) (lf 3691241495)) (node (lf 8389107741) (lf 7527136372163099492404) (lf 8389107741) (lf 8389107741)) (node (lf 15906676901) (lf 936838891573641224) (lf 15906676901) (lf 15906676901)) (lf 3506557)) (node (node (lf 1368227) (lf 92369580523550) (lf 1368227) (lf 1368227)) (node (lf 1035945575395639430) (lf 7896125303430559924288) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980549813) (lf 129756868804628) (lf 16980549813) (lf 16980549813)) (lf 1144003926154002462))) (node (node (node (lf 2483101701) (lf 864791194952532022) (lf 2483101701) (lf 2483101701)) (node (lf 855780147877691534) (lf 1008905283852566580) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 135804116066455) (lf 127553751859214) (lf 135804116066455) (lf 135804116066455)) (node (lf 3318163) (lf 1108015263859523652) (lf 3318163) (lf 3318163))) (node (node (lf 43433863667727) (lf 963886874261880899) (lf 43433863667727) (lf 43433863667727)) (node (lf 9076653868811560468630) (lf 9298122878036193493036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8523603999) (lf 891820488761327684) (lf 8523603999) (lf 8523603999)) (lf 3342661)) (node (node (lf 3825393685) (lf 7527082315773431414812) (lf 3825393685) (lf 3825393685)) (node (lf 4228309023) (lf 1008905279020580916) (lf 4228309023) (lf 4228309023)) (node (lf 16577781927) (lf 129756868706312) (lf 16577781927) (lf 16577781927)) (lf 864780749122306076)) (node (node (lf 125905692565637) (lf 783713201815928862) (lf 125905692565637) (lf 125905692565637)) (node (lf 130305886871693) (lf 9298167925027583557696) (lf 130305886871693) (lf 130305886871693)) (node (lf 17114783975) (lf 972885281718435862) (lf 17114783975) (lf 17114783975)) (lf 123156577935456))) (node (node (node (lf 7231862348606289805445) (lf 1144014371850010678) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12282388627) (lf 123156577386568) (lf 12282388627) (lf 12282388627)) (node (lf 680011) (lf 138004279754772) (lf 680011) (lf 680011)) (node (lf 3260687) (lf 134154915807348) (lf 3260687) (lf 3260687))) (node (node (lf 1712269) (lf 1135030262339436640) (lf 1712269) (lf 1712269)) (node (lf 12953526441) (lf 9297978763947629002798) (lf 12953526441) (lf 12953526441)) (node (lf 843877) (lf 129755660902470) (lf 843877) (lf 843877)) (lf 3359063)) (node (node (lf 10478164998020038606868) (lf 864776895194464284) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 532537) (lf 7896071254737473241142) (lf 532537) (lf 532537)) (node (lf 130307497500845) (lf 118761215606798) (lf 130307497500845) (lf 130307497500845)) (lf 1134992876326379548)) (node (node (lf 100617059360903) (lf 8264961087021922041886) (lf 100617059360903) (lf 100617059360903)) (node (lf 1504253957890424846) (lf 9298122895628379537484) (lf 1504253957890424846) (lf 1504253957890424846)) (node (lf 16577667257) (lf 1062950678135504932) (lf 16577667257) (lf 16577667257)) (lf 1008900880973979692))) (node (node (node (lf 13355901063) (lf 1008911876090257472) (lf 13355901063) (lf 13355901063)) (node (lf 101716973625493) (lf 6641611587432091074604) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224371956932425629850) (lf 130852286808086) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178789) (lf 1108019664590389364) (lf 3178789) (lf 3178789))) (node (node (lf 99516339626131) (lf 711654508266242076) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564827) (lf 1008901980485697582) (lf 1564827) (lf 1564827)) (node (lf 1925315) (lf 15839461531) (lf 1925315) (lf 1925315)) (lf 3482023)) (node (node (lf 12819095695) (lf 1008892084881047580) (lf 12819095695) (lf 12819095695)) (node (lf 97926681115943859833552900) (lf 9371900852629469298742) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986913395) (lf 1062950677061763092) (lf 7986913395) (lf 7986913395)) (lf 89620801454110)) (node (node (lf 1044936279962468516) (lf 8265060166213724373022) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12544200348022960848916) (lf 698136016694919176) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2072701) (lf 127557308825638) (lf 2072701) (lf 2072701)) (lf 918829986596020270)))) (node (node (node (node (lf 1204359) (lf 954862087988478004) (lf 1204359) (lf 1204359)) (node (lf 1062952877763674252) (lf 810743601713020974) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12618104422856248672326) (lf 738675560435449868) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1040481) (lf 1108015263054217272) (lf 1040481) (lf 1040481))) (node (node (lf 13758472331) (lf 1135019264605519939) (lf 13758472331) (lf 13758472331)) (node (lf 93696104730988573316399126) (lf 8265006130714777223212) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14832738461) (lf 130853025046566) (lf 14832738461) (lf 14832738461)) (lf 3424567)) (node (node (lf 47830836371475) (lf 8264916049926136627228) (lf 47830836371475) (lf 47830836371475)) (node (lf 16980123837) (lf 8265006135112823734324) (lf 16980123837) (lf 16980123837)) (node (lf 1892455) (lf 972878683709046792) (lf 1892455) (lf 1892455)) (lf 3441023)) (node (node (lf 10773132750418740527108) (lf 1144006674933071902) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5302214667) (lf 954868679756595264) (lf 5302214667) (lf 5302214667)) (node (lf 139104664461525) (lf 1108015260638298132) (lf 139104664461525) (lf 139104664461525)) (lf 107213927809068))) (node (node (node (lf 4630683653) (lf 918834384642531382) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176664227982) (lf 918834390816620598) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076770979996205891734) (lf 138004682358798) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3383707) (lf 130855843971142) (lf 3383707) (lf 3383707))) (node (node (lf 10671480971) (lf 1135023665269669972) (lf 10671480971) (lf 10671480971)) (node (lf 4362543159) (lf 9372080991117006307372) (lf 4362543159) (lf 4362543159)) (node (lf 17114587351) (lf 127556503429188) (lf 17114587351) (lf 17114587351)) (lf 3375437)) (node (node (lf 153933104447496) (lf 8264952078723155656732) (lf 153933104447496) (lf 153933104447496)) (node (lf 8523341855) (lf 8265096207105371308084) (lf 8523341855) (lf 8523341855)) (node (lf 128108541542568) (lf 6051198665889813790732) (lf 128108541542568) (lf 128108541542568)) (lf 107212853280796)) (node (node (lf 8412526037914533249156) (lf 7084360459103108497438) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 130306960629957) (lf 1144030862041055304) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577781943) (lf 1044943975268007958) (lf 16577781943) (lf 16577781943)) (lf 139649252352126))) (node (node (node (lf 4764803079) (lf 107215269199936) (lf 4764803079) (lf 4764803079)) (node (lf 1482805) (lf 1135019267558703180) (lf 1482805) (lf 1482805)) (node (lf 1810635) (lf 1098963531162615828) (lf 1810635) (lf 1810635)) (node (lf 3375389) (lf 135255769612406) (lf 3375389) (lf 3375389))) (node (node (lf 12013707411) (lf 1144037459110920259) (lf 12013707411) (lf 12013707411)) (node (lf 516123) (lf 864786791201767470) (lf 516123) (lf 516123)) (node (lf 843843) (lf 1107994370387132486) (lf 843843) (lf 843843)) (lf 3539287)) (node (node (lf 12684861589) (lf 7896071240443822080028) (lf 12684861589) (lf 12684861589)) (node (lf 565315) (lf 918834384642572342) (lf 565315) (lf 565315)) (node (lf 1067481769849749676) (lf 1108015260235644942) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 1144021518205829148)) (node (node (lf 8486322021408760414342) (lf 7527136360068471586846) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1728595) (lf 1008923970718318670) (lf 1728595) (lf 1728595)) (node (lf 15638143161) (lf 118761215787044) (lf 15638143161) (lf 15638143161)) (lf 1144021519279570988))) (node (node (node (lf 4899020807) (lf 1135014321366990912) (lf 4899020807) (lf 4899020807)) (node (lf 6936804533563976614036) (lf 6715425585324827770924) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8389402717) (lf 882795697320525860) (lf 8389402717) (lf 8389402717)) (lf 3309861)) (node (node (lf 117108525670533) (lf 9297870667660967264284) (lf 117108525670533) (lf 117108525670533)) (node (lf 2056371) (lf 9371909855430677545006) (lf 2056371) (lf 2056371)) (node (lf 1597603) (lf 134155989114996) (lf 1597603) (lf 1597603)) (lf 3309941)) (node (node (lf 15100797085) (lf 9298113862040845713436) (lf 15100797085) (lf 15100797085)) (node (lf 1026932878448541828) (lf 9298167919530025418806) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577880243) (lf 7305793440084505690132) (lf 16577880243) (lf 16577880243)) (lf 107212987547678)) (node (node (lf 1044936279962452104) (lf 1008893184392675358) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 117112149942421) (lf 1130494775062216712) (lf 117112149942421) (lf 117112149942421)) (node (lf 1139548161054703836) (lf 7305793459875714990136) (lf 1139548161054703836) (lf 1139548161054703836)) (lf 1008913530592428078)))) (node (node (node (node (lf 1335435) (lf 1008905279020490804) (lf 1335435) (lf 1335435)) (node (lf 3154468903) (lf 954858789789138990) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038389123694614) (lf 114359612309516) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1024065) (lf 118761216049220) (lf 1024065) (lf 1024065))) (node (node (lf 11611119757) (lf 116561319460942) (lf 11611119757) (lf 11611119757)) (node (lf 135801968418967) (lf 963864884029227052) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510338127) (lf 114361558589496) (lf 6510338127) (lf 6510338127)) (lf 3211577)) (node (node (lf 118209782210711) (lf 783712101901647900) (lf 118209782210711) (lf 118209782210711)) (node (lf 12684992669) (lf 963869282075738164) (lf 12684992669) (lf 12684992669)) (node (lf 16040927463) (lf 1044942874816839688) (lf 16040927463) (lf 16040927463)) (lf 92369916755996)) (node (node (lf 99517413531813) (lf 774706002158518302) (lf 99517413531813) (lf 99517413531813)) (node (lf 1053954476615417994) (lf 1144019866924728384) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 2023543) (lf 6789149499130388987926) (lf 2023543) (lf 2023543)) (lf 107214464679988))) (node (node (node (lf 11074084997) (lf 963870386754863158) (lf 11074084997) (lf 11074084997)) (node (lf 532527) (lf 1144014372185554998) (lf 532527) (lf 532527)) (node (lf 14564384981) (lf 747682760227078164) (lf 14564384981) (lf 14564384981)) (node (lf 3293449) (lf 130856380842054) (lf 3293449) (lf 3293449))) (node (node (lf 11745353871) (lf 1144030862041055299) (lf 11745353871) (lf 11745353871)) (node (lf 101717107974313) (lf 7822230230848925761582) (lf 101717107974313) (lf 101717107974313)) (node (lf 1843297) (lf 138004682801220) (lf 1843297) (lf 1843297)) (lf 3359055)) (node (node (lf 253979) (lf 819740898920677404) (lf 253979) (lf 253979)) (node (lf 17114341567) (lf 9298122882434240004148) (lf 17114341567) (lf 17114341567)) (node (lf 16040943819) (lf 127557308612620) (lf 16040943819) (lf 16040943819)) (lf 954848888547205148)) (node (node (lf 10847144907794593103878) (lf 7896017198347805163550) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8707800064226900869260) (lf 1135030259721961544) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140204310323415) (lf 129756868821014) (lf 140204310323415) (lf 140204310323415)) (lf 819749701120606252))) (node (node (node (lf 9597689991) (lf 954868685058244672) (lf 9597689991) (lf 9597689991)) (node (lf 64325255864341) (lf 1008922876038611028) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827019) (lf 114359612391446) (lf 1827019) (lf 1827019)) (node (lf 3490077) (lf 15973810392) (lf 3490077) (lf 3490077))) (node (node (lf 7748434236364146507923) (lf 1144052856904466556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558540946620442) (lf 9298023799943902789678) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1990885) (lf 15570960539) (lf 1990885) (lf 1990885)) (lf 3473755)) (node (node (lf 10551816850382935736334) (lf 954848888547246108) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1614019) (lf 1135007169977581622) (lf 1614019) (lf 1614019)) (node (lf 140203773485231) (lf 936831195797438484) (lf 140203773485231) (lf 140203773485231)) (lf 783715955963707422)) (node (node (lf 101716168335497) (lf 8265006123018195828766) (lf 101716168335497) (lf 101716168335497)) (node (lf 14295916691) (lf 1144052852273938510) (lf 14295916691) (lf 14295916691)) (node (lf 135255501242552) (lf 1098992669294493732) (lf 135255501242552) (lf 135255501242552)) (lf 864786796906020910))) (node (node (node (lf 11342520453) (lf 116561319460936) (lf 11342520453) (lf 11342520453)) (node (lf 9002857884217955877012) (lf 7896017206044386557996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6241820701) (lf 127554355945508) (lf 6241820701) (lf 6241820701)) (lf 3260711)) (node (node (lf 954848892909928580) (lf 819747501627588636) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1548349) (lf 7084369478396991160372) (lf 1548349) (lf 1548349)) (node (lf 7852564517) (lf 15973843099) (lf 7852564517) (lf 7852564517)) (lf 3309943)) (node (node (lf 1581213) (lf 9298167905236374257692) (lf 1581213) (lf 1581213)) (node (lf 47834058006599) (lf 105558351347776) (lf 47834058006599) (lf 47834058006599)) (node (lf 13724936101522781798452) (lf 936857584076898324) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 963857187447791646)) (node (node (lf 11611234443) (lf 9371900839435329765406) (lf 11611234443) (lf 11611234443)) (node (lf 134705007206597) (lf 118757658787848) (lf 134705007206597) (lf 134705007206597)) (node (lf 9335178535360133824700) (lf 9076680890955053170744) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 1144009973803499566))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 98966985834548) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 9371954882630858309662) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834406036) (lf 130852286693384) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1148555360443678910) (lf 118761215950904) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 7453250302387237781643) (lf 954875282128011340) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 65424767508503) (lf 7822239236948668891180) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101305037) (lf 1130511269750145062) (lf 15101305037) (lf 15101305037)) (lf 3309873)) (node (node (lf 1237015) (lf 1144006674798854172) (lf 1237015) (lf 1237015)) (node (lf 4094074909) (lf 9297978767246163886132) (lf 4094074909) (lf 4094074909)) (node (lf 15638241445) (lf 972858892499451912) (lf 15638241445) (lf 15638241445)) (lf 3391869)) (node (node (lf 303139) (lf 810740302507048990) (lf 303139) (lf 303139)) (node (lf 117661100425350) (lf 1144019866924679232) (lf 117661100425350) (lf 117661100425350)) (node (lf 139104664576213) (lf 129756331933716) (lf 139104664576213) (lf 139104664576213)) (lf 1134996726899245086))) (node (node (node (lf 1089541) (lf 1144013272338382900) (lf 1089541) (lf 1089541)) (node (lf 131403384971431) (lf 864790095776448564) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804116164807) (lf 747682759824424974) (lf 135804116164807) (lf 135804116164807)) (node (lf 3219847) (lf 127557845942340) (lf 3219847) (lf 3219847))) (node (node (lf 112711552835717) (lf 138551552344142) (lf 112711552835717) (lf 112711552835717)) (node (lf 9076653869361651925142) (lf 8265096202707324796972) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6376054815) (lf 138004682702904) (lf 6376054815) (lf 6376054815)) (lf 3547567)) (node (node (lf 963870386419851398) (lf 6715425576528734748700) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362592311) (lf 8265060178308352278580) (lf 4362592311) (lf 4362592311)) (node (lf 16040911047) (lf 130855843463176) (lf 16040911047) (lf 16040911047)) (lf 810733699330375708)) (node (node (lf 125905424130181) (lf 9371720695450234617886) (lf 125905424130181) (lf 125905424130181)) (node (lf 1495245658989871116) (lf 8265105220901695832128) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 17114783987) (lf 1062950677195980822) (lf 17114783987) (lf 17114783987)) (lf 116559508168788))) (node (node (node (lf 11074183301) (lf 1135007172595253302) (lf 11074183301) (lf 11074183301)) (node (lf 12282405043) (lf 1135012670488936512) (lf 12282405043) (lf 12282405043)) (node (lf 761931) (lf 114359612375060) (lf 761931) (lf 761931)) (node (lf 3162383) (lf 15571026128) (lf 3162383) (lf 3162383))) (node (node (lf 1712271) (lf 1135024762163740739) (lf 1712271) (lf 1712271)) (node (lf 106115288703145) (lf 7084369475098456277038) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101305041) (lf 138003206422598) (lf 15101305041) (lf 15101305041)) (lf 3424597)) (node (node (lf 1286173) (lf 8264961085922410414108) (lf 1286173) (lf 1286173)) (node (lf 17114325167) (lf 864791188845625398) (lf 17114325167) (lf 17114325167)) (node (lf 130307900154029) (lf 972859992413749262) (lf 130307900154029) (lf 130307900154029)) (lf 1008892084880957468)) (node (node (lf 100616656707719) (lf 819741998432305182) (lf 100616656707719) (lf 100616656707719)) (node (lf 1504253957890457670) (lf 8265096220299510841420) (lf 1504253957890457670) (lf 1504253957890457670)) (node (lf 16577896633) (lf 1099009161029386262) (lf 16577896633) (lf 16577896633)) (lf 963864889196724268))) (node (node (node (lf 11208351879) (lf 963877535526600768) (lf 11208351879) (lf 11208351879)) (node (lf 93091568025198314593337364) (lf 1135030262674980960) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728667) (lf 127553416159254) (lf 1728667) (lf 1728667)) (node (lf 3473695) (lf 135255769677942) (lf 3473695) (lf 3473695))) (node (node (lf 5704491029) (lf 6715326497336932417564) (lf 5704491029) (lf 5704491029)) (node (lf 2056381) (lf 1144009971320029230) (lf 2056381) (lf 2056381)) (node (lf 1892547) (lf 16846274768) (lf 1892547) (lf 1892547)) (lf 3440993)) (node (node (lf 10671546511) (lf 7896125283639350624284) (lf 10671546511) (lf 10671546511)) (node (lf 46734412161093) (lf 1008906378532208694) (lf 46734412161093) (lf 46734412161093)) (node (lf 139654017663150) (lf 6789149498030877360148) (lf 139654017663150) (lf 139654017663150)) (lf 864780749256523806)) (node (node (lf 128104447385737) (lf 1134993975838048286) (lf 128104447385737) (lf 128104447385737)) (node (lf 64327135158341) (lf 9298167937122211463254) (lf 64327135158341) (lf 64327135158341)) (node (lf 2089211) (lf 7305793449980110340134) (lf 2089211) (lf 2089211)) (lf 95662344003630)))) (node (node (node (node (lf 1335429) (lf 918841538447507508) (lf 1335429) (lf 1335429)) (node (lf 846771849111306380) (lf 918828893258481708) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1761367) (lf 1130538755527983112) (lf 1761367) (lf 1761367)) (node (lf 1040509) (lf 129756869099576) (lf 1040509) (lf 1040509))) (node (node (lf 9887797121270128132100) (lf 1008918473160097859) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 93696104730989123407855638) (lf 864785691690139692) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353237) (lf 127554490163238) (lf 16980353237) (lf 16980353237)) (lf 3506485)) (node (node (lf 5838725143) (lf 7084324429206577840156) (lf 5838725143) (lf 5838725143)) (node (lf 12953559221) (lf 864790089736650804) (lf 12953559221) (lf 12953559221)) (node (lf 16443547845) (lf 972867688592605192) (lf 16443547845) (lf 16443547845)) (lf 3539325)) (node (node (lf 1400995) (lf 963862689837924382) (lf 1400995) (lf 1400995)) (node (lf 40136939708425) (lf 8265060184905422045248) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547861) (lf 130856380432404) (lf 16443547861) (lf 16443547861)) (lf 1144001175226966046))) (node (node (node (lf 4630585349) (lf 864791188510081078) (lf 4630585349) (lf 4630585349)) (node (lf 1071961176664260774) (lf 1135006073419169844) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798002144061571270) (lf 138004279705614) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3449251) (lf 118761216065606) (lf 3449251) (lf 3449251))) (node (node (lf 9961448981879698046982) (lf 1008922875703066708) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1515577) (lf 9371909854331165917228) (lf 1515577) (lf 1515577)) (node (lf 15101321431) (lf 114362363895876) (lf 15101321431) (lf 15101321431)) (lf 3162439)) (node (node (lf 3825393673) (lf 810733700068573212) (lf 3825393673) (lf 3825393673)) (node (lf 8523341879) (lf 1135006070466002996) (lf 8523341879) (lf 8523341879)) (node (lf 15503777959) (lf 130856380334088) (lf 15503777959) (lf 15503777959)) (lf 864776894858919964)) (node (node (lf 6641602578041397330052) (lf 8264925058224903012382) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 130306155323589) (lf 9371954901322555981888) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114783959) (lf 1071964473520586774) (lf 17114783959) (lf 17114783959)) (lf 123156577386563))) (node (node (node (lf 1105927) (lf 1144014369366499382) (lf 1105927) (lf 1105927)) (node (lf 16308953267) (lf 138549740404808) (lf 16308953267) (lf 16308953267)) (node (lf 104576584825608356753915930) (lf 129752775163924) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3408153) (lf 135254427435126) (lf 3408153) (lf 3408153))) (node (node (lf 1712265) (lf 1135030259721961539) (lf 1712265) (lf 1712265)) (node (lf 516157) (lf 9371765740242601426990) (lf 516157) (lf 516157)) (node (lf 942181) (lf 130855172530246) (lf 942181) (lf 942181)) (lf 3408215)) (node (node (lf 10478164998020038606860) (lf 7527136358968959959068) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575609) (lf 8265006136212335362102) (lf 12953575609) (lf 12953575609)) (node (lf 139104127393965) (lf 127557308629006) (lf 139104127393965) (lf 139104127393965)) (lf 1135014318951071772)) (node (node (lf 127005875364007) (lf 9297978755151535980574) (lf 127005875364007) (lf 127005875364007)) (node (lf 12322848423038629232654) (lf 9371909871923351961676) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16443580633) (lf 936856485638996004) (lf 16443580633) (lf 16443580633)) (lf 1008913530458210348))) (node (node (node (lf 13356032135) (lf 1008913531800387648) (lf 13356032135) (lf 13356032135)) (node (lf 134702591025317) (lf 783720897994670124) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810525) (lf 1107970730551590934) (lf 1810525) (lf 1810525)) (lf 3195173)) (node (node (lf 117108525670547) (lf 7822131141761518780444) (lf 117108525670547) (lf 117108525670547)) (node (lf 2056383) (lf 8265096203806836424750) (lf 2056383) (lf 2056383)) (node (lf 1925283) (lf 15839592603) (lf 1925283) (lf 1925283)) (lf 3178869)) (node (node (lf 8191210140077751713934) (lf 1134992876326469660) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111747289221) (lf 8265105215404137693238) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577896691) (lf 1071957876316504084) (lf 16577896691) (lf 16577896691)) (lf 918823944785068062)) (node (node (lf 1044928033423917192) (lf 9298077834343338311710) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12544308438262509879316) (lf 698140414741495816) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389566525) (lf 130855843708966) (lf 8389566525) (lf 8389566525)) (lf 954858789453594670)))) (node (node (node (node (lf 1335431) (lf 963869287243235380) (lf 1335431) (lf 1335431)) (node (lf 8707709974640019669132) (lf 819750800967778350) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12617996332616565440534) (lf 828747552983023628) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1040449) (lf 936857587298123844) (lf 1040449) (lf 1040449))) (node (node (lf 112711552835723) (lf 1144026466477916236) (lf 112711552835723) (lf 112711552835723)) (node (lf 101717107859607) (lf 9298023798844391161900) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980353181) (lf 882806692436803640) (lf 16980353181) (lf 16980353181)) (lf 3506487)) (node (node (lf 47832447049751) (lf 9297933718055750565916) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058221) (lf 9298023803242437673012) (lf 12685058221) (lf 12685058221)) (node (lf 7986798663) (lf 1044936277746974728) (lf 7986798663) (lf 7986798663)) (lf 3506559)) (node (node (lf 10773348923200854310916) (lf 6420241643651337650206) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15772262603) (lf 963875879145553984) (lf 15772262603) (lf 15772262603)) (node (lf 139104664461493) (lf 6789140491931134230550) (lf 139104664461493) (lf 139104664461493)) (lf 95668787241006))) (node (node (node (lf 4630814725) (lf 100066497511478) (lf 4630814725) (lf 4630814725)) (node (lf 8781505959233624260750) (lf 954863187835650102) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798002144061472918) (lf 698140415546802196) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178761) (lf 1098992671576195142) (lf 3178761) (lf 3178761))) (node (node (lf 11745222795) (lf 1135023662652096579) (lf 11745222795) (lf 11745222795)) (node (lf 4362543157) (lf 7084360467899201519662) (lf 4362543157) (lf 4362543157)) (node (lf 14967038111) (lf 138004280148036) (lf 14967038111) (lf 14967038111)) (lf 3391821)) (node (node (lf 153935386165268) (lf 9297969746852769595420) (lf 153935386165268) (lf 153935386165268)) (node (lf 12953575607) (lf 9298113875234985246772) (lf 12953575607) (lf 12953575607)) (node (lf 16040960235) (lf 972859992279531532) (lf 16040960235) (lf 16040960235)) (lf 918820090991370268)) (node (node (lf 8412526040113556504708) (lf 810734799177547806) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130305886822541) (lf 1008923970718318664) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577650871) (lf 118761215672342) (lf 16577650871) (lf 16577650871)) (lf 783720904101576748))) (node (node (node (lf 1543626759) (lf 918839882200670272) (lf 1543626759) (lf 1543626759)) (node (lf 64324987412517) (lf 123156577386574) (lf 64324987412517) (lf 64324987412517)) (node (lf 2056413) (lf 738675561106538518) (lf 2056413) (lf 2056413)) (node (lf 3391773) (lf 134156392202356) (lf 3391773) (lf 3391773))) (node (node (lf 14161191059) (lf 1144037463741677664) (lf 14161191059) (lf 14161191059)) (node (lf 1007679) (lf 7822284274044454305838) (lf 1007679) (lf 1007679)) (node (lf 942147) (lf 1130538759688732742) (lf 942147) (lf 942147)) (lf 3359067)) (node (node (lf 14832345237) (lf 8265006121918684200988) (lf 14832345237) (lf 14832345237)) (node (lf 581699) (lf 100060793208886) (lf 581699) (lf 581699)) (node (lf 1135037413930401964) (lf 6124994653782087483412) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 92369916772382)) (node (node (lf 8486322024707295297670) (lf 864777995108745246) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5839167571) (lf 1135024762163740750) (lf 5839167571) (lf 5839167571)) (node (lf 135256306680024) (lf 127557308809252) (lf 135256306680024) (lf 135256306680024)) (lf 810743601377476654))) (node (node (node (lf 4899020805) (lf 1144019869408149568) (lf 4899020805) (lf 4899020805)) (node (lf 9002857885867424759972) (lf 7084360466799689891884) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510321693) (lf 891802896575283236) (lf 6510321693) (lf 6510321693)) (lf 3162407)) (node (node (lf 117110136348821) (lf 9371657643955939688476) (lf 117110136348821) (lf 117110136348821)) (node (lf 1400987) (lf 9298167915131978907694) (lf 1400987) (lf 1400987)) (node (lf 8929278100447367282850) (lf 138005085749364) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162487)) (node (node (lf 1581215) (lf 9371900838335818137628) (lf 1581215) (lf 1581215)) (node (lf 1026937276495052932) (lf 9371954895824997842998) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9224480056519836713138) (lf 936856484565254164) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 954852741804097566)) (node (node (lf 3154485291) (lf 1144001175227056158) (lf 3154485291) (lf 3154485291)) (node (lf 134704738771141) (lf 828747552714588168) (lf 134704738771141) (lf 134704738771141)) (node (lf 1139548161054703804) (lf 936856486981173304) (lf 1139548161054703804) (lf 1139548161054703804)) (lf 1135002774548742190)))) (node (node (node (node (lf 1597579) (lf 1008913530995081268) (lf 1597579) (lf 1597579)) (node (lf 3154468879) (lf 963865989043896366) (lf 3154468879) (lf 3154468879)) (node (lf 135804250415315) (lf 118757658820620) (lf 135804250415315) (lf 135804250415315)) (node (lf 8389402689) (lf 127557309071428) (lf 8389402689) (lf 8389402689))) (node (node (lf 13758603405) (lf 117653516173379) (lf 13758603405) (lf 13758603405)) (node (lf 135802505322663) (lf 1135001672419442732) (lf 135802505322663) (lf 135802505322663)) (node (lf 8523620447) (lf 118759605100600) (lf 8523620447) (lf 8523620447)) (lf 3359035)) (node (node (lf 819742003734659206) (lf 7822203199355556839452) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16980091053) (lf 1008905279020531764) (lf 16980091053) (lf 16980091053)) (node (lf 16577798375) (lf 972886380290555912) (lf 16577798375) (lf 16577798375)) (lf 107213659275292)) (node (node (lf 95119098552453) (lf 7822194193255813709854) (lf 95119098552453) (lf 95119098552453)) (node (lf 1679437) (lf 7896161332227578953792) (lf 1679437) (lf 1679437)) (node (lf 69826975031351) (lf 1071947980845924374) (lf 69826975031351) (lf 69826975031351)) (lf 100066833752118))) (node (node (node (lf 13221568645) (lf 963877534855512118) (lf 13221568645) (lf 13221568645)) (node (lf 532525) (lf 105564391145536) (lf 532525) (lf 532525)) (node (lf 15101272279) (lf 1130494775867523092) (lf 15101272279) (lf 15101272279)) (node (lf 3326217) (lf 1098997069622706246) (lf 3326217) (lf 3326217))) (node (node (lf 783713206178758790) (lf 1144030866671910996) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12416639157) (lf 7896017207143898185774) (lf 12416639157) (lf 12416639157)) (node (lf 193520556818524) (lf 1107993270875504708) (lf 193520556818524) (lf 193520556818524)) (lf 3457359)) (node (node (lf 1286299) (lf 7527091322972686172188) (lf 1286299) (lf 1286299)) (node (lf 12819292335) (lf 9371909858729212428340) (lf 12819292335) (lf 12819292335)) (node (lf 16040943787) (lf 129756331868172) (lf 16040943787) (lf 16040943787)) (lf 954870333855924252)) (node (node (lf 10847144912192639614982) (lf 8264952079822667284510) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8707854109071898132620) (lf 1144037459110920264) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140204310192311) (lf 130856380448790) (lf 140204310192311) (lf 140204310192311)) (lf 864785697394393132))) (node (node (node (lf 10134560903) (lf 954868679756505152) (lf 10134560903) (lf 10134560903)) (node (lf 33538661720085) (lf 1135023665605214292) (lf 33538661720085) (lf 33538661720085)) (node (lf 2056415) (lf 118757658902550) (lf 2056415) (lf 2056415)) (node (lf 3522845) (lf 134155989614708) (lf 3522845) (lf 3522845))) (node (node (lf 1220629) (lf 756691609286066204) (lf 1220629) (lf 1220629)) (node (lf 1564861) (lf 9371810776238875213870) (lf 1564861) (lf 1564861)) (node (lf 1876163) (lf 16846225616) (lf 1876163) (lf 1876163)) (lf 3539291)) (node (node (lf 10551960965571011592206) (lf 1008892084880998428) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1630403) (lf 1144014369366540342) (lf 1630403) (lf 1630403)) (node (lf 140203773452463) (lf 972859992816402452) (lf 140203773452463) (lf 140203773452463)) (lf 810737553727979550)) (node (node (lf 128105521160359) (lf 9298023791147809767454) (lf 128105521160359) (lf 128105521160359)) (node (lf 16309215443) (lf 9298122900026426048596) (lf 16309215443) (lf 16309215443)) (node (lf 134155989614776) (lf 1107999868549251108) (lf 134155989614776) (lf 134155989614776)) (lf 864786790463569966))) (node (node (node (lf 92368171745412) (lf 117658683621448) (lf 92368171745412) (lf 92368171745412)) (node (lf 9002857885867424645268) (lf 8264952087519248678956) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8389369933) (lf 129753379201060) (lf 8389369933) (lf 8389369933)) (lf 3309863)) (node (node (lf 954862087519248530) (lf 864783497901375516) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4362575925) (lf 819754093060210740) (lf 4362575925) (lf 4362575925)) (node (lf 6778560549) (lf 134156257550452) (lf 6778560549) (lf 6778560549)) (lf 3342711)) (node (node (lf 1843357) (lf 9371954881531346681884) (lf 1843357) (lf 1843357)) (node (lf 47833655336967) (lf 954868679756546112) (lf 47833655336967) (lf 47833655336967)) (node (lf 13724904574675183108148) (lf 972886381095862292) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 963877533244899358)) (node (node (lf 15772000427) (lf 8265105202209998159902) (lf 15772000427) (lf 15772000427)) (node (lf 121510330671253) (lf 138003205914632) (lf 121510330671253) (lf 121510330671253)) (node (lf 2089087) (lf 936857586492817464) (lf 2089087) (lf 2089087)) (lf 819754099167117364))))) (node (node (node (node (node (lf 1106053) (lf 107214463893556) (lf 1106053) (lf 1106053)) (node (lf 3020251173) (lf 9372080983420424912926) (lf 3020251173) (lf 3020251173)) (node (lf 9002984002601856041108) (lf 138004682309640) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1148555360443547838) (lf 127557308973112) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1155085) (lf 954875276826345539) (lf 1155085) (lf 1155085)) (node (lf 30239992635415) (lf 8264961094718503436332) (lf 30239992635415) (lf 30239992635415)) (node (lf 16980386013) (lf 891803996086911014) (lf 16980386013) (lf 16980386013)) (lf 3375413)) (node (node (lf 2080563219) (lf 6420241642551826022428) (lf 2080563219) (lf 2080563219)) (node (lf 8389107765) (lf 9371765743541136310324) (lf 8389107765) (lf 8389107765)) (node (lf 16443613413) (lf 936831194992132104) (lf 16443613413) (lf 16443613413)) (lf 3416479)) (node (node (lf 319523) (lf 819747501761806366) (lf 319523) (lf 319523)) (node (lf 126457193447558) (lf 918839882334961728) (lf 126457193447558) (lf 126457193447558)) (node (lf 16980549861) (lf 1098992668220751892) (lf 16980549861) (lf 16980549861)) (lf 1134993975838007326))) (node (node (node (lf 872488965) (lf 1144013269854871604) (lf 872488965) (lf 872488965)) (node (lf 131404458746023) (lf 954862088324022324) (lf 131404458746023) (lf 131404458746023)) (node (lf 135804653068487) (lf 891797947900542990) (lf 135804653068487) (lf 135804653068487)) (node (lf 3227907) (lf 129756869197892) (lf 3227907) (lf 3227907))) (node (node (lf 7527046286980775231620) (lf 139651063988302) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9076626847213796245654) (lf 9371900847131911159852) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8523604047) (lf 1098979474550980664) (lf 8523604047) (lf 8523604047)) (lf 3195205)) (node (node (lf 7896026205551422750854) (lf 7084360458003596869660) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362592287) (lf 9298077846437966217268) (lf 4362592287) (lf 4362592287)) (node (lf 16040911015) (lf 1098992667415445512) (lf 16040911015) (lf 16040911015)) (lf 819744752848519196)) (node (node (lf 99517413499013) (lf 6641611579735509680158) (lf 99517413499013) (lf 99517413499013)) (node (lf 130306155323595) (lf 9298122889031309770816) (lf 130306155323595) (lf 130306155323595)) (node (lf 16577880279) (lf 1071957876450721814) (lf 16577880279) (lf 16577880279)) (lf 117659019796566))) (node (node (node (lf 13221666949) (lf 1135007169977540662) (lf 13221666949) (lf 13221666949)) (node (lf 12148170899) (lf 1144019869743693888) (lf 12148170899) (lf 12148170899)) (node (lf 778323) (lf 118757658886164) (lf 778323) (lf 778323)) (node (lf 3211535) (lf 15839461584) (lf 3211535) (lf 3211535))) (node (node (lf 1155209) (lf 1135024766928781398) (lf 1155209) (lf 1155209)) (node (lf 12953526453) (lf 819750794525327406) (lf 12953526453) (lf 12953526453)) (node (lf 15101272273) (lf 127556637646918) (lf 15101272273) (lf 15101272273)) (lf 3473749)) (node (node (lf 10478020865789331144716) (lf 9297978754052024352796) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 17114325151) (lf 7527136373262611120182) (lf 17114325151) (lf 17114325151)) (node (lf 139104127590605) (lf 1071939184215900174) (lf 139104127590605) (lf 139104127590605)) (lf 1008913529384468508)) (node (node (lf 127005875314855) (lf 7527091324072197799966) (lf 127005875314855) (lf 127005875314855)) (node (lf 12322848423038629232654) (lf 9371900864724097204300) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16577798361) (lf 936839992964333604) (lf 16577798361) (lf 16577798361)) (lf 963864884029186092))) (node (node (node (lf 13355835527) (lf 1008911876090232867) (lf 13355835527) (lf 13355835527)) (node (lf 93091568007182266614972436) (lf 1144037461929738336) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 2056395) (lf 138004279771158) (lf 2056395) (lf 2056395)) (node (lf 3490079) (lf 15973843176) (lf 3490079) (lf 3490079))) (node (node (lf 5704687637) (lf 7084261378811794538524) (lf 5704687637) (lf 5704687637)) (node (lf 1564851) (lf 8265060175009817395246) (lf 1564851) (lf 1564851)) (node (lf 1892515) (lf 15571026075) (lf 1892515) (lf 1892515)) (lf 3514795)) (node (node (lf 12819095703) (lf 8265060165114212745244) (lf 12819095703) (lf 12819095703)) (node (lf 97926681079912863791333380) (lf 1144014369366589494) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 139654017630382) (lf 936849887495389204) (lf 139654017630382) (lf 139654017630382)) (lf 864777994370547742)) (node (node (lf 128105521160329) (lf 918821190637289502) (lf 128105521160329) (lf 128105521160329)) (node (lf 64327135043605) (lf 9372081014206750490710) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056435) (lf 1044943976341749798) (lf 2056435) (lf 2056435)) (lf 107214061240366)))) (node (node (node (node (lf 1597573) (lf 98966985883700) (lf 1597573) (lf 1597573)) (node (lf 1062952877763674276) (lf 954857690277511212) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 65426781003847) (lf 698139315498287116) (lf 65426781003847) (lf 65426781003847)) (node (lf 8523849825) (lf 130856380727352) (lf 8523849825) (lf 8523849825))) (node (node (lf 9887797121271134789636) (lf 1008918479804039244) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 93696104703966975552176150) (lf 7822284272944942678060) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14832803997) (lf 138004279902246) (lf 14832803997) (lf 14832803997)) (lf 3359031)) (node (node (lf 5838921751) (lf 774704902646890524) (lf 5838921751) (lf 5838921751)) (node (lf 12953559213) (lf 7822284277342989189172) (lf 12953559213) (lf 12953559213)) (node (lf 16443547813) (lf 7231952413996934955016) (lf 16443547813) (lf 16443547813)) (lf 3359103)) (node (node (lf 1466531) (lf 1008898686111711262) (lf 1466531) (lf 1466531)) (node (lf 1663051) (lf 9298077853035035983936) (lf 1663051) (lf 1663051)) (node (lf 16443547829) (lf 1098997066267262996) (lf 16443547829) (lf 16443547829)) (lf 1144021518340046878))) (node (node (node (lf 2483134469) (lf 878307492667850806) (lf 2483134469) (lf 2483134469)) (node (lf 1071952929991475342) (lf 1144013272673927220) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8191327264458147414166) (lf 129752775114766) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3482023) (lf 127557309087814) (lf 3482023) (lf 3482023))) (node (node (lf 9961593105863866925062) (lf 1008922871206674499) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 35737953558581) (lf 9298167914032467279916) (lf 35737953558581) (lf 35737953558581)) (node (lf 17114603743) (lf 118760410406980) (lf 17114603743) (lf 17114603743)) (lf 3293511)) (node (node (lf 3825377289) (lf 7822230220953321111580) (lf 3825377289) (lf 3825377289)) (node (lf 4228243487) (lf 1144013269854961716) (lf 4228243487) (lf 4228243487)) (node (lf 15638257833) (lf 1098997065461956616) (lf 15638257833) (lf 15638257833)) (lf 878307490923020316)) (node (node (lf 8412526040113757855906) (lf 9371729702649489375262) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 114912724033677) (lf 9372081002112122585152) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114783927) (lf 936857584211116054) (lf 17114783927) (lf 17114783927)) (lf 123158389915744))) (node (node (node (lf 1006706695) (lf 1144021519950659638) (lf 1006706695) (lf 1006706695)) (node (lf 16308920467) (lf 139649252048968) (lf 16308920467) (lf 16308920467)) (node (lf 1827037) (lf 130852286791700) (lf 1827037) (lf 1827037)) (node (lf 3424537) (lf 15839592656) (lf 3424537) (lf 3424537))) (node (node (lf 114358739894408) (lf 1135030264486920288) (lf 114358739894408) (lf 114358739894408)) (node (lf 1007677) (lf 864786790799114286) (lf 1007677) (lf 1007677)) (node (lf 827459) (lf 138004682817606) (lf 827459) (lf 827459)) (lf 3424599)) (node (node (lf 85837127663780156267462668) (lf 864776895597117468) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559225) (lf 9298023804341949300790) (lf 12953559225) (lf 12953559225)) (node (lf 1135037413930598604) (lf 130855843512334) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 1144003926019784732)) (node (node (lf 8486322024707362447522) (lf 9371765731446508404766) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15101206733) (lf 9371954907919625748556) (lf 15101206733) (lf 15101206733)) (node (lf 16443580601) (lf 936857585150640164) (lf 16443580601) (lf 16443580601)) (lf 1135001675037114412))) (node (node (node (lf 7305658333200028598407) (lf 1135012670153392192) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702859460757) (lf 8264925065921484406828) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510321749) (lf 747687708499165220) (lf 6510321749) (lf 6510321749)) (lf 3227941)) (node (node (lf 117110136283283) (lf 7895918118056491204636) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466539) (lf 8265105211006091182126) (lf 1466539) (lf 1466539)) (node (lf 1990851) (lf 15973810331) (lf 1990851) (lf 1990851)) (lf 3195253)) (node (node (lf 1302685) (lf 7896161312436369653788) (lf 1302685) (lf 1302685)) (node (lf 1026937276964839618) (lf 9298122883533751631926) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16443662547) (lf 9002839851673342902292) (lf 16443662547) (lf 16443662547)) (lf 918821190502998046)) (node (node (lf 8560118005452542083208) (lf 9371864810638310735902) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 102762974726246480931749908) (lf 738675560167014408) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 14020088513050675216444) (lf 130856380579878) (lf 14020088513050675216444) (lf 14020088513050675216444)) (lf 1008901984982138926)))) (node (node (node (node (lf 1597575) (lf 963869282075697204) (lf 1597575) (lf 1597575)) (node (lf 1062952877763625100) (lf 864786797241565230) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12618104422856248672278) (lf 882790748511567884) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8523620417) (lf 972886384317087812) (lf 8523620417) (lf 8523620417))) (node (node (lf 11610988677) (lf 1144026463994478659) (lf 11610988677) (lf 11610988677)) (node (lf 100617327796375) (lf 9371810775139363586092) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 891813891691561016) (lf 1826911) (lf 1826911)) (lf 3522871)) (node (node (lf 118208171532435) (lf 9371720694350722990108) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685058205) (lf 9371810779537410097204) (lf 12685058205) (lf 12685058205)) (node (lf 7986798631) (lf 936856483759947784) (lf 7986798631) (lf 7986798631)) (lf 734173611149213724)) (node (node (lf 10773348927598900822020) (lf 6641602572536254922782) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13758980235) (lf 1008911876090347584) (lf 13758980235) (lf 13758980235)) (node (lf 139104664330421) (lf 936838892513165334) (lf 139104664330421) (lf 139104664330421)) (lf 107214062026798))) (node (node (node (lf 9463472261) (lf 100060793167926) (lf 9463472261) (lf 9463472261)) (node (lf 4362461229) (lf 963870387090407478) (lf 4362461229) (lf 4362461229)) (node (lf 9076798001593970114710) (lf 675621316220600340) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211529) (lf 127557845958726) (lf 3211529) (lf 3211529))) (node (node (lf 10671480967) (lf 1135023667417153620) (lf 10671480967) (lf 10671480967)) (node (lf 1405158271937331252) (lf 810743595270570030) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 17114587295) (lf 129755526684740) (lf 17114587295) (lf 17114587295)) (lf 3440973)) (node (node (lf 153935386148872) (lf 9371756723147742019612) (lf 153935386148872) (lf 153935386148872)) (node (lf 12953575599) (lf 9371900851529957670964) (lf 12953575599) (lf 12953575599)) (node (lf 15906726091) (lf 1062950676524892172) (lf 15906726091) (lf 15906726091)) (lf 85767142006812)) (node (node (lf 1368103) (lf 7527082316872943042590) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898132676) (lf 1135024762163740744) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140204310421719) (lf 127557308694550) (lf 140204310421719) (lf 140204310421719)) (lf 810742501865848876))) (node (node (node (lf 2617368583) (lf 918841539252813888) (lf 2617368583) (lf 2617368583)) (node (lf 31339638464533) (lf 138549740404814) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810587) (lf 828747553654112278) (lf 1810587) (lf 1810587)) (node (lf 3440925) (lf 135255903830134) (lf 3440925) (lf 3440925))) (node (node (lf 12013723795) (lf 1144052854756982908) (lf 12013723795) (lf 12013723795)) (node (lf 417835) (lf 7896071250339426730030) (lf 417835) (lf 417835)) (node (lf 1892581) (lf 14497218715) (lf 1892581) (lf 1892581)) (lf 3391835)) (node (node (lf 8117414155484147122316) (lf 9298023790048298139676) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 614467) (lf 963870381587365942) (lf 614467) (lf 614467)) (node (lf 9298226494919463764140) (lf 6789077440436839301140) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 107213659291678)) (node (node (lf 92919941079177) (lf 7822284265248361283614) (lf 92919941079177) (lf 92919941079177)) (node (lf 14430150867) (lf 1135030259721961550) (lf 14430150867) (lf 14430150867)) (node (lf 135256306679992) (lf 129756332064804) (lf 135256306679992) (lf 135256306679992)) (lf 810743594935025710))) (node (node (node (lf 1188989884648439812) (lf 1144019866924638272) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 9002857885867424759956) (lf 810742495758942252) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6241820749) (lf 1130512369127571492) (lf 6241820749) (lf 6241820749)) (lf 3211559)) (node (node (lf 117110136283269) (lf 783718704608559132) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056363) (lf 9371954891426951331886) (lf 2056363) (lf 2056363)) (node (lf 1876069) (lf 135255500742774) (lf 1876069) (lf 1876069)) (lf 3252619)) (node (node (lf 1843359) (lf 9298122869240100470812) (lf 1843359) (lf 1843359)) (node (lf 8412670172895966150788) (lf 9372080996614564446262) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2007157) (lf 972885281584218132) (lf 2007157) (lf 2007157)) (lf 954849988058832926)) (node (node (lf 3154468875) (lf 8265096195010743402526) (lf 3154468875) (lf 3154468875)) (node (lf 119311307415701) (lf 1130512367248523272) (lf 119311307415701) (lf 119311307415701)) (node (lf 1139548161054572732) (lf 972885284000137272) (lf 1139548161054572732) (lf 1139548161054572732)) (lf 1135002771931029550)))) (node (node (node (node (lf 1335443) (lf 1135006073083625524) (lf 1335443) (lf 1335443)) (node (lf 4228243495) (lf 1008901985317683246) (lf 4228243495) (lf 4228243495)) (node (lf 135804250415303) (lf 127553751842828) (lf 135804250415303) (lf 135804250415303)) (node (lf 794689) (lf 129756332326980) (lf 794689) (lf 794689))) (node (node (lf 13758734477) (lf 123151745400899) (lf 13758734477) (lf 13758734477)) (node (lf 135801968320663) (lf 1144008871808401452) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510338079) (lf 138004280049720) (lf 6510338079) (lf 6510338079)) (lf 3391803)) (node (node (lf 963857191810515078) (lf 8264925057125391384604) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16980091037) (lf 1135006070465953844) (lf 16980091037) (lf 16980091037)) (node (lf 15638257863) (lf 118761215557640) (lf 15638257863) (lf 15638257863)) (lf 774708756574732316)) (node (node (lf 125905692598437) (lf 7895981169550786134046) (lf 125905692598437) (lf 125905692598437)) (node (lf 42336231399437) (lf 8265096213702441074752) (lf 42336231399437) (lf 42336231399437)) (node (lf 13798732086116386390102) (lf 936849887629606934) (lf 13798732086116386390102) (lf 13798732086116386390102)) (lf 107214598897718))) (node (node (node (lf 10000375941) (lf 1008906383028650038) (lf 10000375941) (lf 10000375941)) (node (lf 167130062766124) (lf 954868685393788992) (lf 167130062766124) (lf 167130062766124)) (node (lf 15101272277) (lf 828747553519894548) (lf 15101272277) (lf 15101272277)) (node (lf 3178765) (lf 129757942956102) (lf 3178765) (lf 3178765))) (node (node (lf 1171597) (lf 1008923970718318659) (lf 1171597) (lf 1171597)) (node (lf 106115288719529) (lf 8264952088618760306734) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101321433) (lf 1130538759554515012) (lf 15101321433) (lf 15101321433)) (lf 3539279)) (node (node (lf 1302683) (lf 819740899323330588) (lf 1302683) (lf 1302683)) (node (lf 12819292319) (lf 9298167918430513791028) (lf 12819292319) (lf 12819292319)) (node (lf 9224444023324234301610) (lf 129756868739084) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 963859940924637212)) (node (node (lf 88859811120685952352403462) (lf 9297969747952281223198) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854107422429315212) (lf 1144052852273938504) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9372058511608756486326) (lf 130857454190614) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 94568939323436))) (node (node (node (lf 11208302727) (lf 954870336271843392) (lf 11208302727) (lf 11208302727)) (node (lf 64324987297813) (lf 1008923975550238806) (lf 64324987297813) (lf 64324987297813)) (node (lf 1826971) (lf 118757323137046) (lf 1826971) (lf 1826971)) (node (lf 3359007) (lf 135255501242486) (lf 3359007) (lf 3359007))) (node (node (lf 1946329107) (lf 6346391615862070296604) (lf 1946329107) (lf 1946329107)) (node (lf 1548467) (lf 918829986596061230) (lf 1548467) (lf 1548467)) (node (lf 1876131) (lf 15839395995) (lf 1876131) (lf 1876131)) (lf 3318163)) (node (node (lf 10551960982613777399830) (lf 1134992876326420508) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1663171) (lf 7896125297933001785398) (lf 1663171) (lf 1663171)) (node (lf 139654017663206) (lf 9002686729286012026900) (lf 139654017663206) (lf 139654017663206)) (lf 810734798842003486)) (node (node (lf 128104447402121) (lf 9371810767442782191646) (lf 128104447402121) (lf 128104447402121)) (node (lf 14430134419) (lf 9371909876321398472788) (lf 14430134419) (lf 14430134419)) (node (lf 1024123) (lf 129756868935716) (lf 1024123) (lf 1024123)) (lf 878307492130979886))) (node (node (node (lf 1006739467) (lf 123158389325896) (lf 1006739467) (lf 1006739467)) (node (lf 1499191) (lf 9297969755648862617644) (lf 1499191) (lf 1499191)) (node (lf 6241755165) (lf 130852890828836) (lf 6241755165) (lf 6241755165)) (lf 3326247)) (node (node (lf 954862087049461892) (lf 954855490448949276) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362575917) (lf 7822239241346715402292) (lf 4362575917) (lf 4362575917)) (node (lf 15906709733) (lf 134156391768180) (lf 15906709733) (lf 15906709733)) (lf 3449251)) (node (node (lf 15101075613) (lf 9372080982320913285148) (lf 15101075613) (lf 15101075613)) (node (lf 98531217821732469624815622) (lf 963875879145504832) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 112434676543674628493180980) (lf 1062958373643272212) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 1008895937332641822)) (node (node (lf 11745452171) (lf 9298122870339612098590) (lf 11745452171) (lf 11745452171)) (node (lf 134704470204565) (lf 127553751810056) (lf 134704470204565) (lf 134704470204565)) (node (lf 14093884496544902398014) (lf 972886383511781432) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 819754092724666420))))) (node (node (node (node (node (lf 1138821) (lf 918833290969448500) (lf 1138821) (lf 1138821)) (node (lf 3020201997) (lf 783720904437121068) (lf 3020201997) (lf 3020201997)) (node (lf 9003002017000365523092) (lf 1098963530357309448) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1148555359906676926) (lf 1098992670636671032) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 42334217805837) (lf 963882476215304259) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424633159703) (lf 864785691287486508) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101304989) (lf 1130512369261789222) (lf 15101304989) (lf 15101304989)) (lf 3391797)) (node (node (lf 3691175955) (lf 6641602571436743295004) (lf 3691175955) (lf 3691175955)) (node (lf 4094009373) (lf 864790089333997620) (lf 4094009373) (lf 4094009373)) (node (lf 15906676933) (lf 972859992011096072) (lf 15906676933) (lf 15906676933)) (lf 3441021)) (node (node (lf 1351843) (lf 864783498035593246) (lf 1351843) (lf 1351843)) (node (lf 1035945575395639430) (lf 7822338327135587500096) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980549845) (lf 127557845549076) (lf 16980549845) (lf 16980549845)) (lf 1135014319085289502))) (node (node (node (lf 1409359877) (lf 1144021519816441908) (lf 1409359877) (lf 1409359877)) (node (lf 131403384938639) (lf 963869287578779700) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609976533143) (lf 114359612325902) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293443) (lf 130856380825668) (lf 3293443) (lf 3293443))) (node (node (lf 1171471) (lf 963886879429279828) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651826838) (lf 8265105209906579554348) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6375989279) (lf 1107986673805738040) (lf 6375989279) (lf 6375989279)) (lf 3293509)) (node (node (lf 1543675913) (lf 810733699665920028) (lf 1543675913) (lf 1543675913)) (node (lf 4228309039) (lf 9371864822732938641460) (lf 4228309039) (lf 4228309039)) (node (lf 16577781959) (lf 127557845450760) (lf 16577781959) (lf 16577781959)) (lf 819740898585133084)) (node (node (lf 125906229502117) (lf 7084333437505344225310) (lf 125906229502117) (lf 125906229502117)) (node (lf 130305886871749) (lf 9371909865326282195008) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577880247) (lf 936856484699471894) (lf 16577880247) (lf 16577880247)) (lf 117660831776854))) (node (node (node (lf 13221798021) (lf 1135014320695902262) (lf 13221798021) (lf 13221798021)) (node (lf 16308936883) (lf 117659019165768) (lf 16308936883) (lf 16308936883)) (node (lf 1007711) (lf 127553751908372) (lf 1007711) (lf 1007711)) (node (lf 3244303) (lf 15973679312) (lf 3244303) (lf 3244303))) (node (node (lf 14026907785) (lf 1144031961552699459) (lf 14026907785) (lf 14026907785)) (node (lf 12416622761) (lf 8264961095818015064110) (lf 12416622761) (lf 12416622761)) (node (lf 1013431976714764496) (lf 138004280164422) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3539285)) (node (node (lf 10478164980977407000588) (lf 9371765730346996776988) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1581121) (lf 864791189248278582) (lf 1581121) (lf 1581121)) (node (lf 139104127590573) (lf 936838891976294414) (lf 139104127590573) (lf 139104127590573)) (lf 1134996726765027356)) (node (node (lf 127004935774343) (lf 7822239229252087496734) (lf 127004935774343) (lf 127004935774343)) (node (lf 1504253957890457614) (lf 8265105227498765598796) (lf 1504253957890457614) (lf 1504253957890457614)) (node (lf 16577798329) (lf 936849888569131044) (lf 16577798329) (lf 16577798329)) (lf 1008900885470511148))) (node (node (node (lf 11208417415) (lf 1008911880586788928) (lf 11208417415) (lf 11208417415)) (node (lf 134702322573461) (lf 1144052855092527228) (lf 134702322573461) (lf 134702322573461)) (node (lf 1663131) (lf 129752775180310) (lf 1663131) (lf 1663131)) (node (lf 3522847) (lf 135255769809014) (lf 3522847) (lf 3522847))) (node (node (lf 46732801187861) (lf 7526983236581629083676) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564843) (lf 9371864819434403758126) (lf 1564843) (lf 1564843)) (node (lf 1990891) (lf 16846225624) (lf 1990891) (lf 1990891)) (lf 3285391)) (node (node (lf 14966579351) (lf 9298077833243826683932) (lf 14966579351) (lf 14966579351)) (node (lf 97926681115941660810297348) (lf 7896161326730020814902) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1144045712696983726) (lf 972878684514353172) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 878307491057238046)) (node (node (lf 828755251310133384) (lf 7896125284738862252062) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12544308438262509879364) (lf 9372081019704308629600) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2056427) (lf 118761215803430) (lf 2056427) (lf 2056427)) (lf 918829992434565166)))) (node (node (node (node (lf 1138823) (lf 107214463942708) (lf 1138823) (lf 1138823)) (node (lf 1062944631225090188) (lf 1008900885806055468) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 65426780905495) (lf 666609718919331852) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523849793) (lf 129757942841400) (lf 8523849793) (lf 8523849793))) (node (node (lf 11610988683) (lf 1135019267223158860) (lf 11610988683) (lf 11610988683)) (node (lf 93696104730989123407757334) (lf 7896071249239915102252) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980353229) (lf 129753513418790) (lf 16980353229) (lf 16980353229)) (lf 3408183)) (node (node (lf 30238650327059) (lf 7895981168451274506268) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953559197) (lf 7896071253637961613364) (lf 12953559197) (lf 12953559197)) (node (lf 15369543845) (lf 936849886690082824) (lf 15369543845) (lf 15369543845)) (lf 3383707)) (node (node (lf 1351717) (lf 1134999475678314526) (lf 1351717) (lf 1351717)) (node (lf 5302231115) (lf 9371864829330008408128) (lf 5302231115) (lf 5302231115)) (node (lf 16443416757) (lf 1099008061383540756) (lf 16443416757) (lf 16443416757)) (lf 94569275613228))) (node (node (node (lf 4630618117) (lf 918834390481076278) (lf 4630618117) (lf 4630618117)) (node (lf 1071961176664260750) (lf 864791195288076342) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798002144061571222) (lf 130852286742542) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3514795) (lf 129756332343366) (lf 3514795) (lf 3514795))) (node (node (lf 9961593105864873598982) (lf 1008922877850550356) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 3825655861) (lf 9371954890327439704108) (lf 3825655861) (lf 3825655861)) (node (lf 15101321375) (lf 138003206406212) (lf 15101321375) (lf 15101321375)) (lf 3342663)) (node (node (lf 1261038683465875464) (lf 7896017197248293535772) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 8523341871) (lf 7896161325630509187124) (lf 8523341871) (lf 8523341871)) (node (lf 15638241449) (lf 1108015259832991752) (lf 15638241449) (lf 15638241449)) (lf 89620667236380)) (node (node (lf 8412490009117514285188) (lf 6715425577628246376478) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 130306155323533) (lf 1008922871206674504) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577781975) (lf 972886381230080022) (lf 16577781975) (lf 16577781975)) (lf 138549740724348))) (node (node (node (lf 2617319431) (lf 105564055601216) (lf 2617319431) (lf 2617319431)) (node (lf 8929043885775664726162) (lf 1008918477992099916) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1810643) (lf 138004682407956) (lf 1810643) (lf 1810643)) (node (lf 3490073) (lf 135255501176950) (lf 3490073) (lf 3490073))) (node (node (lf 10134659219) (lf 1144037461594194016) (lf 10134659219) (lf 10134659219)) (node (lf 516147) (lf 7527136368864564609070) (lf 516147) (lf 516147)) (node (lf 827427) (lf 1130537660177088582) (lf 827427) (lf 827427)) (lf 3473751)) (node (node (lf 10537312397) (lf 7822284264148849655836) (lf 10537312397) (lf 10537312397)) (node (lf 106115624304824) (lf 9371810780636921724982) (lf 106115624304824) (lf 106115624304824)) (node (lf 1135037413930598572) (lf 130856380383246) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 1144000075715338268)) (node (node (lf 8486285992611741450374) (lf 864777994706092062) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15034097868) (lf 9372081008709192351820) (lf 15034097868) (lf 15034097868)) (node (lf 16443449529) (lf 972886382169604132) (lf 16443449529) (lf 16443449529)) (lf 1144008874291871788))) (node (node (node (lf 1122313) (lf 1135012667535679552) (lf 1122313) (lf 1122313)) (node (lf 134702322458773) (lf 9297942734051098345516) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510321741) (lf 828752501791981604) (lf 6510321741) (lf 6510321741)) (lf 3260709)) (node (node (lf 99516339626117) (lf 8264852999531353325596) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466523) (lf 9298122879135705120814) (lf 1466523) (lf 1466523)) (node (lf 1990819) (lf 16846274792) (lf 1990819) (lf 1990819)) (lf 3277173)) (node (node (lf 12953313437) (lf 8265096193911231774748) (lf 12953313437) (lf 12953313437)) (node (lf 954875284410613892) (lf 9371909859828724056118) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16443662515) (lf 9076626827968315326484) (lf 16443662515) (lf 16443662515)) (lf 86866653634590)) (node (node (lf 1044936279962468488) (lf 963857187447881758) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 134704470319301) (lf 747682759421771784) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664527037) (lf 1108015261846257702) (lf 139104664527037) (lf 139104664527037)) (lf 1008901980485607470)))) (node (node (node (node (lf 1204363) (lf 1008905283517022260) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 95668786495534) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248573974) (lf 891797947766325260) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1024097) (lf 9076689904751377694788) (lf 1024097) (lf 1024097))) (node (node (lf 13758472325) (lf 1144026468625399884) (lf 13758472325) (lf 13758472325)) (node (lf 135801968418983) (lf 918828887084433452) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510338135) (lf 1130512370469748792) (lf 6510338135) (lf 6510338135)) (lf 3178809)) (node (node (lf 118208171532423) (lf 7084333436405832597532) (lf 118208171532423) (lf 118208171532423)) (node (lf 16980091061) (lf 954862082686779444) (lf 16980091061) (lf 16980091061)) (node (lf 6912794663) (lf 972885280778911752) (lf 6912794663) (lf 6912794663)) (lf 711654507528044572)) (node (node (lf 88255274414894044026257412) (lf 7084324430306089467934) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15772246155) (lf 1135012667535769664) (lf 15772246155) (lf 15772246155)) (node (lf 9298262528114529304756) (lf 972867689532129302) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 98967322124340))) (node (node (node (lf 10000343173) (lf 954863187500105782) (lf 10000343173) (lf 10000343173)) (node (lf 385069) (lf 1008906383364194358) (lf 385069) (lf 385069)) (node (lf 123709622509781) (lf 1130485979774369812) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227913) (lf 129756869214278) (lf 3227913) (lf 3227913))) (node (node (lf 11745222791) (lf 1144030864524427348) (lf 11745222791) (lf 11745222791)) (node (lf 106115288719541) (lf 810743595673223214) (lf 106115288719541) (lf 106115288719541)) (node (lf 1144037465621446814) (lf 130855038312516) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3457357)) (node (node (lf 237595) (lf 7084369465202851627036) (lf 237595) (lf 237595)) (node (lf 12953575583) (lf 8265105214304626065460) (lf 12953575583) (lf 12953575583)) (node (lf 15906726059) (lf 118761215590412) (lf 15906726059) (lf 15906726059)) (lf 954852741669879836)) (node (node (lf 10846928735012479320070) (lf 7822230222052832739358) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8117504253868195217548) (lf 1144031961552699464) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140204310421687) (lf 127557845565462) (lf 140204310421687) (lf 140204310421687)) (lf 878300894926897196))) (node (node (node (lf 4765048839) (lf 105558351306816) (lf 4765048839) (lf 4765048839)) (node (lf 64325255864357) (lf 963886879764824148) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827027) (lf 1130504671606538262) (lf 1827027) (lf 1827027)) (node (lf 3473693) (lf 15839592664) (lf 3473693) (lf 3473693))) (node (node (lf 14161207443) (lf 1144052852273938499) (lf 14161207443) (lf 14161207443)) (node (lf 417819) (lf 8265006131814288850990) (lf 417819) (lf 417819)) (node (lf 1925349) (lf 16846094544) (lf 1925349) (lf 1925349)) (lf 3440987)) (node (node (lf 1302559) (lf 9371810766343270563868) (lf 1302559) (lf 1302559)) (node (lf 680003) (lf 1008906378532159542) (lf 680003) (lf 680003)) (node (lf 1135037413527748780) (lf 7231799298206673846292) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 774708756708950046)) (node (node (lf 128104447402149) (lf 7896071241543333707806) (lf 128104447402149) (lf 128104447402149)) (node (lf 16309199059) (lf 1144037459110920270) (lf 16309199059) (lf 16309199059)) (node (lf 135256306548920) (lf 130855843692580) (lf 135256306548920) (lf 135256306548920)) (lf 819750800632234030))) (node (node (node (lf 11342520455) (lf 1144021520621748288) (lf 11342520455) (lf 11342520455)) (node (lf 9002839869819446395028) (lf 7822230229749414133804) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8389369941) (lf 138002669273124) (lf 8389369941) (lf 8389369941)) (lf 3227943)) (node (node (lf 810733704834072708) (lf 810740302372831260) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9224227824150015983770) (lf 9372080992216517935150) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7852564549) (lf 138005219967094) (lf 7852564549) (lf 7852564549)) (lf 3277175)) (node (node (lf 15101075615) (lf 9371909845535072895004) (lf 15101075615) (lf 15101075615)) (node (lf 1630279) (lf 918839882200711232) (lf 1630279) (lf 1630279)) (node (lf 68727329169461) (lf 9076680871163843870740) (lf 68727329169461) (lf 68727329169461)) (lf 963859941058854942)) (node (node (lf 11745468587) (lf 9298113863140357341214) (lf 11745468587) (lf 11745468587)) (node (lf 134704738771093) (lf 114359612276744) (lf 134704738771093) (lf 134704738771093)) (node (lf 1139548160517701820) (lf 1044942878038065208) (lf 1139548160517701820) (lf 1139548160517701820)) (lf 1135014320159031342)))) (node (node (node (node (lf 1597587) (lf 1135006070465912884) (lf 1597587) (lf 1597587)) (node (lf 3154436111) (lf 1144009974139043886) (lf 3154436111) (lf 3154436111)) (node (lf 119311441649815) (lf 129752775098380) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162371) (lf 130855843954756) (lf 3162371) (lf 3162371))) (node (node (lf 95118293049477) (lf 123158389325902) (lf 95118293049477) (lf 95118293049477)) (node (lf 7010591510958326464662) (lf 8265060173910305767468) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6376054863) (lf 129754721378360) (lf 6376054863) (lf 6376054863)) (lf 3506491)) (node (node (lf 963870386419851410) (lf 9297942725255005323292) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 9298023808193998979228) (lf 1144013269854912564) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15638257831) (lf 127557308579848) (lf 15638257831) (lf 15638257831)) (lf 783715955829489692)) (node (node (lf 99517145063557) (lf 8264916051025648255006) (lf 99517145063557) (lf 99517145063557)) (node (lf 1495245658989871172) (lf 9298113881832055013440) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 13798732086116386390070) (lf 972878684648570902) (lf 13798732086116386390070) (lf 13798732086116386390070)) (lf 105564391891008))) (node (node (node (lf 11074117765) (lf 1008906378532118582) (lf 11074117765) (lf 11074117765)) (node (lf 1466419) (lf 963875884648546368) (lf 1466419) (lf 1466419)) (node (lf 123159866687700) (lf 828743703551475732) (lf 123159866687700) (lf 123159866687700)) (node (lf 3195149) (lf 130857454583878) (lf 3195149) (lf 3195149))) (node (node (lf 14026924173) (lf 1008923977362178134) (lf 14026924173) (lf 14026924173)) (node (lf 12953526455) (lf 9297969756748374245422) (lf 12953526455) (lf 12953526455)) (node (lf 15101321425) (lf 114362498113606) (lf 15101321425) (lf 15101321425)) (lf 3375445)) (node (node (lf 1269907) (lf 7822239228152575868956) (lf 1269907) (lf 1269907)) (node (lf 17114325175) (lf 9371954894725486215220) (lf 17114325175) (lf 17114325175)) (node (lf 139104127639757) (lf 1108015260101427212) (lf 139104127639757) (lf 139104127639757)) (lf 963856087936163868)) (node (node (lf 100617059377319) (lf 9371756724247253647390) (lf 100617059377319) (lf 100617059377319)) (node (lf 8707854109071898083468) (lf 1008918473160114252) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577896681) (lf 1099005862494502934) (lf 16577896681) (lf 16577896681)) (lf 94568939372588))) (node (node (node (lf 13355786375) (lf 963875884313002048) (lf 13355786375) (lf 13355786375)) (node (lf 93089501971846011145191444) (lf 1135024765116842070) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1728715) (lf 138003206029334) (lf 1728715) (lf 1728715)) (node (lf 3408159) (lf 15973843160) (lf 3408159) (lf 3408159))) (node (node (lf 1946329093) (lf 6420178592157042720796) (lf 1946329093) (lf 1946329093)) (node (lf 1548459) (lf 1008901980485648430) (lf 1548459) (lf 1548459)) (node (lf 1925351) (lf 15973613723) (lf 1925351) (lf 1925351)) (lf 3375457)) (node (node (lf 10551960982613777399822) (lf 1144000075715379228) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1728707) (lf 8265060179407863906358) (lf 1728707) (lf 1728707)) (node (lf 1144045712696983726) (lf 936838892378947604) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 819744752982736926)) (node (node (lf 101716168319113) (lf 963857187447832606) (lf 101716168319113) (lf 101716168319113)) (node (lf 8929188018558074372242) (lf 9298167936022699835476) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1040507) (lf 1108015261712039972) (lf 1040507) (lf 1040507)) (lf 95662343831587))) (node (node (node (lf 2885804043) (lf 138551552344136) (lf 2885804043) (lf 2885804043)) (node (lf 31339772698647) (lf 7084369473998944649260) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389369885) (lf 828753601303609382) (lf 8389369885) (lf 8389369885)) (lf 3211569)) (node (node (lf 7822230220957683957892) (lf 1008898685977493532) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362575901) (lf 7896026217641687826484) (lf 4362575901) (lf 4362575901)) (node (lf 16443580645) (lf 135255903395958) (lf 16443580645) (lf 16443580645)) (lf 3187075)) (node (node (lf 1843393) (lf 774711505488019486) (lf 1843393) (lf 1843393)) (node (lf 127008023044231) (lf 1008911876090298432) (lf 127008023044231) (lf 127008023044231)) (node (lf 16980549875) (lf 118761215655956) (lf 16980549875) (lf 16980549875)) (lf 1008893184392585246)) (node (node (lf 15772016811) (lf 9371909846634584522782) (lf 15772016811) (lf 15772016811)) (node (lf 9003002018649834406084) (lf 138004279656456) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204310388959) (lf 1044943977549709368) (lf 140204310388959) (lf 140204310388959)) (lf 864790095440904244))))))
set_option maxRecDepth 524288 in
private def p24317 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x371c1a9804b1b2a17142e58ddb1bb2144c20782831e4e15a43564ea189ce15826eac27f1e7d074e6e98ec703a518a60c48ea08b3f1abc2b485a11e9e19f2204c5b30549074e0e98d091ba61a0c2cf4405880a113c204459f9b9a371c6e883530b8a172c6ed8dd90a2615a4314807b0a5a07746e2805705021abc33e86a10df6167c7a28dd48c53008c01d80371b96357c27b825907ca0d9c314857a9e5f0c34105437386b20dca786c4d70ac131de22f845908551be616f822888470d6421146ad8d5a1be42d046af830a3c322bcc51d1d89133e27184e5004113361a982871e4e3cfc79786ac89970d6c27e842380820ecc1b84225884611a20e9cdd30af2133c2648f571bb6074c6e286ed009e0a040dd86730dfe18cc7a1807483a7147c7a88dd100a2147c0c48f571bb6375427a84cd0996132463b8f3b0b9601d46ec863b09ee3d143508dcb0d5e1bec1ac837d1e4e167c2058d9504fa074c6eb8533044a157427986050c9a09347a94f578b8a37427aac55d0537168c2794297852e0a6c17b4f53896a04927a8cebb1b993d3e35086fa8df31b7437c46a783120742314c6290d4d15e66e98ec70af13c3628a8f0c9e9b14cc2a84f4b86a200ac1b345799ba637342bc8dc51e8e37427a4c5330ac13d1e0288f3b0b8a174403a8ddb1b8e18e414086dd0cf63cfa79bc5190ac115e66ea8dd30af21bb66e386838ba237422bccdd10a3e06246e6805106a613f463b8f3b0b8a172c03a8ddb1bb218d431d86390a2615a438086a10dba1bb435786fb0d063c9c1be8d9508163d142cf827d03a6085c1a4823d0406375c29982250aba153c30285e9096a15e409282591e6d3d162fd8eb31bad3c061ac8f009e873cec6e84f418ca6197a79fc1850a2e06ea79ec7050dc212ea79dc0230056009c6af8dcb07ea3ce61ac850106e53cde0678d5e9e6b087c0dc4f33842e02ea798c14f007a3be21f9c005002a142c1f983729e5f1b7433d4f2d88b20ed2219c1510aad10c62188457086514ae035852a9e570f542174f298ad6142c2794e7586b239d2793c513081e0df2792c1671e253c8e36e8638870f016c03d42a78a4e017c1c342a5854a0b9415346f5815619de33b86478dea191a790c009000a046a78fc00502390e061ad83809e3b01941c2427b8b5616b408f427784f60b7413b4ea180d63a8220ec41d0701048e229844d067e181208fc1230022047a78dc5ad07f1155e06780f68aa7155c26b85529e33143c0d943f187e211a278bc5330abd3c5619d829e9e27033c08e471185161c44348c6fd0d210f5e1eb85729e2303dc2014f0f831607e40104f0d850206ea337c01309e515f61a9805706f9065e27c81970afa19bc37386ee9e170b84179820a9e13011407c4f07831214942794de5809e01446f24f058aca18ca0ecc1d90a4a01740e7466b80ea19ac38086348d031bd434046c38dfa1b0a781c35900760dca780c04506e50d961a883648d571bfc35541938306064a77fc2290ac13bf62f28efc8cdb19043364efd8ada11a277dc5950be93be606780f88c0f12d41a286068b77178c25885bb0c093bde09c83290212057277ac139065a02a40af45918bc6168c30245838b22160c27945f78bc60ce425686050a420c4424285f70a660402779c4ad1ddd3bc62f0848b0b0e17e2777c5e30672181a776c4151dd718ac3304ee99dd22eac3058ba89dd3184c30c8be69dcf123c2fb41018bc217d42fb856b0a0a13ca07dc0fb00120402772c1870072143413581df0361188e022836e8c43000c31186209dc714e41cc438980d20e22326c5e30b46181422b857288531bf4326438986b610a429383889dc314041b64edf8a06075c2984ec586b63b121fcc33f0c050fbe1f783f908d13b7612582f69db70d6c28e83869db3090c1504ed7808a03f234ccec90d313b5600b811c9d7f04ec75f4ed3819e0482304c5e30c110e0e1ad83829da30d640c3804700413b3e1ea84689d9b141c1d8836c8de307dc10546298c521bc2618cc31185e11a2765c50f008e0dc2764c7010cd50e0e20f83829d8f147475d4ec5883e0e1a761c0d105ed3b06021826f01f9020e0a080829d7f11a417181549d7b0d6c1c14ebb86b60e12295c35b0a553ae624e84a715413ab619a834e8cbb3ab432e43c5878a3ade31686629d6b178c3034eb38a661572758c61713b514ae29583849d5f033c08d4ead8e1e1b7a755c1f7045d3aa61ad83889d4f0d6c29583888c831bd432046b98e1e1ae2752c483076d3a8e2f085f68d4b1c043524ea18a56074274fc6df0d931c3c36446bb8ca61b82316c62d0d7518ae31586cc9d3b1a9c36e86709d37123c1de4e998d121bf432a46038bc6180a74bc5330a9d1c1e34486fd0e0d3a56290855c8a9307dc2a4819d04193a4e27084e70ab93a4626a84d70ab908ce15482ed04653a3e0c5818d05ed3a360fb82109d17178418d854b0bf139de1918e768ca71c143294e8983320c4c10546878e0a1a1a743c35d06be11a2742c3d308293a0e1ad852300d20e12740c2431cff07dc18982f69cfb04dc23f81489cf7036c0994e7987a211a2318c6310d92105273bc241051539d628583729ce719a42b2c6ff0ce5158e2b184df0ac939c61ea84028e071c143814e6f8e1e1972332c6e50cc91c36387870c9cdb0b74150462f8c5e1962735c3930769) (q (ReplayFast.packedGroup 6 0x1f40db80ab021e18827abcf3f1c523bf46978e631cce00ac6a8804d1eae17447084f598686181279fcf3f1ccd3a862708ea09e7f3d646c8cefd1a5e364479f8f729ebf145c7208f511ccd3cfe79f8e669ebb143c7b44f3180863d72734ce671ebe3bf46978f531dfa34bc7bb8ddf0052399c6a8804d1eae18d47648f451cd204b47318d9107ea0fdc7148f3109f63cf469f4f778dda399a7bac1d7036115be2b7824e9ee704b4708426f8086143413781b09ee31b2c2084f6f80820dba213c4271d513db6287804706e914ee0408d94840314ec1004f6b804a013403a4f69808e0dca7b3c39b06c909a613480f6875b143c1d64f658a020eb26eac0451ba90eb602083ac9ec7030c7284f6187461adc3694f5f9e7e38427aec1e10a063d6e13481b09eb30fd47314f4584ae3d127abcefd1a5e01d4095812d1cc637046c8837b07ea39041c58e289ea704ac6e04f5180d23b1a7a7c39b1e8f13ec1b24f4589f2065229ec3930a791aa612182a28c771aa431d80749e8701947634f0580ea3c140dc4f3f8ba2398a79ec02d040e064a79dc03104aa0652794c6c30da93c9e28681b083ab017401c81d500f53c76226842e9e3300e403d4f01818a0eea77ec0cb1ca13bee28781b09deb0b9c1084ef38a1e06ba1dfc05f1d8d0ee61dc8451077d3b9e2bf84f29dc70ccc1a743d784960f5a770c1ff09e50ff61fe83749dbf137c2a64ecd89720602765c4850be13b1634f86509d4f12042004e8b8a661b6a076c0ed01b1291e27b836693bf291c4ef810916a9291e086810b13852626523810b13113a0616d82a89cef00ec736c50106e102b610f80ac9bb7115c2634dd989920d926ebc667089537561fe8e749ba7017c75e4dd180be3b6a63ac4b502d51c3e25684c68e0b0e54041470198e631d42344233867608ca37fc4fd0a611bf62e584068def39b41a7456b8bb615ac2ec46e98a0e0dc2373c52f0dcb17142e5857309e519de28c8eb2815b02b433b81b887f73a1c1fd41978306065a1d6c3590759096614082588dbb013c79a46db86b23ca2266c05709991b661a98f268d47178477d45f78bee3bca0a4c1370291056609c815882bf04e40af45ed8bba17b20c8c183032106560c18194829704dc0a5414d826e05320a2c1370289051e09b814686d30d441b446a1855a39da0b0c13902c1057609c815c82b704e40ad41bd830a06f20dbc185036d0df61a9837c837306140dc45fd8bbe17f234ac6a30d29199e35186668cb71a8c32d464f8dca193a31dc6a10c75189e36e86268d6f1ba435b46898dfa1a2234ec7050d39189638286248d671c14359469f8e1e1a7a346c70f0d191b5e37386f68c7f1c0431f461f8dfe187a225c6db08951b5636b844a8da71b64225469f8da6112a34ec6d508950b6634f82d88c4b1a7416c40038c4a000a30fc61f0005189e31380029b9b139c2a74dcb8a460e02153c35b054d371e1ad8f1c9b8b061c78c41d9831207621ebc5e507ad36561ae8ee29abf17847734d47894e3bd2311c3590c450e0e03483829a130d6476646f386b23b82377c0691d891bb628f8ede81b304fc06c45738bca15ca100c18b040118062f186008c0b178c30241cf8312073a0e6c18903990e661ae839882ab04ec0aa41b3830e06ca0d8c187036106b60c381ac835f061c0d7436f86b20dba1bac35906e914f62f3853c8beb17842fa45f38bc217ca2f8c5e10be1093e0c6824e87bf0d7c1ef41ab830e06aa0b5c13d02d517e62f085f886e30d641b8436d86b20db22ddc33f0b75181e2f186068dd70d6476546cd891e3a2a1d6c3ad06e110ce17682e7054109b61ea842a842b09b4219420f841e0b7c10a46c180be3aea357c5231d751a5e299854c8847141c211468386763a0232cc65905b21b9434f467d84a203f2339c6a10cf9192601d83868c73148429984f2883b149c20e459f8e0a1b021fdcefd08d2035c1ef43f187f60fc21b3c35106cd06ee0c281ba8af7112c36686fd0dad15e679e86c08a2714d423444258dba18e403a438580d63a9a057c0af0d06374a112c42504490dee034857883a7122420140af815e374c28e835b03a6017c1c241d39b8e02bc68481d300d23cea12cc04f0a2a167a0e9c0af1d8e374a057cdd30dda374405781d31a1201746e2805b1b2a09fc6e685170096374c2e285cb1bb6376420785690b421bdc37386791ba9074e6e681d31ba60e2c6e88dcb0ba20fd47808dc6815f374c34180af1ba107460ee807a815f371c6e68f3f1a12374c2e58dd90b8a376c0e88dc50a3e02ba0e8c3490ad2144c02b82810d5e19f433986a10dfe1bec34b85a1056a102c207825104b236546af80371e2605b42ab40af9ba617146ed85cb1bb215a40c481dd039e0744356827d1abe0964057837b1b9600ec03d437b89ee0f942bd40af9ba6172c6ec81d303ba085c2e28ddb0ad2144c37786eb0dce1bfc32486f30b42375c2058379081e0dec1138d9500f6351c00480af02ae047279fcdc703a6374c1c58dcb07ea3c060968d5e8c871bfc32146ad806e01ea1fac50107e9058e0b1811c87eb0fd4780469b8e1e1a6c16c41d39ba6074c356868300d2017c6848dc71e7704ac6ca46ad9ba61ab40e94f35830a3cd2356cdd10ba2373402586ad00b601746e88dc51b2a17142668dda8d5b37346848dd10d5a019c7a38dc48d5b) (ReplayFast.packedGroup 6 0x162402182bb04e90d961bd85330c7619c41b2480599820e2c65647bf85c211547f647318052009460846819f621572338c4fd0a9e1464170845d05d211542ae85f50b7e18121b2c37b0c763fe460e8bfd196200941b28c791c2213ec3388f230d02377c7b5804f18523fac645468187161abc662436597fa14cc2848c0906ca144429185251bca322c03a86330f7e1a021b2c73106ca01347f58c2886cb14242998ff9196211741748ce50aba0d9430247319916013c3578075198a18cc06185170d03159436e8c288c770dec17982e104162fa431d8c1d040614cc2848c0919ca00943578cc500a21a0428884cf0086311c093807518c218cc60f86ab08163fda340c6af198a1cc4028802500ea3d2431b82170d0208f2398c13b027a0d1c27bc4c503010d9617084550b8233c42fa84f70a9a0e6c1b2463b8e62171431d473186f6117428c853305d23fea31dc51906f614cc17082f3041614246048141027e3b440c3845508c616fc1ff85f517de008431d8e890a6118ee09f813b01fe21e443f88050c761cc25f7c519030e00347aa4be986f614cc17082f3041614246048bfd0a32061c179813f05d2050429886ed03362fbc061802117d208a410f87e49813050409f8ed1030e0b8417482ef08c61abc6408bfd0a3214c43768bf903c217143738bef17e60a841a78ffd181132060c382e105d20bbc2318c810716331466085190a621bb40f085c50dce321464a82a1069e3ff46684c81830e0b8417482ef08c632c428c85310dda32b40f085c50dce320464982a1069e32ec7fec281069220b2621c12718853fe62838ff89ff718142ae4557808a155a7fcc3ab1e993fde028837c9feb14cc7834ff3834a082a7f8c50707560dc27f7c54d1fdb172c2fa4cc98b0e17d2267c13f0282133a372c5330dc9327e17084550756172c2fa8552983f04fc09e811c8f23161c201437b86f630040658cdc86f71e4464f8cb50046307c7f68c7b008633ac65a837b07163b1c664437b996a312c1bd86350d4a291c67d85cb19d10dee093807519d2319c028837b19913fb670886711e4633ac7638cc900a20e2c03a4c9f807601146008c4b19d2049c633813b027a04b466e8f21193e131415f818098a3145c3df463b8aee039c62843658c760d927f5c141027a089c05d4fe98a3e073a67cc0c3045d1e463c88cf89e67307c1038c7a9e0b3c1410f8c909e0b119c22e845508c630c23e1c141027a02ea3dec13f02821ef23dfc141027a02ec10b8f048f7b06bc0c384db00411e4617082f3042204fc22e82e90282307c3c88021030e13942758c7b040e3aec66487bf0f7a0de43e1855d0b5618123c8c2e105e608443c88c8f183e050409e835906b632d4664802f0a2e015c7f48c7b040e13ec0c98f330cd13fa6647835b1992015c28b8359196a00bc26d8141027a06bc67581e318020e2c03a86331e67159479a81b91e6630b23c8c13f0282062401084db183e1e4463d81af03ae33aa3c8cceb06b232d427d8207005e0d6c664879103ba30041c580511bbd3f9e085815a8d47122c18b86a29fcb021c0a54fe388de021c0a58f3d1fb13f86283850507fd14e62f3853908d13f7e2398f629fbb045408b80209fb7126c2ef813708e61a727ecc46f1f553f5e24b849b174d3f5631686ce8143142c6ea8373014205527e9c45f08b210ba7e8c49b093a277268fce1b1a3e0e2c7164fcf891a161c7e54fcd8a6a0e627e5c31d0be93f261e983ea85ab124c16a4fc7837e079a7c0c2df05b607047c04fc5868608c62d584b10c0908b611882e704593f0e0df82a49f8316643024fbf88ea3d827dec1bf086608aa7ddc4ad0a530d0c75a41cd8a5207327dcc57704c53ede1888ea29f6b113c2174dc18ae237027d9c58904e53ec62d686049f5f189434782889f5b143428485f885ab0c74751426185aa08141304fab871e0e8a7d4c5890be93e9e2828f4c888b11141f54fa58b320a927d1c1c91e293e861bb842a9f3702547cd4f9f83ee0d0c1174f9d833209c27cdc08f00413e6612182749f2f161c7c743bb88b20eea7cac1f701753e4e1db8f918a0e0dca7c7c31b1f1b12142fa4f8b871e0e7a7c4c6910cc13e1e29281cc9f0b0f6406c4f8383923e0605b82289eff196c3634f7d894e02a40b04f7b8a1206c27bcc19904e50f1e1c783c69ca313647284f779d6e0f1a7b9c52707013d8e07081488e0f1c1c1314f5f85da0832129c2530d3505361808475010e039c0a64f57817208ba7a9ce911e7f14642984f3d8d6e195a77ec39908d139a6329864a9ccf0ffc731c0450dd13946273854c9c8306fc11441ad8a0606b2714c0691d79384627d8f3c86cf3d8c1b34def8a2e06e26efc66b1e793706068824e8403080417b4d91868a12d43024d51947605fc5244d3f895a1812697c0650d5d291e1f28a46884b013c212867a86cf370477e8d2f1aa2013479f8e29005601d431985651cd237bc79a8e111b823bf46978d51009a3cfc714802b00ea18d476486a51b2213241b38e6707c23cc46ef819504a203ec79e814f1a7d38467348def1c223d7c6e08efd1a5e35440268f3f1c5200ac03a86330aca39a479a8dee9c23384477e8f531a5d37067ab86330c86159431a8efd1a5e3cfc7148e671cc60e2c720837b1b82394401583511cd237bc0c28d51009a032469f821f1ed3))) (q (ReplayFast.packedGroup 6 0x13260cf806b036e00f466f81b700d6067c01e805100ea18cc2b2802309fa3fc406184c90a3e014403a86ed18fa18d476483770a62076c43c8f4519fa172c60d8e11195913266488f051bdd00f6009801509fa14cc28c84f30aba117417485908047001403582f305d2008c28f84c90db208bc0e781db194204b4002819f007a313236cc005017a067a264c06b0046147c002819f036e13f429986d88047008c002819f036e01ac27e87011921008e2648005033e010403581b7036a013c39888050f221e5478280230c6615940dc85171995008e01180748f2300140cf84fd0e011cc60da8005033e06dc03584fd00de19c466f87018a66146436cc6d90a66002c006811185c21154088855c8ce300140cf803f075e19c42e881e68dbb32ac1c58cbe8db31534051854e8c7f13ec79d44c9800a3b1c035c06b019233621bec39b1bb109a627d802b0276050403a866b0c6a080c3528f670149071e1d783b3195501b610480a480d701ac0618cd880d701ac0368cc483070b8422a811182021174174860480db067c0258005036e307461480250e0201d4319856500da31840338c8b0a2e1b72036cc29183a067c088806b00de040c03681b7000a1c0467685250a66012c2848013002a060c10181af038215820c1c1b70a6601f401282e108aa01d431a86330c7e1aac04586d9073633d4080854c822301ac0cf804b036e0bcc174813d1e161cc43c880750c6a18cc3558cc506a6071c1148067038231e460e8c2918c2060c6ef820700fa1884264897f02220df20e3c269033e01bc0f581c700ce012c39881b700d61e4403a86330d5618d4764801318f230746308e111bbe1b6465884f919da33d47458cf08f23067c0028cc50e0333641c58ff1196109a6676806f00d603340db8f0b1ff209a450387010f220e2c50b4269833e012c11b8cc518f232c41c5866a80d70ba40cf806505e601ac11481b70fca33b2087cc2718b230646448269004a01f410f810e84d301d47b582688c8314cc7aa4637807e142410481ae87e704fc0a084e909d600821b2c0cb018a0d92109c5210ac106de6088637196a084c616805900c206da109c641191e18dc65a8c11000a337417982e105d20bbc0538ceb19d23d941fa83f3189633ec6008c7b042609e412e8229043e3ccc5344c0187ea3d9417982e1180208447794c0185e60b8417781e1042209d46e246418c6e32d4608805d00ce06de6008c6719d606dc674410f821e18ca31bc36119ba119c22a8ce9098a0f3c06483bc811302243208636982739cc0c94c1199ba3026064819e97df04fc0a0818900d60082335c4fb006619ac0c941b787ea049c625410f830a190c2b281b9036e02ac268810f0c3d2fa6254815e9433149c7544a1185d23ad247ac1130b3631aa3fbc5cf0be91b966008c0317f22ff40cf84fd0026005417784630a321b923f2c5231e911f761ce869e8d0316ac2154269827e04ec013873104d230321bdc34910a102b602a80ac833f0d94065819e86cb067c1bd836519be149466c81dd0d4e1494299845d05d21a023c8c79118291f0e2d982a28e03119c22e845508c6305c10387008f7b14cc79b479585e60ba43de4791840e31c21b2c19f06ca0dec66f85330ac2146466c436585e60ba40608228833f067c66f879506f614cc0cf836519b214642b08bf7197e01443c882f305d21f0c1148c5119111f0e1bd8533033e336428c8561044e03323cac19f06ca32fc5fb8cd906f60bcc09f82e1028233541c5867f19563b441054791827e05043988ed10cd919fe27e85330f7e153a0c8c0250cfe023631f8ec9011a03840c845118afe15ca267c57f0be90d967638cd9033f0d94676836518060b84179819f04160d9417480c3045e133c28887c30dda3c1450b451181860bcc1b28141027e0b840cf820b1da219b4233845d08aa118c3ca85110a3e32443c88c308f2b030c179836505d208bc0a0813f05c2067c1058ed1030e04ec22a84630fba073c782879500420694021840111ea284450c80e718991e5678287948fbb0d9406184cf05e60ba41178141027e0b840cf820b030e066c0eb80211e0a1f92267c141027e0b84179819f04163b440c3837b09fa133c402835b0a3a00840cd8530899f0d9406182e105e6067c105837b0dda3c14174822f028204fc76884fd05de17443e185310a3a146c26782a1034a0d3c3ee8a1514220ab450947dd992a0e2c64947c385c20bcc0cf820b0ba20d9406186ed1e0a0ba41178187027e05040cd80210f7e1fdc1a784c50fba186c3f847bd84561f0a338c4fd05c2115429884df1fdd19b6012802b1829067e1b282f305d233e43de87c306ca19b4782819e8cdb0b841748be8833f0dec338866d1d8e067c5f78805142e0b240f3419f827e04ec0a0818717de20143f28919142e00840cf8043156a03846224bef85c20ba42e8834e8f7b1ef409d813d079a06025f4c51f039e076c1a747bd86f60b8422a85530f7a17d243ccc13192a324c637805109f6377a3dec37b0aa6050409f84fd0aa213a42758021004619c409d85cb0b7e16242c387bd035a03ec02447bd86f619c43368365018633fc6488c2f0a2a1e4602686dd0cf63c8c763880500e919c627e845508c60eac731836d0aa6327c3c8466d86ca300a31dc66d011506b617082ef0a3e075c0d687bd0d4e) (q (ReplayFast.packedGroup 6 0x234a115c18b031208aa644cf89051132162cd85fc99030c2c7564c7d862e3ea263dc4891d9d31e6747849302760b5452385330c0d31d62478d5f0a7e291a639c66118e310a40994c0d867a3032444c889111a0082635c33f1f6131a6034812098cf11ec2f641af84e614240d7412f8cc210a40974c6186c60f9c224839e98a300dc07c4c4b887239c2623c4b302d50466259811902d531160da81e6983f196c60f4c43826e1962618c3d306cb128c1b24c2f9cd204d2614c479185130b623c82ff1853038c0a44a478bc2364430384b50a42291a613c3751eda01041054c2589c613a42ae4c158626069460a45938626164c2a385f298470c2473e43db87b616942c087de98430b0c1a74c1f8e1617b260ec2ed0415306e30588d298331a343284c17848616b41504c15806a082a0e6cf87039a180a353c05d0d4d1c061a18700982316b46c84c0d8b6604641514c0782120a2a079c48d01e5300e2548ef69803040c0ae4bfd85fe0bf44884bf78a4216f25f9c5990bf92fbe0cc820e8e03156c2ac870097db16b409185f494d3162426541a18b1a068413b4a479d0e040250fc103053d286e0c68790877711341dd4a178bce07ec17b41a78626069c2c68272940f04fc1228e7e9303029c0c141cf80ce073a4bfc0e901de008247ac4a71ded0a3e1e9828e90f3135478647e585da0b7c17986e48fc70bb416f82728fc32dac08589c88fbf091c2b941af84e609d402181ae8f7f091c2c0864c8f2b11ec23f89648f23091401047318b1a1752380c3131cfe3a3c12384f28dcb3a3c77082f68dbb0c9419189c88db3044c0ac467f85ee3a3c0fd84f28ce301041ba40f381e60552337c55b09e519b608984a302b919ae0d081f08c87090c2b246418b4e16c42794639860e3f8a130c30104c1028628580a08c13125c742459189463f9a2b7c3031ec515961898f7882c701840b1405580aa3cd227bc30707f90a3618b828c84130c24104405780ae37ba018c031148d109e2918426883b016c789426786b6107205fc267017d00f6285803c89db011c77944cb89263f2a264c0471b89119e19c8eef0c7218121fec47d1fc90fce375842304150fc60788154876311dc071830902910ebe0df8f1486fb12b419f860481430db424880a086cb3bb40ae42ef85ce0b6c10642cf8946042c0ae429b86763902147c38f08ea112a146c5890be509a61898f5f04e5082623f814a838f01141f88f908373152c6af41b7894e18141908f7702bd06b62d4829a83070d1463a4141874e0ec423441118a0a3fd2087c28f059e0a3205fc0d10add00f602283fc804f016c76940238046009c5fc802701963352013c03d004e017c1b2406d813a153201ec023007a2fda013c02700462ff4065802719b100f606486e4804f06dc27e802305c2117417482ef004e147c37685310f7e172c0ee81db0b8a09cc6038bed17e618141a7825706922c543058b12804f06dc27e80270a3200f433f8531033e08242e8804d818a079a013c1b705e6117417482ef08c608ac013806d00b2016c78280770dfe146c2e88609054210d4026406d8046300a035c03309f6064a013c023036e067c01380350ce22fda013c1b7033e13f401183f30f7e15341d78026809b04f44c08a1f143623d45094027833e03145fb4023836e008c013804d00d620147f88cd480d706dc013804d00d601bc03686dd08460fd40cf80cd00c2310c62c406d80da01aa026c06f009a067c03280cd00d601340cf80690a3a1174231806d017e171c2178380817f316c0958c9a80db0b8417485d1069e04ec09e84f6809b02f40db835b00462fbc03582f305d208a40d680c919bd009e01181b700d60bcc09f82e90282043c036802706b62fbc7a182290fca3c143f08021009601a406482e905e608a478287df0fc601d431a86330aca190c233845d08aa118c6108c9118623da46344027836e01ac011810f00da3fc401384fd195201340cf80150026012c03a86350c661a942b280bf00c6321466585330a3215742b08183042e15341be81b8817f009c0db806b0046043c7f88ca9009a1644665404d836e04ec0a083af017e02946128209009a09a4639410f804e32fc08780bd06b6008c5f78111009e0134611411185d20d6c0118bef05e608a40a0813f038e00840c383f3021e01ac0db84cb0a3a158408841c780d606dc1ad802317de0bcc17480650452337c0d6c51d1e91044609d814118fa32dc014866b00ea080c31a80a50d4a3d3a087c023004e067c0258015197e2fbc034806518b2043c0958c98804f01ac0888025004e06b43368c0d07ea306a0d6c1b7004604440368029015e06dc0118111005604ec0a08209038e0292036c029005604ec0a08ff10cda31c41d7806c8223014401181b7027605042648111035a3fc41d780a50406082463e866b196d06b666f8111899206dc03584fd0a6604442a6809d0a9d04460358519036e14cc2648051004613f4179813b05d2050408884ed00ea18d43528561017a08a47838641014a06b41cd83af0cde3d1c057466f86b232aa320c1b70992080c10480c906b202bc028866b195513b600a866e8223146429984ed09de04420c1c5330305164628c853305e60ba477f819f002613f428c80150a6613cc17784630b2215cc2c0857f1eea3c2c2a74591802613f428c80150c81) (ReplayFast.packedGroup 6 0x382e28c852503d50a5617682949477038c3458c288e03178c3804a17862e12147d44a09867218122bec1091dee0abc639457b862639fc50b85608833013c03a43698af61062134c5170af9031e2e285bf0b8e140c27e852f06d228ec6ee8e0b1cc2391412b8349144609a45048207018e34f251dc50109fa171471285c50b8e13f451d8e0b1a520e2c71b8389025636e2796c379172d381e0578e07149309746b24a3b86d214bc51d8f2d0a5e13f42df8a4b0be2121430e8a489e5b0da429786191475296e2408ddb07fd0da6297850109fa171452d8ff71e5a0da264cc01119310da62e285bf0b8e140c27e85010a5e296c7fb84f506d140d604e820e86d30e6c7128e6106d215dc305861714ca28a4818c3391d3b0c2c1a743699bba382c0198f451d3a0da27fbc17f0c16185c5248a650b5629741e78f7314a60de47174a5b89fa171452d817f1fed40be3088a669fef0f3c7224a5b8a5e16fc27e902f0a02140c2e385c52062298c81a8a5b091210141ff80db08be0f541de8a5f010a125c0a789011fee40e60a390378d7612ea81ad02f14c605e44808a55093211b425d86e10ca632fc5159033861640541a7503189fa14042e28f2d879a120c79684c6a05f0c442f94fe188da125c2bc8fc89ce3120421b8e708a273f842a685e70a2540b66118f4102b940ae2b78f41059d33d632c8d910a7e33d2814c3430c05409e28e83808a7b14fc29e502586060522811c33102c1305e15d8c16a01f0bfc8074c75863631d236cc3290db11e5623887949fbf0c0c7ef442780d2109a810c029015d1b9e29686e69bb304fc6ec4ded84e637541384d4f9bda353a80fc3070295407616d82a2a01f0c1c807501b8936127424b89fe9bff142c1ba4671864a0b3a1d9c3b30ce137de6fb838b1bfd40668048d26a02f0c1c0a4501585ca0b6c139501381a603e2803c187200d404624985f8a01f0c2454940f3862a03ca076c3d901d940361ec8124a0170bfc0a550099c460e2c71a500783160832802c46f08da2e1a801c2071a7525fe375836d0c46142c13b415382a63a1c4bf500188e211b45cf4fff88e611bc23689609ffb0cb45654feb830e3faa7fdc371001613ca7fcc66d10bd03b612280ec9fef11c423989009fdf11c4239846f12cd19fe189867e9fdb11c4239846d12e13fae0c481e6990b141c1b646718a0e19c213cc2e505b609e22dbc33f0b6e32127f3c65d02b93f96238846f17193f8e7378ef68f233a3c3c882f69bdb087c6f64fcb892e10427dcccbf1f633d043364289865a04e41444571868a15c232cc48b0cb13e9e0bc89309f130cb4167424f827a093c0b54f8789963e9c16a4f798a0a1542655c241060603846018cab04bd3226198810919113dd62ba85f49913322460142899cde1a3434d815904420a227b4c2411de527ee27e85050ba91f864fd87e0980f0ca46034f6789fa3a5a7b2c2c1037e10cc14d4f638a1206ca127c24f05ed080600b82490401068616381a09ebf12342004c79868a04ec2f1831d18f10a661a28c1104620482127c299049d31d62a385850be515c609e85e31d1e31d2127c0d50ae2093a7aac241195b0ca46564f4f826e04e44774cd989160ffa1f8c10919b1027e2468319013e0fc27a3c15504de082a7a1c57519f925be070896e825f04bc0ae4f3b8b66047279bc31119ff0ccc67f4f35848233f2799c31119913c8e17d82629e2b010c10547078e0e3bb2786cb9d01ca098a785c21905113c161b18df29dff03947e44c078cc21a446034efb86520cc45b94ef383e60c043124c0784820abc6034eed860a17b2773c2c1075d193e32782629dc30abc1314ed1813e0552051c19b0145133e18d84ce9d9f0c6c17b4e998c322902745c2c1054139f61c982129cd3088434d4e63841614cc284854c99fb0c0c67e8cbe948f0d142f1813d1d1e291c7514cfb8b5633ea720cf410add3846157828a948f15045234def810a082a6f2ce990add32c618180e1196215ba051c0a30415377e19c8cec99830c0c65f8e991981321612582a08e230cac642859b021a1c42115c34109ca13ac2ae822a9bb3179412682f6990b1284642496f81ca25ba0dcc31b037137160c3818903d133fe15f834e9993122c6644cfd81ce32a267dc4391e5533e6085813299eb06b42a2c48f0a8933c619a8ced85920d3a675c3110be915162a285850be133a62478d5f0bea14fc2a28ee699cb0ccc15e834e99bf14742794cdd85ba0a8a32cc5870be10cf63098b3e82330cf408c43fd848219641fe4bf3866212a419a81bf057a33743328713069e0b745f982a099bb0af419884a917d20574053810318e331c414d46f7866616b437b4cd986521a34737828902b206d4053822898e30bb41d7468b98e21952102c2050d35193e327868a836314240d84295852a08a2668c24905ed06c601c81b09997140c1074cc58aea175a660c0e71f71162e2c585da997f0c0c23c80e7029119b6194866c997716a42984cb78c262dca65ac0471df532c632a868904bd32b608984a305163e240ae4cab8d121982654ce9904c5307e23f8309183e0822650c4a902b9327e1af835907fd19be2ac866e993714942ae4c99800a03e264ac275008609ca0d7c1af0be5324e254833102b92fa61988be89923196c3684c8f88ae05aa4fdc10d021227ea645c86b0c1e)))) (q (q (ReplayFast.packedGroup 6 0xb242af88638c3a218a3bdc61d1059157e1ad835907ca402416082c90b9a171c10a801f002a179c6c881210abe132c2d085ef0c2e211a2f7c109021a1dea2d0c3e506b60d646d7838b1b51157e31b8180842b0d641ad83e5201218dc10a82590b9a0b2416082c710d6210440d86130c32234c46685e71132132c45f88af0abe171c6c8455f8e8a3ee43c0425987ca0d6c1ac8dfd071637d210ac35907ca08541c58259055618dc26d84e90bae0d244358e251c4e157c3148ddf0bde153a12cc3e5042a0e2c155863709c613a41ac8015069221ac713817304b204ac137855f18d63abc6d4455f89d2138c2af421586b20d6c1f290090c6e08542df88c50556138c274835b03ce0d244358e390b42157e413855f062233c2462c35b1c760aac0eb8dcf04ae0d2440d903310d508561ad83e50c6e005400688c51c760d244358173025604b46d78d7b1d5e085467f48c58556331244cc58711ed1b5e1868eac8d4b0b0c81845a189b600343148ddf061606ca1f2c63706b60f9468d8d270b7e1a942d086170dae0de445145a18b420de444f48278dfa306c46646fd8c22185c46c46a58cf218dc26d84e31a4e14c41f285cd1a22161c2c486a5079e136c00f800d037206cc68580fd1a060954308861d104e1bf440046a587ca136c69385890b0e173468886a50c6e007c00688af10360d8c44681b90366342c12a80fd1a051b5e308861711b2179c46245a186b60d7c45f88cd0856182c25888d287cb0d6c68d86d707ca0de451285a11131289633c8637079d23de1ac835f19b1218e308887687cb0d6c36b8d1b06f218dc44f8d2d0d4a0f9468183e106b61b5c68d83790cf218dc43186171145218e00f800d099603fc63e86ef891e0f3a36bc63709c6136c69385310dde22fc36b861d0c2e218c46286fd8622377a36bc4e909c61b5a377c4e306b613a41af86ef085612c436b46ef89c613a42d586d78aba34aa355c8af0c2222ea352c3591a2d1a06431861110ee179e25885e68c6f0d641ad8bfb0c6e19e431ac35d06be18d233ccd1d06b60d6470c838b1c5518de1ad8359100a2fe231ac4c3097e11a2319c24306263e72314c30d1bbd17fe1858e608bcf0d6c1af86808b43122464f44f581b6308a276c6b7073d133619684c982e61e02232c65508c31b0c1f444538bc612b474344258aea021460f441f8196031420ccd37040e02ba1dac5330a6e08ba1d6c4d509be15421bdc0e501c223f2175ca2501c623da137cd75025a37d2134c3b3007a055212cc5ff0ab9068e2428cea833b163c13a405580aa074a018c52b0061011e2f385190bc61572015c047005617842f18a4b149a18343078d5080eb182402cce9f097501560218f5a808f00ac02c80470a063cfc02a8c0480bf179c2f0854c80ab017c3758055008e00ac2818f3f00e9015602a80470056140c79f8ccc80bf011c015850300b2015402f8f5d17f617140d184c5087e102c2e585d1198614c43768519195e06745fa8c9704b2333a0d1c02b08ca114c1db86370769017e02c805500be011c01585030a621464666819d980a01d61c58cb880bf017c023802b1e6209bc81d83f50a36175a02fc04700b20154015845308c2017c65a86fd17f5017e171845305e211842c784030ba209d2023c05900aa39cc0238cda80b3032c02f805900ba0bac17a82290bc6158c67140478056011c276405f80563c6202ac02b00ea01545ff805f1e3101d60c3850319bd01560158ce700aa0e0c03a8629006233ba03ac5c905d60bc429582a880ab0e0c64e812b18c900ae01581d719de179c2f18c9a808f011c17a82e300e900c62f382f505d6178c2918d2f0452159a015c37b03c2323481f82f505c60b1c0188c650056015465980470992336c03ac3ad1fe2084202acbff009e0d847398ce70b92173c67b8cf3050e14542b481bb0cf21b5c2d0840b1b9633ba015c2c703c240fc5ff804f0bce17940c38055196600ac03a86350d4a33bc0ce8cc706b6148c27984f51e960f84357903d0346004407e8c48833b133467b85c919cd015681d8ff7198e13348208cf680630dec16082c703c240fc5f8803100aa339c20f86ef18d2135400481b280ab40fc1bd81e105820b1c5f8803106b6179c2f28187033a3ea2018cbff196600ac6468cc71ce6145c0188c2b084a0152018c02b00c2106431a86330d4a1aac134840b1da631240188ce70b9e33ca5f8c4c9008e0bd41718bf104223fc466d4bf18192336a1bdd03f03de14b40c3850319be2fc4651903f0bce179417585e10bc60bc481d84f31906321c1bd8bfb0b8a0a8466982811815320e641838b0bc2178c43f860b1101320e64190451979320e8218c829817211c305884c97e3328c81f818717fe140c296903b19be179c2f284f317e2302c822c37b0b8a2fea1bdc2e305d60d3c1bd4bf197e2410e17582f10b320a0415085e3109a1784305884699bf179c2f2835b19bd328e81f81ef030e140c82185191945410e2f385e509e6328c2f18c249987302c669838b197932be5f88c870716320a5fdcbfb19860e2c65750418a4233ba81fc1e30196336a81ec5e70bca061c81d84f3196614340188cf2a077179c2f2818706b2143c2794ff786b6179c2f281870a1e3ea6279852319dd39ce6638cb307162ffa035c51700aa39cc0354e7f8a1639c2730c2c51d59) (q (ReplayFast.packedGroup 6 0x561ac834504620d646088359068a12d427484e3003e0054090816b0c0e02e42b04359802a007c3aa811b06b613c41ac8767077a1dc430e882d100217bc1ae82af0e351d561ac84e909c6007c00a833f0b5a08c4301811d0ac20d7c30e87a08e9711cc35d471b8cbe1984737865308521b7c7ef813309761cb406d846f063a1edc42a435f85823f0a1adc35b06be12c42d584348bdf17bc41d810b0ec113c61ac84b9077a136e5348180877b185c40d435d9dee2084192882c86b30ce431a833902f21c6c1a7831106b2185c3a5435986721c6c1a7831109d2136c186854f05f21dc41ae835908e61d5425d86e10ca6052c04283bd0ade13c23aac75508e60ce438d834f0ee2122435d84f08eab0ce438d834f0622007c00a8231023a1dec30b87868e370ce400f8015046204743bd817905921e9c3aa879d0e361e6419484732055208677b82cf1075206e30e88708ecf18743b3473b88e611b439d4347868e0602407cc2901c630ba21fc01f001a0d641af848b0b0e10fa405c3790785201618d8ea28fe30d1411847cb889a31f23e1c65d1a8d1eb60728fe08ee3126424e87708f0f228c4238821116a1e1c24c878181ca15f235dc4bb0d763f7a32ec65d09751dee19f82bf0b5a337467f47458912101a352c32d205518de185833909f518d618584fb858a0d3a266c0e1026513266a3838f01523dda1fbc3f702a910fe35180f7080d0fae66480fc858732fc7bf83ea833b19c40858c728037006c3a282c3063a05e44358a6919920672161c01b0e8a233430c843e833b0c74249801f001a03f40aa809904761f2a079c09b01e5006e0ce801a80af1a8c07c401b858621ac30988d30c3223340a18057099a162418b801b17da210200dc2c310d6186446682b1003e0054006835900361a8c63e88af091e22241e78f0510f9015e161886b0c32233430988d302860b0c4358057003e00542648181068a304414c82311082355408688be89930ac415988411036090c33c419d8586050c31a85c90992067446944c98586184c43542c38c6e1324466831109f60b0c40d814300ae13a4271801f001a0d3c2b0833301ee21041578d6a8993227c27d87f100ae308c3288e6f1a8e132227dc4fb11a6227c19a8057003e00540b98781094e1a941a782dd0622233461186511cde3bdc42085bb023a0ebc3d646a5858613ec469889f066a206c02b8231057e22fc0b98841093e15f43c044fb866a05cc3c084a9066213ec31bc2c90f5913ee161881b00ae0d3c16e8311119a11fc816902b0206042445f87c31081133600f800d01ed0b0e18587ad05863ab427d88d30f5a0b0c185814300ae007c00687f1099a33941a7884102e60b943c084a9021240b446686a301f219e227dc6a50f590c5619c823084eb04246aa419d9b22060202bc275002a003403d827501b613a426d835d06b20d7c43e8057033a206c07080e50e8a22bc246840702f221ac15980c5019605541db831d063215542e785cb1c1d067606d831510d605e43a2819d09f50c5618a87450c3229a44664315868e036c27484db001a0d641af801b028613ec31b88cd058e163c203827719161134244819918d6223405285550f96210404382b11a6909d606d87ad04ea1d1427d80e11036067418a886a833b0c2c161834f05ca067218ac74501b613ec070881b0c6e186446642758c6a05e443580db0ef622bc072881b062a1edc446887d06c609d23dbc4910136055213ac77b115e039440d87ad058e0c5413a80db06b2343468c82b10b963e64420477b81b60d7c1ac848d080e1bbc13a858f0ef6206c159843f82f221aa13ac0db06b20d7c096863504ea22bc246840710fa172c1ad83590b9e37da13ac7ad0c6a1edc072881b062a0f8406d843f058e09d417284cb0462209a3dbc0e5103604b41ad835910fa172c1638df68ef7172c2e78d128ddf0d641af8f5e8d330c740aa4681856e3b8a2d0c30b0b4119f62478c7c8cf3162431fc31704e918de1ac835f0b2a122c203454b86ba0d642a5809d1d3518d602b887c8bcf178409d84931d0d168612182b704e9157e163819904ed13ee07188ae82b7029c0ad44f1861a0c2c3db880b0c72203a216c33f182d0fe6071903887cb117460484c684df184c3a8421580ae08540bf8850842b015c10a80151812130c31a84530bc22204307887e842b015c30c861310fe22040f2c4850e1d0656255842c82cf1834438412585ce082a02bc359042a3864137821502ce049472181e51c06078c0578e4503ba379c01984fb09d2136c00f800d07ca080c11b854f00ae226433a8ec90c7e065433e8d7e87cb01ac15ac0c11a9109be1ad82151c55096634c82b4842b032c0924167824a0054006807a82a7081c69e412589c6136c1ad835907ca4024298835906b62fec1f28805042a157c1fc81250dfa22642f3825909e2007c00a800d003604ac2d0826f0236059c07c815301f909be1f28259025a0d6c1ac826f071635ea2f3cf370df90496271867909d223141fc83e50bce157c12c801f002a05cc092812b0b410fe61ad83590abe08541f288050cf218dc5fd861d0c2e218c34088710bce0fe43bd88f7096a1bbc74348f7803e00540928767022616821fcc4e909c6136c00685ad07f2048c1e7856118fa06e40df81b303cd23162d683f90ac2030c7b2455f842a) (ReplayFast.packedGroup 6 0x7400588d901ee097411082630e52086474785e30bc21d343a3860d02fe1d0210cc2410312004c00e818706420cdc19a833902361c5438f874d0272042460185df1aaa36646c9865f04b608643124263844209740c5818d04c60bdc309874d068608e438f42638bc617843a6860f0e8d08860c5825d031a007400588d901ee09fc0708c4105ee06246b180130442098c08d8d550212043414387890e261dda131c1891ac60d041a281690ff2087c6a0422181c2007400588d901ee09fc0c5825d031a310417b8321187e0c0c09b824109ca13bc2fd86130f3609d46608c230c1a194432a8e6f0d361a2460182630aea08843b9877d087a39c42de85d6844306241108d628f3709fc00e800b11b203dc0708c3f0312358c0c5825d031a310417b861306420c0c09b824119921e6c2ba85f508d612142b786511cde1c3434d8c0311ee088619b834102d21f641108d4091ef0c840c48d630026007408d877d1aaa126c14385fc8f370c0c070824104c633f434288591cde0cdc601877284eb004c00e886d066e046c13a87828e3312c467d47138b5635ba13fc01d11b20974009827f02360a7c19b8e8f0bc2178c14f82af104620740bbc1770c1a205a14fc2af05621ffa13fc01d0016236407b825d0312062c0c6829f04fe0bdc19082af05621ffc19b83390eb6208c08484a91806354c33282810e2617f213fcc3b04fe30da14fc129055e236412e87210562038c3cb87ff10220a7c799881d0316063462f82f70672182c411429f9e66207421e88170c1a377c411425d8016004c00e813d0276236407b829f02361c643cd825d0eb6042462a8c33025a2fac0658c5884bb0074009813d053e046c0c4818711ee31fc6378c55187a0a1c12e8ca7194a16fc6e248f78312061c47b825518a609fc63648f7987209fc619479b803a0a7c005813b11b203dc17487250ff6038461e82b3069e20a238cc01d001604ec07b87190f2e1e6c07082af18790a7e174813d0312004c00e818d053d2366005801d031a061c13982710b1e03e2469c18d030e3ecc3fd48cd8276178418e8e8e918b3aec21848bf8c1e1ec245dc49d0952129c5eb48b58c2a183c464429f853e3cec15048af903a0acc43648a584823842451c2ad1ea9227e1568f34913322646828d9d025a356244cc8991a0204ac6b248998252049c6874897845e1974114488d8d16308a444c2431f45220624e874a87930de41e4487f87aa09b4741842e8a7b07fc29e487d8b52156c814481b88ea31822dcc81b0c0916d62dc85b508a521de159885490e33f2402782ce82a307dc0a8486b83ee3aac0a8c2291d1a05441054557895a28221ffc4030aae0ffa300c4b10c01218e24982d5099620847bc485d890a12ac26386590b0e39c413780451fe12156192885198e60572426c4ad090a181440d8eb4858711e407382c2908f042c618404f8d861982014c029009e304c0dd48418902296c26384570aae100a41dc83b0c16184c521483b94ce1864522451b8a3614c42e381e688ab17d422684550c0a3a3c0d6408980fa02247b54827904e20b630e86171485209e74c8a62835f16240d748218636133c63a8ea30a82114a40dc5211d4614cc080437d8b5a0df2400c5190dfd1f96299852308a51f4624c89f28f4f0f4c24b84128f430bc42f082e3005609c42cb426d895609b23c8c49d1fce12ea3c6c04107660dd4285c50b0bf1020629a8081073100360068cf48ea300347fd467f801a19fa396c00d14351c0600687908ddf0034674466f801a19ba373c00d0e011b9600686e48d4f00343f241ad801a06b232ec00d1fe9044600681108c8300343204467801a119a2fbc00d1fb9179e0068f9a8b07003437344f3801a3c3a278c00d1e0d138e0068582896f00342fb4101801a0402229c00d09e500860068020887f3b1c0028e6c86f712c42d5860086bb00ec1b7435b80ba077435642eb8a3e0774353426f87aa10dc1ff414781c6051a10ac2ed05be09c20b3c37b05d5054600685091fe9007e0048f1e803702e40c040158d861ad2006c00d002a05d40b6843f0035005600f8015003613c410a401f801a007c21c800d09c6085400d81810dde05446648166803f0034271826f087a007a137c4e3042a007e00d8181096e179c0b3400d86ba003400f8215098212f45088452803f0d6c006c01f001a1d4410a817b098212f407c872d0f1a09bc309865c8f1b0d743c6472d803e003407c84e306ba217439680e30f1b31346278e868ea3138c431801a8dfb038c80b46ab86823d5a21fc01509c610fc0b3465d81c622ea2a5c4ad0c01138e0bf801b002a1aac0bf801b0dfa152c308817309c6225c3c68f3708de213432e8ef68d530ccc354473b86720ef238dc09904151aae0bf801b0d563ccc37e46ab82fe006c00a817f0d5605fc00d81790e761c6c25d86e10ca61e8430887508f4330a418386110fa11e761838c288d530adc35446fd802a1bf23ccc331059d1e1e1888cec8ee30ce4301471b89361c6a3b3c2c50b1240ca3b0c4930b0e1d5607e81548e371264452468186161a020b3c16711b2186c43b41678c2a059a1aecc2506ba0d6a2f7c49d09750d76612835d09e31304011845289d3036c042814689c7126c24e878c877b0c441a7435d842a006c00a8c2486b7005400d4075821a01d21acc12d1ab5))) (q (q (ReplayFast.packedGroup 6 0x4e418085df030e08143eb882f0e4a07cc0a6808701ce19441298d30840b04e418085df030e0904389871f0fce32fc07380870ca208146984713848204e42ef8ef30e13197c60145fb853e0ccc19c83370f9e1ed43ab87b90f821c74272ccbf081319447378c02853f0a7c27282c9081201fc2f085e30f5e13be3d8860d0f51139614f82e3069d102614f82e309f50c3e20487cc853f062c0c6830f06220a7a204c6170f8d0c3e011830f1d1d0f9605c8228869b37241038d34861f0c3c18582f9069a10242ba807f0b7a13941f2874689cb13bc23f85ed0e1218bc2b74409881213ac26e807f0a9e13942dec81d0c2e205a277c8c902e622043c144e5801600740c380f701c212be6b48d8f04ae3582204c74702fe0f9630b8740874b062c0c6830d053f008c17b428590da182c43941778b3632b2056c4e500263aea03fc07f02f605fc0bb80e1015905de0bb872904c718643a3407f82f605fc0ba807f003a002c07b82630e6e10f4142829e84c705ec0bf817500fe007400580f702ee0e9443688590ec6308c3288e6f087a0a14131885f06fa0b3c1988872874b05d41d286190f050e960ba8013003a1864458843d050a230408e810b1ab50a1624084eb09ca137427784ab07aa131c20083cd0ea109fe240843d098d02b60bb87ff0c32207203fc177003a002c07b84e5002601fc39087290e2a1d1c19284770aee21c4307873d0e9a10ec1be85ab0236231203fc07f0ffe1d6c61686511cde02b43fd8ef7094e2032056c177103a0df4307882280ff1374277817707c2165c65f86510c5e39bc346827f0aee21b43c18671118210ec03f85b30bae0b043d7407f8f060c9418181370312004c00e811b108604241208ef70d4230d46a9815905b2129c28a807f015909fe26e84ef02ee0f842cb8013003a09fc08d8d5d050a042444f8762850b05dc4148619108509fe23c8cbf0caa1b0c7e4837d04fe217c21d8d8c84ff0acc6b682c104b722fc3d7417782ee10f421d825b04fe004c2728ea909ba002c1b9801d01fa0e94037817b098a0a1412e43a584fe004c2728ea909ba002c1b984ef003a0f7c07e84850bc2061c0bd84bd098a05fc0ba811d050a097406280af033e11a41c6829f026e11e41d288130ffe1d6c1e98c2d0946042c3288c350d3d0e9623c8303197e203c32a82b304ae1b0c7e4885e853f1c8439e872904ea1c52142c0e301ca1c8213fc80310f603940bf8175109e1da413ac2b3033909766808d79071635ca12dc177087a10ec12d81750ee5096e45388110946042c0bd817f0e6e2164070887682ef05ec0bb42198272129c12e417782ee002c00e80f704ea0a1413f829f02fe216414280e105660864142825b1acd08660f2821884b706240c3825b019617340f587a2853f121400983e50bc213ac00c817f053e12ac263825b079a15d41cc8e7905850a7e07381570026007408e8d5b0216042442f88390566359c16087a484ff007400580f7050a09d40bb827f0e6d0a16242828484ff05fc39482b3090a139426e800b00260f840728d6704fe131c12d83cd019617341ba872f1d764024681427f892a12ac42a810b0e7909d613a81750e2909d600e800b01ee05dc0ba827506061214070827f0ee60a162c3840304b6376a13fc48500260f942f084eb003211e461486550d8609fc25584c7079a0e643b5876908d20d8c1e883e884ff004c00e8777023a359c6ad810d0ebe0b043a9427582ea0acc0bf876284c73fe441442198c2622da0bbc21902ee05ec1558189031a09d42d982a1181a098c3ad427585561fec0b48311053d098e10c817702f60aac16d832104ea1944737827f03120df42048823020632820bbc1771022086415581890026007440981750eb6098c466817d0642047414f88471f4a1fea131c72102ee204410c82ab0eb6098c13a86511cde19b43fd837d0f32208a13ac72102ee204410c82ab0bc2062c0c6827505ee30b43ff833304ff05a43fd4275890a004c1f2426385b60be418887ff064a098c32f86531851098e2518189031a19b40ae8a1f0ff505de005801d1f9e03dc0bb425d871e3d8210cc4850016007413184c708ae086440885871f9e3c4210cc1750eb60974409826303ca208c1988219108e166c3fd82c10f2d098e0ba875b04ba204c08584a3003a004c08e8139090a178400584ef04b612fc2c3881101fa0f7c1e98c5d1ab6316c07184690e420e3418e82d502aa0e940428fbf100d0976242800b003a12ac263825b04ba161c07e425d82f6121411088110956131c12d872101c6359c2e68189030e032c0f5879684b7121427584dd0be23e3c1e685508443161c625421990261214009801d098e12bc3ad811d0216367a0bbc4850cb2161c21e840508063fc46ed416984ba236410c81770ffe05a474785e30bc2096c41141698442086446c81770ffe1c8413f801d001603dc1a288230bbe0d043e9832305fe04dc0c4816502d2098c40880e3185a358c6aa8d410ca20a1473442639992096e307881c8443236410c872102ee09fc00e800b01ee004c08d875b021235540718181102210f46cf417791b20864390827f003a002c07b825d0316004c0c6817705ee0cdc19c811b0eb6208c0848d5501c62044664860b103905de11085e1103a178c0bb88228443004c00e811b0eb6042462b421984fe) (ReplayFast.packedGroup 6 0xe961d280e101ca25621d2c92701c62c5a0e4c5050a6a0062005c00b03910bf600583a4853f002c1fe428580161f92131c00b104109860058862840b002c426400d801600320d6c00b0ddd0636005866e8317002c0d64189801619020c3c00b08cd040600585f6815b002c2f3407f8016160a036c00b0db5013600584e28043002c25b401d8016040200cc00b08a5004e010800b809a0064005818b030e0074009820b06360a12009c01d00da013405e801304c101b600c800b0316061c187404d840a01fc00c800b062601b200ec0190312061c14f82c90099006600c85e1003a1e7c17e833902fe1ec430887a8803b02b400e861d0f5102b600c818b030e2334187878f02f6098c1a182350f2500663d780190f3e02b430d817b0f5102b600c879f0f5e02b430d87a880331ebc00c830d004606340bf84ee853f062c0c38f2f0031007610280ac8027004c00e86990301098614f826110cd098e13187a8850b18ec142402d80fa00b234cc299030518ee30b861d10d918be1a0834c8bf7069439645e583de00e40f445c18b4e092c151458b818e162a2dec31d202109ae1358f2683bf0024002812080ab3b940ef80548b73263c30c898683930cec0fb82290392178418d85b90bce04fc66845b98636178419d81f700463b7443545b59ace049c68845738bca1e820a3c479028d0a56172829483e712040f9422189160882136c43704d909be240826e80bf13f402f44eb8952408a17ac2e705e902061d48080840304fc10044dd86323d1a235c2af195510b618d8a4688130afc37b42f585ea1a9a1fec4b10b6a18121f2c24b0ae50e962dc8eee831b062c0c685e306720bda1a6c5e11d9d0d2e1a182f6861f0c6438d406d89d613740c58187041601b4803402d805a18ec0c942fd874a006216cc2ad04823c8a14fc61d0c2221ca131c6150f61096e1ef8efc840b285c03f414d85fe11f40a440ff81c22232056c0ff087602b407f807f11b20b6c30c82310c262352056c20501fe053403f82bb058e22fc009801d0fe2046c0568430829b053403f422b9f6a131a102c0ff00fe0b1c2d5825a81ff186407f417d8b92170413b40ff81fe01fa0a5c3d3058503fe46080ff04c606240be831304561e0c102814b0ca239bc336842d1085052e447847d05fe062c0c38def029508160be83130316061c04e820a82fb08ec3e6414d858e1eba07fc61302f9002e0c4818701fe0534102816d02f60b1c16085cd0b9e07ac062800b053e187400e8013023600640c387bb10521d8c0848d33040e365a14fc019050b0a7c433400b863a002a129c49d1ded0816102814d0aea03fc1558019058e0b042c382530e521ffc4148f3510b1094e00c814d01fe0b1c2e1807f030236440c481870b9a07ac03782ab05fa0a144078252850b03fc0a682c700fe08142c3861d1155081607f82c7003203fc0a68575050a0c7c03f818104560812142c2ab0f761ca443682c705820c1c23f87ff105215bc0708241195108ae09e822a84a71d0430a874c83e712ac21b84c6829b03fc00c82c7058201fc14287bb0ffe20a44338301048205343b1816d0e5204dc7ef862f061e1f640f9832705b2177c1298872861f06240c5834107c9053643381570302132c0a642fd85f60bf43da4285803203fc163807f050a0604265861d053f1864464428581fe0b1c03f82530c3a098630988ce84a70624009801d030e0a646c881830b8e03040f5422b8bc60d14747416989261a6207fcdc51fd600640c4818b030e03040b480ff04520d0480a834300fe06042658285040b22d40bec61911a905a606080190312062c2df8169040a05f446c4205803201fc0c08d91045603fa0b4c0c1018a00640c4818b02f605a40bec2db045203fa0b4c169001605f4187400b801600743b0417d803213ac26e81870a9e0d342de88af0566185c433416980321624187823b10ce053630b886c81ff03fc3d9823b0fb103fe11b82390f75006600c82c501fe0a7c16d8333029903fe14f801906660ce4424825105b60b1446988430c1a20f40be88d8803303fc14f833700320cd43ac82370ead006600c829f06720ccc42482db069605360bc81688033006414f8335029a1ecc19983350fae1f4c2ef81390212081432f8c92840b0ccc19a87d7055e090418083210d0e0984312414d829a194c2ef8139053e0ccc190820504a61f347b4881c84a701fc3298f3302f2094c40b8741197e22aa129c6530bbe04e414f83210bf6094c7b4881084a711b438986fd0e41081642187fb1e6620dc65f81790e49053614f83330cbe351c384883280330a7c19a833306720cdc190801901fe1f3446a881d0f06210c38987f281ff03fc14f833506660ce419085dd029a04e424e820510461f3c42487f9060a07cc12086250cbe3bda102c60d01fd053607f829f06720cdc306878881ff01fc14f833506660ce419b83210f8e233c3be883d0fda1c4c40b40a588fe15ba00cc5750996002c00c829f05b617d424780a508d6007479980ff066a0ccc19c8337064217ec102882310921e243fc88930e9a22dc1808241027207cc0a6808701ce1944607869a840b007400580ff040a1d6c3fd88070e42021c204901e840b177c18082050ed61dcc3af87590e2a053412081f31885081618085df0272081439b87eb106e220c0f983fc840b)) (q (ReplayFast.packedGroup 6 0xd4c1aa86b90d920f2c209459d8b5612c4156860506861fbc1568d910efe0ab4394889c8af3151c2fc4369855a22742bc8345096a18142cc85ab06d222f22bcc2ad0efe2274156857910d20c94000847f0bba04dc1ab8355094e1a74353865f06bf351c3f7834302060ab411888bd022620fc2d6835f0f5515e6000847f0bba04dc156835706a60d5418a88bd0af21dfc25186d30c5a0f0c44e4579855a0c5445e8d910b3222741b4c00108fe177409b835706a60d5424f86d306d218b41e5c10313020f2a1b4c00108fe177409b835706a60d541b444ed82e61dfa269c13906ae0d542ef872089a30c6404c8154894307ec0fc8efc87cf0dec16a8523078b0c741bd81ad0a66098216bc35706aa1e2c42581391bae3bda140c3450462226a05ac35106ae11b41f440018002184400080b505ad05be0e28018816b0ab40bc861310d102861d0885680030b5c0b782ad0002028405a82690c2e22f418a886884d3230c18a886e816b1864156861d119502860b782ad11a20b5c00088d702f2186c43a4001800202840bc887481430ab430e88d080030ab405a80010c3a22f2000c4cb05aa0c7466484930142000205ac31d199209a415684d1050211b405a88bd094221a2140c31d199213442658575055a0d441ab83e70d7e1ae41408315078a21a424c83a08503132c2ba835706a20c7466484d107ce167c3708c79055a0a0445e44d1910a22a442d84a189620bf21e2c31510ad0a062f7877884d30c74249835106ae0d541cd82d5099633242ba8269016a0f14000828111510f161cd80b506a20d5c1aa88b905030f9c27686c4800315fc28284d306a2000426883530b560dec14281111c2e38546f1859d0fee1bec6f88673050206ea16bc2ad0e860b5c0b7873f078a0c543a743c5855a18443a143a186a60d541e140b5855a02d44568475111502d6236846f110902c605a80b100250d961a8835706aa11b438f416f878a0e840b7810b021a0d9439c87170e4e12843958f330e923044306874e894305bc08583650e2e043439383a10c2a30443a7436582da0f141d0816f02f2042c3b2861b09421e12168c8b30c1a22e20b7c3a1078a0b440bc83c507420d94168816f09430c740b68cc90ee905be0b7861b0af10b461b2873905a20b5e30e872a85a31c5c2de86630e9e12d419b835306ae125c20986d10d2a3ccc6088a090e921c9c2cc85dd09420b4416b88a505161c8c1558e9c8cc73ccc30687488b7b11c4331436586a60d5c24b84130da2199c09c871d02ba0b4c1b284710b7a1ce439586639e661d222dec5bd02f2216a2dec1791f9e21ba1d0c2ad0e860ab41d0816d0efd0e86156871d074113be103825e807b0c74249878d02d2011401e83750a0e16f21e2c4ef055a0f143bf816d0e8513be30884ee8c8300ec7c845e78576179a2bcc16d0ec913be1e284ef0e9e0ab43a1846d092e0f1438b835706a636442cc805980b23f2a277c4ef02de05b4156877f0c3605e43b2416f8f0a0ab4465816f0c3a21ba277c4ef08da125c1a88357099615d42bc83e689df0ab44688c790efd0f16156835706aa04e438e84a302161904368862b0cce057416986d508da1d0c1d0c17910d100561a8835706aa0052156c2ad02fe0f1433182ad02fe218425183a110ea190436886671dee0df4415441186ae0d4c1aa849f07863f5420844a186ae0d4c27743a182fe198c156886109420d4c1aa81750eca0cc442b83c30d7a199c167401588ea0e8400a83e88cc710ec156835306aa05fc392887502ea1d9442b84a70b76198c4154729865a057a392c17f055a1c4c42985df06a20d5c1aa817b02ea1cac3b2813708fa12a427686d28e27120c25586f7879a131a36dcc2308fe3b121b2c35706a61b6a156c36502f6184c0ba8713055a1bdc387872911291bde1b284810906221437b8732855b0f341564713887610f439287128e530f340bd861302ea1e2c3a786f70e3a22e40f988c68e4b1c7445486f70e4913c6749853909e10ab61b282ad0ed91c9638e873e89df13bc7b847138e261c5a390c4a90d3d1c7e79483e886cb05ec1b2471d8946190477586708cc70f0c75b8ef686cb0d941cd82ac86cb05d41b2817b0e2d0d960ba86190f0a285c38e875c855b1864309836511221ccc44a8485095a285c1be880910620ab41208663110e08c416d8cc90bea3d0c4424663914608e42cc8f590fd10d96309836511ae1d3c50b871d10490d96192866306ca0df442288a106a60d54253815f0fea0d0c11888c307863adc3364365864a08e438e8a1706ae1f541a1837d046234fc3fe88150b3204241b2471d88fa0d441aa856f09da195a0afc0a902bd198e192837d0e4e0d4c1aa87350212129c0ae86630e3718b41e1471586860812389c6f70ee91c262ba82c28dfb121426346f786a20d5c377c47901c6119461646db89de1b2c20943c582ea1d920afc35306aa129c1e2815e8d4f04e41ab83550896199c0ae469986ae0d4c08984130da2199c336466f8da2199c3cc464186ae0d4c08584128c7f0c5c2c48bec80530a1c014463b829e3c5407e45f78a3e00622f3c2430c7d160e2b78c19114913be1aa83570d39138e19d8fbc896f12142e785c90bea0b6c69f406580ca3b6a233c9550c16255a1d5c3ab1909114e19d82bd1f790bf619c8311091e0bf21fec0b90459) (ReplayFast.packedGroup 6 0xf42ba83c513620eb428c80e5055e02641f98257026a173c6fb89ce88a3126424e89d286ef11bc1bb43f989ee15bc53941018c3a05b408083f9172e1fc43068b9887f304041fc8ad90fe2183456d43f982020fe43f8870487f30e3c24c8fe5096612ec36f870d0d721fc41fc83d5087211445d6895709323f9425d86e10d66194c35d86fb0b1e308c06d840506c23e2a228c32f0bfa0f0c2cc8fa087f33f943f8849909761b8432986110db504060b681010c221fc45c741018fe204041e7c61115b50dde04383f882031fc408081a58c22255a080c7f1034a040411b8611152906963088b9882031fc42b18100832f18445d041018fe20c6c6648499026e11bc25d86bb0dbe1b8432986b302021844369410188de17a41ed858918fa1b3422784511f163f6401780850b5e1ae41c78499040611bc25984b90a920f0c0538377086a04541e7810119c2394c72a81a50d3e15a405783e3032d11160718b0c808718445c7403f8366010c01f8168842b00d43534039807200dc10a8c1486eb00ec1ba43f38c9610a42cf86e3088a12ea106c6eb07e60832014c5150051152624c83c687bb3bdc5654257886210ac79083d507b9028e12b8a48812707dc05181f70a9207040c68dd901251cbe0958db28e5b13f466545619e921582395c199042a3a22362c1f90105158636285608e530844284854c8e4f185c817472589aa3b7a391c13f1d851c860cc87e31d111c7e30b8b748e3b35fc68e81271b651c5e30889908a130844284820a8e1309040708ee08e0b2e343068b8e8df72c543068b12836f0e3c05481b68dd31874308861717591b6e5d0895707622eb233cc5890cf2325477c46cd8b7a0a32034c3d5085601a4795422188720f54245831b0b0e088477886cd1ccd18063008e8308551b56239846d129d1b4e5d08b15197e255a363cb7b129232fc583462f83ee18ba354c03b0dd115e618d85850af1024e354809300251b160fd82108697178c0fb834a8d7f14ac6f346bd889e3c72354c6a9002519fe0d3867e8d6b020c7e983970559040608b810109e6020a1eec44f07ba1d52354c4f30e091a9e01b81688d33005c1ee8efc8d2311b42378bc48ce7277430689da8cd31844331c617140903f6008800501f9034609d81f70c7603441a646438c222f72313c53f031118962ba8f8e8c430c6c664461f98ea062a30dc18b2051092612480128b5331d413184cf031a16a481446158b4606321f5c31d14d20faa2fcc0e5026516f62a385410031168630e85a08b4b0b042c486428b4318445d3459d89b237321f6c57507d914466a38b9289db127427644fb8c2225da276c49913dd134e3088a608007112c33440018002000a225c0010c3d104600086268797000431043a18c1e2f2a1b4c4a706a90d96084902c86bf0c3467f435781c2038c5974355865204241a9c0e320590d460af8b9285c30acc51342d78c222aaa168c61113fd0a7e30b8be48503129c5e8426982121e420c3c65f0cc218943488f0a82bf129c264415d86360812090cc071ded02d606a8067024102862908f490519016625882db05c23ad429c829e802b16cc35440018142005402c815d016a0b440af88d7030e1774000815d08e61e2c24e836905ae036c07088250497163c2d0418782e602820afc05902ba028430681870cb605740008fdf103e0d5c1aa8fdb0cbe1a04422817318061e1205ac00102ba11cc09b835706aa057c2ef849b0d3e1afc05a415f80b2005400088d702be1b1c32d83b080b3028400a80590caa196c36181871e66057c45c418780020574239813706ae0d542ef849b089501660508f33002a057402c86111171016600a800102ba11cc1a88355197e01644128c7d091e22541cf86b50d86057e000815d016b038c05a40598002057424d81370bbe0162050c01507960574308887480b3038c1b240158796005418a823109a60c841a187db02be215a00ac15d0c2e0f2c00080a1067201641348f3311520d7c63e828d058a16243df844d091e061c284888718ea09dc3e280db010e005202cc3cb02ba185c05084ed050200040ae847306ae0d4c02c84bb0b321b7c3b88a090d721b2422b844d0742104c20888a1020620d41258fb719d60afc088c11105490286140800102ba11cc25d86df0d720282276c2811b2216640b9886100b300040ae847306ae0d4c02c428185020572269c3150fe21d92140c497093a12641408765062a1de2208c89b0d321dba125c24b0a210f2e30e815c86bf22a440a815d000232fc07386550d8602d2156c5af0b4a00620aec2ad06be21a40ae861311a10ade15b8c8086d3000409b835706aa1b6a1afc2ad02ba23441af860b11950d7e156835f1e6622b21afc001055a11e40ae88d10bbe0d7c32881730efe12a419883b10d4e232c0848f37107d0d7e156815d11a2134c276415d855a0da4465815d10d20ce418884fb055a0d7c41f85bd115a167445e8001103232fc7dc889d0ca20f2c3bf435f855a0da4465815d10d20c442de88ad00020d5c31f8bed0e1220620aec2ad08221dfc192859d117a128c2de88ad06d2232c00085f9107e18fc40c889d197e1944737835f02b917e6156859d117a10443bf84a30d3110466c882ad0b3a22f444e8599082117be1d68f488b7b0ab41b488cb1e6621a4664831b04761f221e5c49f06ae))))) (q (q (q (ReplayFast.packedGroup 6 0x1884321892301ca24fa321c74b14762bf21bbc33908de1154310835f06ee2504497864b12d90dde24e84bb0e961b7c57f8e6f04a50b5e01e82d71d990d9e30b8ba485af0ddc2a9801505ae125c2378367206e185c339436785ae042c24b833908de12ec3c886e10652194c30b83670c6a1cda1b3c9450b5a0d9c35d896a86ef005416b849708de0d7c31b8377206e185c4de8fdf11e10dde24b846f02161e4425d832d0652185c4a287390bfe2b2216bc3390bce0b5c1bb846f0c2e25d45548087203d0dde24e846f206d0b5e2f3846f06be18d41bb8f4105ad179e30b89fc86ef127477b873e85af185c2f3403d802a198c01e8493063a132c2ba82d70c2205e46648c7d06ed18362cf8efe86ef2e843d68b1485af05e42d0403d802a198c80d803d05ae11bc30884bb0dc2194c1f3860d0622042c3ad42d7a036168416b83111992190c1bb84fa807b005401e866285a30384345403da03611bc168803d026a3ccc30888f313f212ec36f86e10eb3194c2cf82cc807b11bc08584bb0f221b7c37082cb06620ca473786530ed22d3c01e85ff0eb11da618d8cc906be2e84614895685a3406c2d0835f09761b7c737876504a60b423b2c61116dd198e25c851502f2005414f901b0cc51d8e308861717b1198e25c86630a291d6e3c8832119fe18d401e46638c22185c331403d8f220cc401e429f8c220a7a24ccb9309321d6a35dc139092e11bc1c784bb0f221b7c16986b90d751d263a488e28ec3043408589c08ebf114423789d717261f0c56a475d8b36211a339c67313411d6e4a8874b161d198e2378a0512fa042c33140ff855e03fa01ec4bb0f2200f419489468eb33bdc7fe82ce8cc71e443a583310652198c5ba410f8562043a3abc23b13251d56351899a8ea70ae47cc47518c2e2a4a1abc357125e03944b6411588de1b7c08a8e6f11da094c4a044558626178c2c4828d18ea150422a4749859a271a3a3c10902010b3609b83d31852051c07182cc8bcf25d42b78b3889d30b1c27443e98b12179a166c3e9059a1f721cec39d07d113a60cc872109d209da01ec6e10ca615bc01e89be8e7f185c5b646bb8d760f0a366c61717a51aee206869e822b1b8439f86cc802b187400a8fc5022a1aec02147338c2e2e3235dc173002a0cd408a83150c2227b439a86351e663cdc5938bc50c962d820a8c73312c1045e3f88514822b1aec00a83410172311c08b811502da1d1c25c8fc50a2a054439e86110c3a2e6431c895682a33aac056831b1d2605423a3c1730d7517e615785f88937126424d8b98835314946238115022e0c6c74981a88e7b184430e8a948e3f184438f4295837e07b20adc1bf1f860a84081815b05291aee00a8fc50d761d1c09a849d0e791d1e3a386bb0dc218743a4474f8c222d3a3a4c4b90a2a132c2ba831d1992167c35986110e91153618c80991d1a15343a6c31903ee026428440f183ee0c3a075c0f101d60d3605980b7002503461a6831d0bc20cec09d80990d0603440b4434d867604ec0fb800b069a027c124c0b3016e09223a4cba110362e0a3a3c6bb1d9904d630e81348e7b11bc25d43e787ce255a35dc179002a0cd430b83150c6a1cf435d861111e51aee30886ba8e7b0cd431a8315093a1cf43a18f331e6e18444a389350f0225ca3a1c61112f91cf624e83350c6a0c5423787431e6e184439e83290e962c123a1c3350c6a0c54308888116811d0679b89730f02251a39fc6df0dc239bc3298ef70ade13dc53847398dbe1b8473786531dee15bc58147378ade13dc53e46cd8ca61a02353c10906521cda340c56f09ee2652331c68116810f760848329020100f636f86e11cde194c77b856f1609005601e8315002a0f743088ae687bb005401e86110d4e11bc0b983dd1359192e24e87808bd3184430b8af687bb127425d874b0dbe2b04737868107b9005600a803d02f21bea00ac03d062a198c308803d002a17a40b9864a8bd3050c39c83db02e617a21edcc7d089a113c16283db0b123ccc18886cd0c6a16bc17285d50cf2147421a473982e61aee4df87d10e95005601e8739065a12743c884bb0206042436f8e6f1a8e005435d47398cc6184401e873f065a1e4408487388e7f0cb479b873d893a1e443a5810916091ce679b8179128d1cde07188508e6b185c5e746638c2200f418a873502e6198a39ac03d0c220cb4134832d0e6e0c5439a4737866616cc15f8cff05ba0a8c08187908e6b0fcc5b2473392521e0449d470983321d9a382c651197d1bee7f78f331ffd1b6e0b989ec8da7126424d89f28d7718445b246a782f22482339c4f711e1192e0bc88f2839f14940e741a9815a16f4108820f03f613cc0d480188c1b268c27b88f28bd308dc4d145699bd6087c6a64089804a02222a4c3030e1114563748ee8878b07dc14d41b7887a2172080c0e1205900f630e803d02022b3c4d3846f079e16ec561832904d100f630e8101007a06dc7e886731fca12ec36f8e6f1a8e2e643068b96836f00f47f281011d6212743e1823106420f1201ec03d036e18445c78b99096711bc1f9c49d0f850f9e27b8a94836f00f419685bb04620b6c6649005036e09a45a241b78b5612c419681b7078b16ec3c88109168d00f6080803d026b18444ee403d8202274423784b10b7627042d5837b04620b6c66489d51d9a132c16a83e714d2) (q (ReplayFast.packedGroup 6 0x5e417e8ceb122212542ba84ef150a15bc77b44ef862233945074377860e0d1c1bb83390a7a13ba2b7c65f0d0e1522277c7870ab50dde11b853d15ad0c1e1a3830715222a7c4cf8a7b02f2244475c847d0ade19447378ef706ee2a12183c3470b521bec37186bb06721a2c2c18307055e2d7a183c0e1060e160c5df8b5f094e090477b865f0ca61a1c27781448b0711f4304863916c612c419481091f82160a345c68b13d11bee591860916511b8e1a383770d751b6e3048a528d771af45c545a9868e1b6c37186bb0df6254c4b28943067216a44b484a7024216643b886050ab211347db8f7919d51bee1a386db0d761b8c0bc8b4b1f0e2e5411b84a715ae04842cc90288dc73e9c58846db93b205e447746bb868e1b6c1bb89528c37110420945f18d762e2a1fec52d00310d1e11d86e304760ff41a3853d153d0ff611d86fa83ff02e40df829b1eca0ff40ff8e9487db123c29f8e6b0be20d841f6428189460a022e0c2371239156e11b8a1c8a7b0d0c2a2855b035a0b742e0818d0a7a00622e0c57f0c99156e26f855b0c35044619f85ad17da170478d81111d451bee11c8a6c8dcf08dc55e46db9f0e3c6a1a3c23b0db6244423e86e312222ff41a38c110fe236445428aa70b320c8c158810d0b0629ec3518a3b15451b6e11d86db0dc7184c55746db863a0e6c534816d1992132c7c38a7b133e2a8c2ba837b01ca0c9423a8871154d111e2238fe28d0308dc57a45a98d0216a22cfc2cf0b3d1b663098a028b3f2dac47a8bd0807f0c742498fad007d0bb61768247112d0e7623e81370b3e0e7434e46bd8c122e5235dcad70d4f057c5ca46919d6e1b622d4c91d046e2442218c4310d7a0a147514529868616a422685290c0a156430f468b933e18244f8463995422f4431c8b628d031a0411b860915d11a06550815f14d919ce11c891c8cc708e450e4643950a18fe11b8ac68c733ec427b4205862e0812306c49f071e202a201c4810805126624c838082ef09040bb460988fa021c27b85939e7a3eaa050c6071b2204f42c986e7014117e623e900a899b0b040ad44998a460e1411680b71d79122e00280ba88df16ac2a543a3807a0f9c165c17902a304cc01e801502a21054245846f07ce0b2c1a28d910b3218742398b45021a0e8c58486a308aa2e1c544860919221e72245c61d129511be635849507ce18fc30e874b1611105630e8b8887cf187439943a38ade195421482d100ea2d12165cecd02a30e8c0998339007a00540b98f330df60ddc1f384970f0e18dc0a8839f14620b2c16889b50652190c42843e792c6279c24e864307cd0dde1af837687cf279c5ae86a717810e8e09983390c6a0e8a168c2af05a10e8e00a803d07460f9c30b896687cf0f9c1fcc4970e950f9e30b8b2485a30b442b743a38c2e2f220a8c15111cd0e7e086810b13890b2e07080e3164104ce01e8611026618745c741338c2200f400a8bcb02662d8439a82cb0db50b3618182af14750b2e7998691021a0ca43c84133807a184479b8734822b3d043ce40bf822a194201ec61d007901d615984cc807b01d40b6803c80eb02fc01e8015074601d4308846f026636442cc82cb12a2304424b89370976043436f86e10dc61b2435984291d0a10544a7844907a21a8c2458587073e24941b082af1cf6101a165c46f0596125c25d86df0dc2194c2cf83f909ee0b343518a8c826711bc7eb903707cd01d61d180bf007a0054308831b08de04cc4ab8951182233246c88497126e253c2cc807482670c6c23785f9068a126424b84bb0e961b7c37086530b3e0b3422a81328933115424c45f988de3f5c2d084bb19921b7c370875917410e8e05f846f002a0d9c24b84e907461d4481b84f689d3185c4aa43a3807a02fc25c85151b22166400a8367092e30442378617097625545a686df0dc21d2c08686c90ca62c4c7428b9f0b1e13a441342d78ca21b2430441158d923a1205fc173007b045416b8179099615d418e846f002a00f44eb8497097629a466486e1136218344ea403d807a045416b817905aa132c282831d0276178c2378015093a17e42a885370a6618e408584bb0f221b7c37083210d921acc30182f70b32105422483a3010a05a478d80be8c730c745348cc91e362c3c5cd864b169117e624e803d022a0b5c0bc84cb0aea124c23780150c4229a42d4875f0976042c37087910b3e0cb45698eff15650b5e08a846f002a05e41b384970c2e12ec36f86b9172e0e3c1e183791701045601e84b905ae04540c042cb951e18e45c941338c422c3208ac46f002a04cc08a82cb11da125c7998377097623ac47186df0dc60f4c08686c9085210542fc859911c21f2c50442cb88de0b2c24b84bb0dbe1b84329859f0d0213dc16687548597267431c89ee822b0054099846f0272127408a810b09761e4436f86e105960b4c19486531e660ddc331893f127a0f4c1c7869e8cc713dc6148a828c870aac39d4115802a04cc19c83770c6a1274237811509750dde1888c6b17da3c6c22685851e9a3eda099c3390e760aac1bb864308aa11bc24b84bb0dc610a4370859f0ca61b7c310835f0e920434099866311c20394475466388de125c25d86e10b3e194c36f874b059a26da321c8ed08aa26e4276874a86ef1cec155833908de12741bb810b09761e4437182cb065210a467c835f08aa) (ReplayFast.packedGroup 6 0x5420b0c67d026505662c48c7d0996123c0a84149827204240c38159043e086c7d7414593f63a5a098c1bf06760b042d685b71eca3f0c2718e8b031a02cc05b80d50a5e179400941199822145208ac32d1ef904467a484d51d2d034e2ce83de81a30b7474040b5808a0dc2050cea110f2165a039c0070915000e08a81b90005015e7068d8b025a34aa027c0cf1e11006e26881808007006c0b981150036000c02b80a11482184c532401b822a006c0bc804f00061a8c38483db0c6e18d41908a37131a299452c875d14b9006e08a8003003607dc0c080990926132c74484dc8037006c02bc003022a1624163855f0aca1c841228099012a015a027c003022a013c2f080230d05013e0018243022a0c6c2d2858905760fa464a81a70c420a34265867901f2150400881890baa3fa4152401b8cc62902001c00300360cd43c38a290036000c08a81730dae0aac19a87871e6e3ccc0fb8179146e23fc4c6824107e21c1452c401b822a000c0bc81731e6603ec0278f3700e63ccc4b7801b0ac602d4068891d1356139457540d1855e3d3c068830301a635ac164898c81a70cac12082af0bbe04240c38c0281a3250c4b288ef12d2042425480a9078e3adc27540b595ea2f34501815f17ad006e799896f1e9e3cdc39d83150c520ce4155811f0fc2073400d8c351aa60c0c0398241016a2b944d58aed08fa0ca481540b58fc208740c3859f131901ce5638161139101c600280f6809f2c8c08c8abc8037259448e88ef02be25a2001c115000607dc00d8b111716013c4a9847d0a522eac038800b16960abc12080730d560d04114871103522e8a039c95313b23904601407192a6029c05c89d91c822fa2027c11503ee05b404c816901a20c3c4ec80db1696063c15782410a522eac601865f09961a1c2ba82648037013c08a80030a52006c0fb8181027a1aac05c83410c5e08a429281a9016a05ac22682628037045400d800a809f000c08a80d1009e0ac41598b00809f045429480d1009e0cf408a852906360264746854103ee0c3c0c7816901b6124c0b6813b0bc20bec120825f0d0a39bc31084cb1d82005c069839908d2125477b86d8809f14a465b40038222013c5a58b8b15ae051456b813117562c4415782410e222e8c2ef895308fa03841818137064e045465881490ca2195434d868903ea152427c886504062dfc00182211739000e18182af101e0b340398071020e000c0c94131822a06bc098414582da04c635389d88223044411c8abc823305144dd4111822a046409881af0c2604420d7c31b0bc20d1425a8d910c3e15040fd824f017a084208cc119009e04540b6809902d2036c2658575026206bc5638ae905b2129c7f18684835f0acc17d816104820b640848685088e0a220b0cb5f02be2d8a08cc1570301013e02781af02c22b5c5888b8b13b205b44a9847d01c204dc19785df204a194438686b9172a12941c783c7078617f434f80a7081a04645d141af8be20586309804f809e05845d58c1113b105860888c11026308e44d5411184722bd2027c115063604445d58ad716222e2c66485bb17da0cb45ce8ba305022e542ba8475021602a477f804f02c1044608a831b035e33242dd81310ce2197c32981110ce60bfc614823915d504462d68123022a02640888168835f2bd45eb815f1799044606d831b199216ec63580fd02623c9408882ab033905160af8b2882632f441408aed09922f1a08ac347022a04c40b98a90826304540b981310cfa0512098c11502e604541a38b11035e02e41a081311716123c29e816d1756254c0ff8b4b055e09043888ba3188e040c17282cd17390b962c3843907aa0ffa0ffc347022a06bc0988b8b0a7a07fc52041af868e08dc56b4145822a0d1c5c5813182da0dda08ac347060e0454548899f155e0c440988f33058a29a45518911028a2a14601865f0ca6051c7568347152205145428109051a31f424783ad153e29a44888f331546038c2c482c5155e12a42ef83111e2e283c3c3876705ca3db433c839d1b560f8c6e14145858a0ccc12181ae82630d1c5488131066a13ba098ca7b068e2a445368f3315462a846a3865f02f2194c65f8910822b04c40a28335022a1e1c4c64145822a08dc4d54115826204542ff8115060e15bc0988f3314d231f424786810c86300c32f865309ee170208ac56f02620c44183855b066a0ef4799878702f20d3c1558145091e17d42ba8583160224c459881151805160e47f8a371e6a29621dec31116e62cfc1578241077a123c0bc897b1e662f847a185f4877b2f341de82c902f21b6c4bd43bd866a0ef22adc56f02620c1c2c182c90ab5160e0bc8f3301f61b9c2b185c101c235ac157863e835f0c443c381ae89ef1e7427b8bc28adf3cdc0984145949e1b6c47f413189b60d1c1838bab13b22c4418081311696300c32f86530ade254c070846b040e05122b7cc030cbe1a1c12082af063a132c66485751e1904c61a38307175604c40c08347007e08dc56b8a410b6606fc1608f650182079a098c9d903022e8c3cc86610852042c58884a906620c7401f823715ae33245ce80e510a204c452082ab00de3f1a183c347060e2a4419c84ef8f0e283a183c4ef067218d418344ef860e0d1c11b8ad709de14f45c544ef868e29a41bbc6bd12a50c1e1a38307091e0ddc548899f14f6))) (q (ReplayFast.packedGroup 6 0x854121c6170c222d0210ac089034e093c23985e902321a940b98668834f085408c80891822090c79b80bf0442069c19382648487085408c8f37042a046404484970e960d7c30b8243123d0856110808904c202fc0068215135e248c193c32d021611cc3c8421584c2003408c8339044202241938f330f0e0854470892d039a24aa193c261017e0c9c00682210112069c239810d0f22099217dc6171455099630b89bc84c3046419c808904ca098417d861715921e1c50942fb85f63ccc16a88df0c96246a17dc61705aa247a130c26502320ce4044849704c23ccc3c382fb0e9623e217dc2d511b6192c47e426184ca046404482fb0c52098430b82d504850bee130861712020b56239816884c3185c4a28261139509960b981198112046430e82d50442099424b874b017d099613283f906a10b5648b8151037208dc48540439732057c11b804303721cf2168c2dd2039046604482850442187430b847309722b6415481690d4a2d3408c825e83f718740fd42858c3a13a2130c4730d49085623984970e9612ec05f86df1cde3e244c14201888a06be07080e5129d05a608682d0811305e404441438c2228b2044c33d099615d418e8169011204cc664816d0f6e04d406d82fb022a18740cb411588da21c2044c33d022a05a430e8fcf063a1edc06d81b918f208842658575092e102c0d78089068e0982044cc79063a1edc7e780fd1e260b5429f84cb0a0a062c2bf81b901360e6c24985e102860cfc78d82010f7a0a1432e83eb1dae0a94003821505821fdc05d8088868f0d1c2be8351846e29ca1a3c23714fd06be7f089d4822b18740d7833d18f2132c2ba849302d2125c7e7900509761b7c73781151e363e1c26880db1fc227545c3815f15a5045601e876113a204545674341892e0de430d879084c302fc2be8ac2835f00f45c24169835e0cf429e82d50996141418e83430bc604ec534887d0a5215fc13086e51f0e40a478d8dc102d202f41da433d8c3a05b40bc8eb1021607d430b849717020de419e84430882104c38d86ce867b125c25d86df0d721b24180c41308920f0a154c617162506be30e82a9026605e40d4c1af03510aa60bc86e904a21874099809b02da05e424b840b063a06e426582d502d204d439e85750b0e161429f80db035a0c0407e857d1e261d3c19d818903960a9415482ab047e193c67c432f8d220c9624f83c885f70c9417d428d812a0a32140c49d0501089e05f8abc84430944110419384a2064a01ec39b0079024e1138092830f0c9c0c343218c7603ea18bc13f0d310c1e80180ae82a7054c6ee42fb86620cb456d42ed8c2e2e7a174c611137d0b960af8a8a85b308dc56c42d78a222b5210ec21b0ead084e11c821283fb2e940898b4c82b3127436940f386861152059c5e30686281c18980b300460d2a059c31303ee0274048828d0422142410e8012804f05641d18159004e094411080b303fa0b5c37480f31f8a185c30e8367173e07345cb42d782f202ca0fec17904bd02ce1288221004e17fc766409183fa02cc1ca80910105087605b82ec82d725d4336894481eb125c2764089a032262404440b99cd61572058c3290439009e128822102e602e40b586a30b1e0d0425c811702321ba41d180f50c0e1efc0c686a30dd2364406380b10972046408b82d7058e0684013866a85af1a8c416416b82d60944110816d0cfa05cc05c8341097204640d781170306181c3df818d03be3be40d0882681eb12241b580f503be323c20342d38b9609da144c0cb018a3e4c04b80cb051102266838d43011234ca166c61712010aee37a81bc851b07dc1898ff2851300ec1db42218442003405f863702b219a40bc824f0ec611cc1f9426986b2341a110c193017e00341108ecd04be0e8c079861d02160cb4800879084bf18747584221801a12e426d41938326088412f82690c6e0a7a134c17904cb06e40a8425f817e08840ac8617046e2aa2127c6170e8508860c98221017e00540bc8315093a093c35187631a8e39bc36f84bb08e211cc3a1424f893a19f43b18fed0f85090e11b89128443064c00680150cfa0c54334421d88da09a20c9c0bf001a18740c9836713ae19f41a884148327005430b861d035e178c33e85ab096216ec118837b1d622d34174832103264004134421b847208dc4cb4203813a033205fc0bf0406185c55f4203817e080c00689a51e662ae43088ac1062a2aec55b81cd87a6042c236849d027212ec3c886df0dc20b4c73786c90d3a07342c84203817e187455940bf817e056431b85e8817f187410180be842708ec48242038cfa07fe30b8ad8817f00f4567400d82e607fc05f861d0406185c589816d0fe230442b8800d124a2c3c57c8d9105f22c34086859905ae30a2101c03d161107fe0b980bf0c3a06a63088b14834f185c49941618c2224d2076c1e90bca3d8a05fc1610c3a05b40a881a9182205cc0d3816d02a212d409e84b9022e13a41b386071b2211cc80784970b32084c05f84890a720f4430b8b4d021a07fc25d40bf892e13a430b8b4d173e043405f8c288163060c07680b083ff18c436f41fb8c2e2d320fac617172d07361e087a6835f1ba424781ae82c305840b986e8835f31f437441a9813a0c4c6c886070a4215820d3c3170b1217cc30385710bdd064e63d843900d21abc63b416b82da) (q (ReplayFast.packedGroup 6 0x344e442f5801a26ea176c00d13b10ba6006886485b300345d442d5801a2e2a166c00d16fd0b2e0068a7a85530034591429f801a2cc2144c00d166d0a160068b1084cb003459e4263801a2cfa130c00d1559097e006899e84af00345484253801a28a2127c00d146d090e0068a62845f00344884221801a254a10ac00d12f5080e006895a83ff003449841fd801a29920fdc00d11fd07d60068bd4839b00345b141ad801a2e520d4c00d1239069e0068aec834b00345744197801a2b5a0c9c00d165105ae0068a0082c300345dc415b801a280a0acc00d17cd054e0068af482a300345574143801a2eea099c00d163504760068ade81fb07dc7318e8c810f00345d4808701fa10ec5d240fd801a2ea407e8133169a0ca420581fd0946021c5c082cf0cc218ac796811c82672e04796800d1752128c043837d175a042c337811d801a2ea420983d3087a2e7a043cb8100b22e945cb83790266276c085811d0186032c0438a42823b38ac7148db2810f00345d4817513b62e5c0438ad905b2057c5498b8d079a080a043c00d172e2ea40ba89db02f625545c08087174a12641bc810b023a38ac6d783cd023e2e341e28609152504760068ba902ea276c5d2810b17020de42628dad1c62047c7168e2f078a3d9a043c00d175210ec02cc08700b2050c5c08b9f171a0d8c08e4143801a1c4c5d4409b89061bda02cc00d175207cc0068ba9010e09bc1ea848102f625540ba89db09560f3406480c3171a2e5c0af860915b22a4c0fb80230a26083c04d8e8d0a1a3aac114805909e1021e0068ba902f625542558087173e12041ea8143079a03245c686eb172e182454980230a26083a0a1c00d010e2e7c0f98ba8810f00345d484ab010e131c1f08f5d01920eac0a9820f152504d617a822e826700340ba8ba8810f00345d4848309023db47b78c85041e00345d4848712aa120c5c68a93010e34f208ece231c4a389c08ac4fd0d2d03f60ba89da81eb182c4ed40f18c162e92075cac315a2245c1b48ad2813f027c05840bf890a098a058c3431a7d027e30a8fba81370b6c77a40938a06078c2984089801a2632026c5a707c9010e11d8aa4807f01341eb403d86323a32013c3430bc6124401383430922026c18c84d1013e03c40fb8e8d01d63dec11480931f3d009e18c84d103ee1c8c190401580b60472006c015007a00fc0b98179004e00341218161062211cc67880bf02b2010c25d86df1cde351c174400d802a003401e8f3302f205cc0ac874b02b218440d4400d802a00fc0bc81730592003401e8669049e12747ef86511cde094c38f85b3066633940ad82dd0bd20a8c1968c00807f00f401f80270285010e3088b2c807f005401f831119fe05cc0bc803d00861c5c23980e1204a194473782530c2228e2021c611120500fe01e8726801b00f400a800d053e0c44013803f026605e424784fb0bea3f7c2ba86550d1215243b28ce509a500fe3088b3a807b005400683150672010c01e878702e614f433e82fd0372125401f8a79046e02fa01fcf331e6e295c4c58781146900f600a8179062a003401e802701623f7c3288e6f01fa00fc0b980f50bce3bdc39f8131011103f60068015062a05e401e8fdf0ca239bc0b985e71a8e1b32058c6171671022630b8a5e80870b2c00a403f8c2e2bba01ec61712e9005630e803d002a069a01ec015007a05440068fc5032608c416d8cc9161a1fc44d885bb01622be200ac015007e06942398fdf0ca61b8424d84ba807f005424d8151026600f40b6831d026a33240d681970b5e11b4325874f007e0cec30884bb0dbe39bc2668a44807f184402183ce802b094401e81511f8a0dec2dd87f1096216ac11882db199200540dc848f035a357c22885f50a4a148c28c8575007e1b5407e8201204a194432a8e6f0d1205ac08a8d47011105ae2a489c081fb239449b864b129d00fe247809b007e1edc12b80db01fa3abc3fb843508be0a240f68a15068e261a01ec61d001a16840a8803d0a7a06e456a8237151d00f6006803c82a3003425c851502a23f140b581930c3a0aa20b5c61d097200340a8811704be127428a823105b616ec0fd85ab096205ac77b864b0cbe0bb43298719087201a47ef8eaf0f6e0a120b5c4b90a2a00340a88fc503fe045c12f83e7096607d20a8c61d06cd00f601e8b88822b2b0c3258ad281132d1c3258b90801b04540068089081605ac19a863502e618440e68161048626fc1888f331e6e0544085834f01f62cd408f848f01c61fdc6ad41cd82d605cc08a8089092e0734799874b049d0736308849707f206a6127874111e505ae08a861d02d6069e0d4813282d7022408a861d0c220fe44ab41198c122e6208ac115001a0d0c044861702d605cc31a81191e6624cc4de810b08e61e441948b0302620bea08cc16b001a0d0c31a8173022a022408c8617137a2ccc0e68b2a82d7187408a800d0112046401382a8822b0fe400680890c2e069c08c817312d623c408a810b081625140b583290cc218ac1a0895c834f0a1408cc53d02a1045609882cc801b069c1108119011208541888f3304c202fc00681610c222cd44df815101c60cb42478f750229098608c82151e6e046410a8f33034e1844188808904ca054416a848f04c22da2132cf33128e25cc32588f3066e1e1c48142619eea052a10ac1a70442) (ReplayFast.packedGroup 6 0x17d45c18a9d05ba01d411a810315c63b9c526427582863ccc7cb8b8304762a7212dc1430c3205fc5c1424b82f6050a11fc43d080908ae2278dda844712ac1154219890a17840798e43203212fc1c084e109be0862079c36d190a03ca10ccebd001e004412d420982ce35641018985021a262a101c10b021228d2006c00d072e07fa02dc11f003e016c160807a83833b2c001410f8c32278a010c10f047200842428237150e06e4216834516ed043e0108183021e2b34294853d029b2a1c5bc860916ed043e0c18a1703ca0df407e832302ea0f3406181c10a520d0c38a8fc501620b7c4ef8599045206d4087868f0d26194c332814d13660b3c58c414d81c2053411d8a968383285c55a8add08fa08ec12b862514d5060e0e0895f030625741018021129208ec11c890d0a5224620e0c1c10c2625220fbcf5d1bd907060bf82028307080c30c817f129103f607e8b43030618645ac418383060d7c0bd893902ea270c0e083cd16a62d440af8609158a2a0418d87148383060c1af8175138605ec07e8b4303ca285c1c3843d15f60e9413a8b54830703f45a1861316b503f60bf835e81e7161476540b386e239fc1b7408389ea092a033c3130bc60a341a180b303ee03cc503834d1d5608a40418559053615340e08209120202cc0798343051a178c503834d1d5615642a681f902fe082403386191295019e2ee80b301e60d0c14685e3140e0d3475585590a9a07dc114831301060a6c0fc817f0412088c2568067030603f4042853b08f61864472802304320f442348481129e0f4c7e289508447253430c896a841308fc14685e30686281c1a681f7045203cc059831301060a6c0e08a55047e07e40bf828d0bc60d0c503834d03ee08a407980b30626020c14d80670306088c75580fd010a082432886191cde274c5a3866d1f8a2e4a11fc28d0bc60d0c503834d01e602cc1898eab01fa0214148847f047e164c104423f816607e40bf81f70bc60d0c0798313051a281c1a680830536088c75580fd010a08fc1488619168a129c1048fe30ca10a4614685e30686281c1a681f7045203cc059831301060a6c0e08a5101e607e40bf808706860a342f18a07069a02cc1898eab01fa021423e85f90cae1adc0798343051a178c503834d01660c4c75580fd010a3eaa11fc1f902fe02cc18980f306860a342f18a07069a07dc11480830536019c0c181c10b7107e614685e30686281c1a681f7045203cc059831301060a6c03381830446070475580fd010a15642a681b50bfe07e4121823f0c320bb211fc3c10f2a08fc30c82d4847f1774253838f00463eac7b0861906961ac47e28359047e1ae4346832706520f0c089840d05210a6e01182f684af37942a44201828a368a0f3c47f205506fe12b839f16b906ae0bf8173835605cc10082a2835716b40d54173857a06fc0d582b7066a0d3c36b82dd05be05cc1d7829b018207bc0f38503036616cc00f42a38006090c0df817302d62fcc204815884c7121400141ab857e05fc00181ab08a6090c3b882018c1607f20d5c33b02f20adc1008223069e05cc0bf82dd06220a8415181bf02061b5c12181fb04a6022423f80a501c2194432d8e6f0e16324c0fe85bb003e3c4c0d58eed0aea051425742618c16098a0a8c2610c160542111c33b1f0508061118432835f08040d7892487cb0db4642850a87af37cc6fd838b1a1d0ede18c8ed0872f038c14f43918bbe17740ac438d88ee03941eb42b9857218ca1c3c4ab08761bf21a2c16d139d0c963098a0485d30f4c37742478626091c2c0827285b318641a842999976152a145c01f070d095e1cf810913cd07e60d6861903e905b60af8b78827b099c6e5854a822f0edc0cb832d05d900fe01f8018811f0bcc250408383f2023c04183970e51037e256846f0b5621fa06ec3811ee6148c2a5408b87ca095c11c83a28097000c1f48131048500061f38345096a178c00183e3027a3ad46c885990a42304400081f506a205cc08b82d906420ac4191810d06f2127c20b86d10d2a1a841458265047e15ec11d826080030f9c1f586191b22166425a85e307c6055c09e817305d206b41938359021a0de424f84170d961b3c329862d064a18341e180a705aa0e341c8818302da08841848c291846082419e80dd01be122423483d90532012c22580010c7a191c045823701550fae0018173022d0fa616c823907390f9e0b980030a290f9611b823b032d0f8e0ba800302c218640b982cc87c3000c130422f842623740ba822e8427084c1f0890a8427084c309891484270f8c4878fc504250f8e11784ad18d6242425186191226285c48381210b3202c410943e182fe08ba1edc4c504d309a46cf40b99d6602e2138c2f1005609c21ebc2af048215dc38343cf8006209a17bc31305ee1c042fd8095079102b630c8320809302b4009820f075601221e4c2dd18390f1e04e83b91eba40d2013c0b3004d0d4e251810b06a50036006896e8007003400143c5801a1f821e0c00d1e9d0ef60068efa876f003436e43b5801a2daa1d1c00d14d90e760068af286ef00344bc4369801a250a1b3c00d16010d7e0068b5686b300345a54351801a2dc21a3c00d16e50d060068bae867f00344fa433d801a2e7219bc00d17bd0cce0068bb2864f00345d14321801a2f8a18ec00d13c10bf600688ee85f7)))) (q (q (ReplayFast.packedGroup 6 0xbb41e780a506b202440d680a901420dec193832f0015028618c85610a4214b42ec85d5014212341fb40a5863216ec78d85ad024615840aa81c50a5a0a9420e81ee8123000c28a83cf013204ec2f181990e563a243908bef048e0f2407480ef05ce14dc279858d0cfe062c03b8e0b0c05022604280010301012e0258003010a1454043808903f208ec1f04089810a000c1f4404b8006021428a804b1f8a0fa2025c0850002060400182650a2a021c159816b015a042c02583e90476047c1f08da11b4a368c0138114810b000c044824305920004001808902d6021419c809102f20ddc13280e103ea129c1a7830d07c203f40d5857d06a1024631b80848113021419c8001011202441858c2081230004042808902f2000c18a8629012206ac6358f1b08121dec24a84270222070c0818f13014a039c1d1825f0202084a073c0a5046e06a40d281a701c2043c6be40a5859608dc1134091800202140448ddf05f20b74314831502f20f1408f80a505ea064c0ff828905960d9c140847f0c1208dc19483551dee0aa4113902d053e197c3308f810122036c381862b1f0a002c2f6801306f215d41b5841307a21d12052c085062a00041e28179014a0bec07f82fc814b00040428089062a047c1e28629059205e4001828101ce07341b483b5014a194435c86c900160de418040e7855e04842cc82010ee1022619c8179011207ec18a863501ce0a0412983dd049d039e0d580e6821f0de40054101865a0402073cf1b0812073c3bd4085826e04e40018391021e0c3467f808501ce05e445d811d0c16090c1a8837705923ab408482af04820c0c1ce8187192504761de8159068e1d1c10a4085821e000c162863505ce05e4042815903fa085474484250239021616281790c6a0b9c087830d19fe000c09b860b0952090c1a883771dee3a2408e865f010a163c3298147066d043e0018151025e18d419a810e825f000c09b80e7117604bc0ac8179026608540d580e1077a0d941a3412f826e22ec07380030c160cc412182c902f204cc1bb81ab01c20d4408482af048211ac0978c89031e01bc62241378002000c0b5860b02b504ce001810f81fa182c11b815281fb08dc1ce40e78006098413240d181c2038c53b40839a3e002a03ad019001500fe1b1800b8016020c16680d1170601d45be803f086e037a01fc00b01060b340688b8300ea2df43f889cf06fa03f45bd810f030600fc5c08355094e2de203ac00b010603445c182cd06fa020c0058b7901fa020c00583e3139e19b432f870300ea00fc5c0810f03060c241cd832918ce15d42518113205a036c3598667081611fc2ee82cd026e3e2c0a68361047e2dea03ac00b01062ddc0878183007e2e0418482cd01a22e0c25680750cbe194c6148b7b079a09fa03ac00b0106102c166807502ad00fe01f80e70016020c166810f0295039e0058083059a03445c180e7079a0792073c00b01060b3421e808300162dec166810f098a04cc36386550d86039c1e9843b16f9039e08781830016020c0998b0701ce11e416680d117060b0c2ba8f8d0a8a0fb416d818b1a7d04ce0058083059a03445c181b9150e08141a18237159903460058083026603f419580d116fa166c1f189cf0286211c5bd41438106002c0a140d18016020c16680d102af05d44e740d18016020c0688143807e182c5c040d18106002c5bd84a902ae04cc07e810f030603441aa8b8081a3020c0058b7b059a043c1c383cd01a104ce041800b07c6273c166810f0c162e0450b803f0d8e19447378c9302061e640a58b7d079a16cc21d8222807f002c041803f059904760cc903280eb19b43cc80fd06fa01d2041c17f00060584041860b0285020e1f1831d010603f4194810f0306000c0b0847f067208c4199902b0c6a04ca041c10f0306000c0b0847f07c60c740b9811d065a182c0a185bb066640ac16783530266197c1a086530105043e0bc800b02f60b32010c3d50a25002e0b4817b0016043c1f1816906fa008450b80fd087a10ec25b80fb074a0ac408f89df1aa9002e005861904722b82087c613001608e4571402182d205ec0104067845616ac300842e801708ec3098067153a184c00586191779002e0b4817b0306184c03a831b1f1a15d42c48587070e2c7c5d880c3113e002c07e406782da05a425683430c0a166408780670c322a6c50b8fc506fa29d40bb8a9880cf18640b4834302ba12b4302859900ce2c747e2837d176a05de45180fc821f05a44cc815d021d05b60ba8169800618640b0414d96ee2df41478b78829705d4068817f16f50346068817f16ee273c0b68acc81a3285c068817f160d03460c18479090a32fc32886551cde1b0c0688f8f0af20c6c05f84cf02fe14a42ba89cf1706095c77f8be9192603f45be80a7020616c40e5843b086208ca068c18302fe053201fca17087a3f3c01081b700ea052c32c8587087a3f3c0c18021036e01d40b48b7d07c6273c01f833120560aac157847d0bae03f45bb858b0c4d00fe7e781b7142e19642c3843d0306008403a816916fa33244e78331205605dc23e80fd16ee0f342a2853f1082062401f80d10a3e174a0b4c43d1f9e00840db861300e9052e3098b0680eb01d4125818280eb2edc0a1825b177a121450b8b1f060609d45d884791852052c0b486550aea03f421481a31f1e) (q (ReplayFast.packedGroup 6 0x13040004153897e00020a8c4830001053e37f80e981d20eb20a6c4bd0001052e0f98000829305fc00040b98002120c28c80b8828f05d4000402b80560bc42e885cb04e504960bd800081ef15ac5fb40f5824a03d2059c001098a17140594095875e092463840398072025406640bf821a02fa03ac0cb00e9020604080f6828b282c01f8a0c825f14642988f53018e04e2090c12f1a4500ce057803302423d1404441439c3234740058e2a827704ec70e412f825e387a09dce2f0016348209cc54b016221e209bc9d702122d2209ac2b1146904ce160811e8263362c0938dba823318643058a9508ce04645c7412f801638c2095c5d105a5049630c832481eb03d44ee4123801636b2090ce331a4a002c710411d9a5238940058e36806702bc81080331a29046e47d82b111f1045e05680e301ca2382070c97101c2044e59980e312650346068822e801b003464286f31c9900361ae86f3001a044c2628d2682270db41b7800500120d7428786f3001a049c0968167098a36dc704817502360a4c0f5411185b63b62080c2db0df103fe12a8d8481fb042405640f99c86020c21e837281ef28bc1578a2281e739c48068402811f07bc0f88385011d03be5c8803f170903a600b872481cf12ac63d40df829e326206ec00506e5033e2628000817f273430589ca8177351410f8d9a816b02d430980f0816b2f9430c8ba681673aa404140ad815a2754059823b133502ce00b89f7015a18644ea40ad82fe0cfa036cea70806148403640a9807602ca005c38b001501de03b8e3480b3016406e40a5819602ba04ec2e304e102462808f028007285c001408185660ac45104071802e1542033c50101690046008807080b300040bd8001087612c4033831500023f143f8823105ce032416d809108de0f3443c86970422020421d80df06fa0162048c00104620b6c237843b090a07947518f8d0b0a005c1e68f4c810b01cc04280f8811f3d74041408b8122380a02cc0590c3208ec11c8a6e80b30164075823705ca2a22040c21b043a269a03bcdb7081e397201ec0cf023616cc789401b813a006c1344017807a032c00b401380f201dc00940178636332400b4049869a08b200bc003007a12fc131831b0bea098c001803d06360f340528049002e05ec2f08ea30a8205d4011808b0102285c07d408b87f60e640078ed48103027400d83da8093000c01e84c50636332400b800302f6098c18d8ea30a82151c05f8a17055a03ec2ec851900ad005e131831b0bea000c01e84bf009231d40408595014a000c01e83cd02f6098c18d85e1011e0834200808b0a82008c2348399000e005c07b4081800600f425f8263000600f418d83cd07ca0124052800b0bc2023c01184691d461504040817501860e641058007001e005c13581e120323af435a82c102350126131831b1d46117c01e800308ae098c05280c901861b141e6856d0b7a1504231800b02f617843108a1701e6173407d82192032361c18b837f0092004c0cd8166814b000c262803c81430024008807a813b16d41344099956626c4585815f161102463978d1c8117098c402408987ae002a042c017002202ea025c263063617d201ec0030636098c01e87f71f1e1734721403d8006285c310817b01f606e4131831b1d460e1c7c78c75017e012c042803d0a3a16fc28f8175001602240d880c5041610cc08f82088113059c12e403d82fe05ec01e40859bfe0ecc1ba8c2702ea001c0028f950199012e001852d02fe285c01ec0fb004f36040d783491c09006e094812b1a0500060138003010a006c28a803d2052171c78d837b0002047c1e28dbc807b00f4042808a807b000c042851500363c6c1bd8001023e0f146de8003010a145400d80270002171c30182e7007a07841878180803702141e780270556000c042851500020b1c160804b0112006c2e780911f8a045c1f485dd0c320bb4142819704820c140a44091823e0f146db401b8112009c00180850582012c16385150002024408f83c51b7e318c04c834310fa36dc0018085004e0aac28a80010b921814226809d010e05ac190819d0476036c00d83e0813b021430c8327035a002c1c083791b6102660258027055602140008003022e0fa430c85eb05da0a140cb82410291024600180850a2a3f142d583e90ba6186421c8285067a0c141c64089804e000c04282c10a2a00042e685d10a5e078404480910462047c1e28db88123000c042851506860bbc04540898a3214cc74b8115003202741e4864d05b60492025c08500060b641ac40278006021428a800100961864176802701120d640488fc5035a0c9c08980990142024400180850a2a0264025861901120d647e28327035a0d0c01e80270a5e3d9c0c6800b1b961efc1bc8285055e3802050c00b1b960de471e8db104f6051204cc04b0c320214001851501223f1419381ad007a21f41a1808906b2000417690290b46002c1c08379065e38fc053852f0269024604280270115022601e8085004e000c28a8131011500f604283ce804f02141e78003010a145402586190112065c00082ed1f8a0c9c0fc828502620d64194802703ce0882013c0850002012c30c82ed0006145404481971f8a0c9c1ac811303f20a1404c874d007a009c34b82af06f6047c6d24089810a012c30c80010006145410b80890132) (ReplayFast.packedGroup 6 0x5a4008820f1cca14042978121014a0284628812b0002360c80180d080233a442818e64800b00040028017007600440ca83710d5205840ac815f1d22397a008c01b002e0004002803b018a026c1dd8f910a0e115c00880550736170c00b8001018202bc0038d49018a34dc00e82070059007627c8e5a8037005c00d8011000e374c0a3805b00ee001400b803b0002031404d83bb1f22001c2e985870036057c0184011800e176400e809b08ae057c0008017018a0eec008800500763e44283845d08b604940a480070bb606242c3858f0a8614dc18f829701d900760038e590036026c0af800700690046002801700763e44092801b000e01ec0c3805d003a004401ac0f70bb1004615285330a4201b42b38889002100960cd8940800f005c0038519007a0012003c005002e39dc00d81510076001c000817b006a011c116802502922bc43098ad4804b005c002803b000e051c00d8025083a00d4023822d1ba200040c989a9021636ca023c0c1002d00d600b80c10069009600b8005012239dc012845703a6057c00d8dd1000205242c380b50326065a01ece77004a057c22c815100023acc7804025800a009400b4035802e001401d80071a9d009604d8e768037005c0b58005003600040a58017000a00ec092803506e6013c26a8024806b0f5480940258d82063a00dc09b0151005e00280010036033402080171e72390a00bc0050002006c06684230cb2005c0bd8149032e390c01a8001004a409c0c94035804a000400d80cd000a108c32c801702f600c60a480b480532f743078bda8037000400d8d1c804b00040a5401b803634bc00ec0011c8d006e0928147000a00047218501003a379c031851f0a62076c701808b025a006c6bf401d817a000400e8031083202bc0028e431a6e00940288501024a051c0da85170a36392c0148061006a35fc097801f023e39b413e839b0376023433a4035809e05cc78940299b661c740148dd509f23922018c0011c8a000472180051eba1bac66a8cd7074e039c0188141038e0f640b140318002057c33b8e46803b0004715401b809e3c4c01e8172802f05840a88f6e800b005c00082b5002e00046a480310002001200bc0010062005c28c8e46802f00c40008e190036005c04980af006a0074715403580620efc00d40318002390a00ec41f00d5006e053801b0002390c0a180cd003a052c06f8ec6803b000472190270285006e0008e430286147400e801b0b8e060c1c0401d8002390c7a88142802f000435f80010286390c70c8de70dda147c0ee8007015e14c437f8035006e400c27f872d077210140a2400f801e041408382ba801f061420883cb0cf619140de81090155001e02e81d0800b050c032800f0002001400b801d0b8e001a010c08711f60ec451e401d8002380a00bc51d0556175c1c483bf024a0aac00d8c991d75003e00085bf000f3d440c140058002052c813400182b600740678153001e000421f8ec7204e05c42df80688003003c0a380cb02a6033c00e80c902b6000407f80671cda015c0038005033e397c0a7805f1f9a0fbc16080f30261000600781470196054c067801d02c203240ad8001008e14bc00b811d00ce39b400380051b2a067c23483d5003e34a46c481271b71003e067800f033a395c72c8507002d003e0a9801d02c2056c0108dcb00621abc1ea800f1b2a008c234402182a6033c00e816102b6399401180e91d760e04007802107aa3f342f08468803b0494038801d002e056c1b6805919321abc06780cb0239016603a80710002052400e801702b60db406480cf0196030c08e852b1ea2016400d856303c2173408081c10232021c309823b156101c603a815b003a0db406480b701d2053c03880190a6e033c0658125018e03ec07f8f51026304c469540c780063a242a9407182b601c203ac0cf1cae007400b80cf1cb1005e0ad8697002e3d3200ec01d1d22031c03a8e650a0a033c2e940c7829213f427f81c10a5e007441d4075803a3a4403a83ab016f033c72f407580ea031c0ce4075818e007474882671cb1007626b84d502be01d409c8eb505b602dc131801c816f01d409c80c902be3ad417382db0a12031c0ad8553019e395a03ac15710f2068c05b815b001e365409c83430bc601d42958dcb04520bcc11241a38d5e01d606781a310f202c406380748347057c2f180c902b60dbc00380051b2a067c0d1815708d1068e0ad836f001213641ef81a3083604e20d1c15b0de60eac72b419d819e01d207fce3901fe389a038c4e700e239420cdc10d021223b20ccc03f1389065e0cb86190c262f620cbc0870c162e62080c1010de1058e0b1871c832b1bcc7214193821e38aa0c3c147051503fe0058d2a8147028c07f412f82d6061c215402182d605840104001825e000204dc09b000104e609c800080db01b400040f981f20002054c0a90001063e0ca800081cf039c00040f381e600020c6cea50001062e7c68000830f08ac00041838446000209ec13d0001016602c800083030a64000409f813e0002058c0b1000105fe2a5800082f71c3c00041799a7e00020bbc37d000105d62ab800082e709b4000417184de00020b6c1a3000105ae255800082d310f40004167887600020b0c4810001057e256800082bb05c4000415b879a00020acc4c70001055e261800082ab))) (q (q (ReplayFast.packedGroup 6 0x2e00385d10069001e067800d0022059c813800b028e001c009828b023e05dc05c81208027002c008800702ce051c08f8177204e003405c8121001600440a3800d02ce005406280d701aa06341c9807e800f004400381670b8a172c005800d029205a40928147002e06341dc845f072613f4060802305d6004c00187df0032153c2968519007202840c080490042009c6ce4021804e02ec1a480f501d62b62009c03b0042004c0404023854a01342fb40219b3a35941ab810b022d005e062800782ce0044813800d02d20154092889901f6053400380210046005a010c2e30055001e00881670b960524007800709fa04940b48147019a021404f8026802f002c04b812502a205a480984690752001a008c167001a00440b4803d005e020c1c28899024a051c64c8a1900510046702834902d2059c0a4800d001600446da801b00f203140928147031a0ee477c811f072636040d78003057206842a7401182d238140948d810022049464c401182ce38140948d81006e05a401d8003020605243568125028e0d2404380210ec205dc013400b819e002c092802c8017005c012816700160e140b48011028e00a2016c025001600340b38169054e149c0598c99113100a601e8050802f059c00b402780ae02d2012c3830015005e813800a8023002c0b38dd28017003400580cf004a369c067800b004a36741a48017029205a40088dac802f003400580cf004a367400b80550292059c0b48027069204945c48b9b12a200fc0718d56804f059c0a481250b8a172c0b48058804b005c2e285cb019e002c006814902ce05a40168125004e051c014804300de010415280250066016607d800f19321ab40f1901502f202d2019c2ff00660d246f0880f050e2d9a020c00d02ce010c0b481d503ba0d6c095835705c23592014c5c50b9600340b4810b021a0104056800f05d223c447181770c1e23ca013c14702ce009c01680170b8a172c005816900b205dc168818b005200fc1d08bc880b306fc01f80fd16cd009e0b4810b021a009c0a381990159010e1a48088804f042c01680170b8a172c00582d10316051c0b38169015a00fc01340418066103c6f881291ae100ce6fc81291aed00b60928147002e17142e5800b029205a4019810b0ec202b447282d101c6062c01689da8067005c2e285cb001605240b3813702ee0b445d3818b01e1005e067800b002e36d2016c10b015a23944e883d308ee0ec401f8464804f06fc4f581770c1e27b200bc00d019e04947028083001605240b381690252360401d80371932000c03d80831c0a04a46c08037028e049400b8349010e0084085810f015a274401f8e12804304dc4a889d7173602541d88f4105ad005e00b83491725005e08588e9015a274c00b89e4801f05a400184cb01f5002e00680cf001e020c00581211002001a008c10f01dd002e0b38147003e05a400581251df1002e00680cf001e020c0b38147003e047c0088021001a020c2e5808904fa0d24044800b006602bc12a825880430034041852f0b9606cc0258121022a001a008c5c50b9604ac3a981d70221003e0b38147023e05540a680cf0182061c00a841d027e035c06a8011000602740d082b908d200840f1800f1c99008604e8469034204ac13b81e90b02071400c81c90a723992008c155029a033c0a481690042078c0084021824a033c0134011815e05242e585c503ba01fc0108f65054214e416d85690132062c30c8abe801b05a4067801106ba1bcc4bf86231b022264006815d0085004602e816900223c0c28380348043028c703401180b2033c02e8155029a008c0b48f5d02ce00440be827711321cc40208e750b02007c0b2801b03be0e4c0b78ed880230494008805d02aa05340118169008a375478490131f22175412281f705c611a473e8e64802300b4067805d1c0a05a47ae83610292059c02c812500be0dcc73a8f9104ee036c01e802102ee0042010c11b00420ac409a82e91465017e022889900360a540ef405982d200ec067814700b101760a3816907ea024406780598086226202bc10b01e901566d381231a0901467028db5054a393c10182831309010e0b3801f02d23ce4021404f8226094407280e0801735cc680800b1af1008651e8005024a059c0018087004228fc23b865507a61182023c10b017d010e0b48f5d019e006c0f6801f023e0a7473a85d4808317542b983fa803b0e9c642401b805e05a41c18043003a01041b980470846108400d401d828e3c8408f84210039010e0b4802f0c92059c0bb8383028e007c07c8f91002100be021802e808f051c08f4043828e059c145402f8706020a007c5350aa900060008db51a9634e470d8e2d1bd2145c03e821f005e003a01ec001011d00ee09280fa806306bc11d80d0800f0004018813b006a001c79c80451b06010469d8f5d015e1bcc1cd803b0a020f1c0a38125060e0334117819100e6085c11e8613013e038c0214007806a05a4003403b8002348201ac0011c9900c60188e57019e3934018d02702ce0012016c16702d23af41c084d501b9004e000852f031a117c1ca83930026036412683fc803b007406780cd06e63e4426a8dc70035007601d8f031f221354360801b8272004200bc03f05d100467488011018a005c00085010241005e7488e64802300140928e910002) (ReplayFast.packedGroup 2 0x342400e83b302ce05340048147019e001c2e88083008a36040b48f5d0b9e17240b3801f1b6a003416282bf02ea011c1ab400d801a009c13c8178801300241db80d31d7d000600581690c820002006c04f0c3206ba000c0c5029203040a380070ba2033c2e4816700b636d4013817f016207646a580530001)) (q (ReplayFast.packedGroup 1 0x5a40188d808003051c0b380010292002406780070ba236d409e80268013033c00385d102ce04cc00d40018016000406780070ba2020c0b48f91008a) (ReplayFast.packedGroup 0 0x28001000e173c265800f0096000c0b680cf0ba2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24317 : (runProg 6 (evenMask 217) (s24317,get4 s24317 0) p24317).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6271 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h24 h44 h56 h64 h72 h80 h88 h100 h103 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u76 := (R u12 Z565 12)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u55 := (R u64 (R u56 (R u24 Z2849 24) 56) 64)
  have u54 := (R u64 (R u56 (R u24 Z2855 24) 56) 64)
  have u52 := (R u64 (R u56 (R u24 Z2858 24) 56) 64)
  have u40 := (R u64 (R u56 (R u24 Z2860 24) 56) 64)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s24317 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4428,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1091,Z5305,Z1091,Z1091⟩,⟨Z2184,(R Z6010 u54 54),Z2184,Z2184⟩,⟨(R Z3258 u128 128),(R Z7700 u54 54),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4588 u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1369,(R Z5444 u100 100),Z1369,Z1369⟩,⟨(R u109 Z2356 109),Z6410,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3547⟩,⟨⟨(R Z511 u76 76),(R Z5086 u20 20),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1505 29),Z5593,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2551 113),(R Z6756 u40 40),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3868⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z5194 u20 20),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5715 u100 100),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u124 Z2976 124),(R (R Z7266 u40 40) u52 52),(R u124 Z2976 124),(R u124 Z2976 124)⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4464,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1160,(R Z5340 u20 20),Z1160,Z1160⟩,⟨Z2225,(R Z6086 u55 55),Z2225,Z2225⟩,⟨Z3319,(R Z7745 u40 40),Z3319,Z3319⟩⟩,⟨⟨Z291,(R Z4643 u103 103),Z291,Z291⟩,⟨Z1408,(R Z5483 u103 103),Z1408,Z1408⟩,⟨(R u45 Z2394 45),(R Z6518 u55 55),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3613⟩,⟨⟨(R Z562 u76 76),Z5114,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1553,Z5618,Z1553,Z1553⟩,⟨(R u113 Z2612 113),(R (R Z6858 u40 40) u54 54),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4138⟩,⟨⟨Z924,Z5220,Z924,Z924⟩,⟨(R Z1946 u40 40),Z5737,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z3023 u60 60),(R Z7347 u52 52),(R Z3023 u60 60),(R Z3023 u60 60)⟩,(R Z4272 u20 20)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4496,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1255 29),(R Z5368 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2298 45),Z6192,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3375,(R Z7789 u54 54),Z3375,Z3375⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4686,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u124 Z1448 124),Z5520,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u80 Z2474 80),(R Z6574 u44 44),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3708⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5132,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1593 93),Z5652,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2769,Z7042,Z2769,Z2769⟩,Z4170⟩,⟨⟨Z968,Z5247,Z968,Z968⟩,⟨Z1990,Z5796,Z1990,Z1990⟩,⟨(R u124 Z3081 124),(R Z7390 u54 54),(R u124 Z3081 124),(R u124 Z3081 124)⟩,Z4342⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4531,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1329,(R Z5407 u20 20),Z1329,Z1329⟩,⟨(R u109 Z2323 109),(R Z6270 u52 52),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3463,(R (R Z7824 u44 44) u54 54),Z3463,Z3463⟩⟩,⟨⟨(R u12 Z471 12),Z5060,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1487 93),(R Z5549 u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2512 113),(R (R Z6615 u40 40) u55 55),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3759⟩,⟨⟨Z750,Z5158,Z750,Z750⟩,⟨Z1712,Z5679,Z1712,Z1712⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7210 u54 54),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,Z4208⟩,⟨⟨Z1030,(R Z5272 u100 100),Z1030,Z1030⟩,⟨Z2136,Z5846,Z2136,Z2136⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7578,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,(R Z4382 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4435,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1140,(R Z5316 u20 20),Z1140,Z1140⟩,⟨Z2188,Z6022,Z2188,Z2188⟩,⟨Z3263,(R (R Z7712 u44 44) u52 52),Z3263,Z3263⟩⟩,⟨⟨(R Z269 u8 8),Z4602,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1381,Z5455,Z1381,Z1381⟩,⟨(R u109 Z2360 109),(R Z6418 u40 40),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3566⟩,⟨⟨(R u12 Z518 12),Z5090,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1510 29),Z5599,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2555 113),(R Z6798 u40 40),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3878⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5198 u20 20) u100 100),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1817 u103 103),Z5719,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u124 Z2985 124),(R (R Z7273 u44 44) u54 54),(R u124 Z2985 124),(R u124 Z2985 124)⟩,Z4250⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4470,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1195 u88 88),(R Z5347 u20 20),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2235,(R Z6146 u52 52),Z2235,Z2235⟩,⟨Z3326,(R Z7761 u54 54),Z3326,Z3326⟩⟩,⟨⟨Z320,Z4651,Z320,Z320⟩,⟨Z1412,Z5497,Z1412,Z1412⟩,⟨(R u45 Z2398 45),Z6534,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3641⟩,⟨⟨(R u12 Z568 12),Z5118,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1565 29),(R Z5627 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2616 113),(R (R Z6864 u44 44) u54 54),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4146⟩,⟨⟨Z928,(R Z5227 u103 103),Z928,Z928⟩,⟨Z1960,Z5745,Z1960,Z1960⟩,⟨(R u124 Z3030 124),(R Z7355 u44 44),(R u124 Z3030 124),(R u124 Z3030 124)⟩,(R Z4294 u20 20)⟩⟩,⟨⟨⟨Z87,Z4510,Z87,Z87⟩,⟨(R u93 Z1292 93),(R (R Z5377 u20 20) u100 100),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2306 45),(R Z6212 u52 52),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3386,(R (R Z7800 u40 40) u44 44),Z3386,Z3386⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4702,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u124 Z1457 124),Z5530,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u49 Z2490 49),(R Z6582 u54 54),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3716⟩,⟨⟨(R Z694 u16 16),(R Z5138 u100 100),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u64 (R u24 Z1624 24) 64),Z5657,(R u64 (R u24 Z1624 24) 64),(R u64 (R u24 Z1624 24) 64)⟩,⟨Z2779,(R (R Z7145 u40 40) u44 44),Z2779,Z2779⟩,Z4183⟩,⟨⟨Z979,Z5253,Z979,Z979⟩,⟨(R (R Z2002 u40 40) u55 55),Z5805,(R (R Z2002 u40 40) u55 55),(R (R Z2002 u40 40) u55 55)⟩,⟨(R u124 Z3088 124),(R Z7517 u54 54),(R u124 Z3088 124),(R u124 Z3088 124)⟩,Z4351⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4535,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1347,Z5418,Z1347,Z1347⟩,⟨(R u109 Z2328 109),(R Z6278 u55 55),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3488,(R Z7846 u54 54),Z3488,Z3488⟩⟩,⟨⟨Z491,(R Z5065 u103 103),Z491,Z491⟩,⟨(R u93 Z1491 93),(R Z5561 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2516 113),(R (R Z6634 u44 44) u54 54),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3830⟩,⟨⟨(R u80 Z758 80),(R Z5167 u103 103),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1737,Z5692,Z1737,Z1737⟩,⟨(R u49 Z2895 49),(R Z7243 u54 54),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z4214 u100 100)⟩,⟨⟨(R Z1037 u88 88),Z5280,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z2158 u44 44),Z5958,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3158,(R (R Z7606 u40 40) u52 52),Z3158,Z3158⟩,Z4387⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4442,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1145 u88 88),(R Z5327 u20 20),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2210 u44 44),Z6046,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u64 (R u56 Z3272 56) 64),(R Z7725 u54 54),(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩,⟨⟨(R u72 Z277 72),Z4615,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1386,Z5459,Z1386,Z1386⟩,⟨(R u109 Z2364 109),(R Z6434 u55 55),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3575⟩,⟨⟨Z525,Z5097,Z525,Z525⟩,⟨(R u93 Z1530 93),Z5603,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2575,(R Z6832 u44 44),Z2575,Z2575⟩,Z3883⟩,⟨⟨(R Z904 u20 20),(R Z5207 u20 20),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u45 Z1886 45),(R Z5725 u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2989,(R Z7285 u54 54),Z2989,Z2989⟩,(R Z4256 u20 20)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4479,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1199 u88 88),(R Z5354 u20 20),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2239,(R Z6156 u55 55),Z2239,Z2239⟩,⟨Z3341,(R (R Z7772 u40 40) u55 55),Z3341,Z3341⟩⟩,⟨⟨(R u72 Z328 72),Z4666,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u12 Z1419 12),Z5508,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2420 109),(R Z6546 u52 52),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3671⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z5122,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u29 Z1569 29),Z5633,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2677 u100 100) u120 120),Z6903,(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩,(R Z4152 u100 100)⟩,⟨⟨Z933,Z5236,Z933,Z933⟩,⟨Z1967,(R Z5773 u100 100),Z1967,Z1967⟩,⟨(R u124 Z3034 124),(R Z7364 u52 52),(R u124 Z3034 124),(R u124 Z3034 124)⟩,(R Z4310 u20 20)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4516 u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1307,(R Z5388 u20 20),Z1307,Z1307⟩,⟨(R u109 Z2315 109),Z6222,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3451,(R (R Z7810 u40 40) u54 54),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z440 65),Z4707,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1475 29),(R Z5534 u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2497 49),Z6594,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3724⟩,⟨⟨(R u80 Z709 80),Z5142,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5663 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2783 u120 120),(R Z7165 u54 54),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z4188⟩,⟨⟨Z986,Z5259,Z986,Z986⟩,⟨Z2083,(R Z5823 u103 103),Z2083,Z2083⟩,⟨(R u124 Z3098 124),(R (R Z7539 u40 40) u44 44),(R u124 Z3098 124),(R u124 Z3098 124)⟩,Z4368⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4548,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1354,Z5431,Z1354,Z1354⟩,⟨(R u45 Z2332 45),Z6362,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3495⟩,⟨⟨Z503,Z5071,Z503,Z503⟩,⟨(R u93 Z1495 93),Z5576,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2520 113),(R Z6662 u52 52),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3848⟩,⟨⟨(R u80 Z807 80),Z5176,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1761 u100 100),Z5700,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2934 113),Z7248,(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4224 u103 103)⟩,⟨⟨(R Z1041 u88 88),(R Z5287 u103 103),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2171,Z5980,Z2171,Z2171⟩,⟨(R Z3205 u128 128),Z7688,(R Z3205 u128 128),(R Z3205 u128 128)⟩,Z4404⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4451,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1149 24),(R Z5333 u20 20),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2215,(R Z6070 u40 40),Z2215,Z2215⟩,⟨(R u64 (R u56 Z3279 56) 64),(R (R Z7741 u40 40) u44 44),(R u64 (R u56 Z3279 56) 64),(R u64 (R u56 Z3279 56) 64)⟩⟩,⟨⟨(R u72 Z287 72),(R Z4624 u103 103),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1402,(R Z5467 u100 100),Z1402,Z1402⟩,⟨(R u45 Z2384 45),(R Z6502 u40 40),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3582⟩,⟨⟨Z557,(R Z5105 u100 100),Z557,Z557⟩,⟨(R u93 Z1534 93),(R Z5611 u100 100),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2602 113),(R Z6842 u52 52),(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R Z4126 u20 20)⟩,⟨⟨Z920,(R Z5212 u100 100),Z920,Z920⟩,⟨(R Z1920 u103 103),(R Z5731 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2999,Z7321,Z2999,Z2999⟩,(R Z4264 u20 20)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4490,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R Z5362 u20 20),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u124 Z2271 124),Z6182,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3357,(R (R Z7778 u44 44) u55 55),Z3357,Z3357⟩⟩,⟨⟨(R u72 Z334 72),Z4671,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1441,Z5514,Z1441,Z1441⟩,⟨Z2435,(R Z6556 u55 55),Z2435,Z2435⟩,Z3680⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5128 u100 100),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1583 93),Z5641,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2719 113),(R (R Z7010 u40 40) u52 52),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4163⟩,⟨⟨(R Z959 u20 20),Z5241,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1973,(R Z5781 u100 100),Z1973,Z1973⟩,⟨Z3042,(R (R Z7378 u44 44) u54 54),Z3042,Z3042⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4526,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1323,(R Z5398 u20 20),Z1323,Z1323⟩,⟨(R u109 Z2319 109),(R Z6262 u40 40),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3456,(R (R (R Z7819 u44 44) u52 52) u55 55),Z3456,Z3456⟩⟩,⟨⟨Z455,Z4732,Z455,Z455⟩,⟨(R u29 Z1483 29),Z5540,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2508 113),(R (R Z6606 u40 40) u52 52),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3738⟩,⟨⟨(R Z745 u16 16),(R Z5150 u100 100),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5670 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2828,(R Z7180 u40 40),Z2828,Z2828⟩,Z4198⟩,⟨⟨Z1023,Z5263,Z1023,Z1023⟩,⟨(R u109 Z2116 109),(R Z5837 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R u124 Z3103 124) u128 128),(R Z7543 u40 40),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩,Z4378⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z4564 u100 100),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1358,Z5437,Z1358,Z1358⟩,⟨(R u45 Z2336 45),(R Z6378 u52 52),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3503⟩,⟨⟨(R Z507 u76 76),(R Z5076 u20 20),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1500,Z5587,Z1500,Z1500⟩,⟨(R u49 Z2531 49),(R (R Z6674 u54 54) u55 55),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3856⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5185,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1770,(R (R Z5709 u100 100) u103 103),Z1770,Z1770⟩,⟨(R Z2968 u60 60),(R Z7257 u40 40),(R Z2968 u60 60),(R Z2968 u60 60)⟩,Z4231⟩,⟨⟨(R u93 Z1076 93),Z5297,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2179,(R Z6002 u44 44),Z2179,Z2179⟩,⟨Z3209,Z7695,Z3209,Z3209⟩,Z4418⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4430 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1095,Z5306,Z1095,Z1095⟩,⟨Z2185,(R Z6014 u55 55),Z2185,Z2185⟩,⟨(R Z3259 u128 128),(R (R Z7705 u40 40) u44 44),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z244,Z4594,Z244,Z244⟩,⟨Z1370,Z5447,Z1370,Z1370⟩,⟨(R u109 Z2357 109),Z6412,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3550⟩,⟨⟨Z512,(R Z5087 u20 20),Z512,Z512⟩,⟨(R u29 Z1506 29),Z5596,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2552 113),(R Z6757 u44 44),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3874⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5195 u20 20),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5716 u100 100),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2978,(R (R Z7267 u40 40) u54 54),Z2978,Z2978⟩,Z4246⟩⟩,⟨⟨⟨Z35,Z4466,Z35,Z35⟩,⟨Z1187,(R Z5341 u20 20),Z1187,Z1187⟩,⟨Z2229,Z6118,Z2229,Z2229⟩,⟨Z3320,(R (R Z7748 u44 44) u52 52),Z3320,Z3320⟩⟩,⟨⟨Z292,(R Z4644 u103 103),Z292,Z292⟩,⟨Z1409,Z5489,Z1409,Z1409⟩,⟨(R u45 Z2395 45),(R Z6520 u55 55),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3620⟩,⟨⟨(R Z563 u76 76),Z5115,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1554 29),Z5620,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2613 113),(R (R Z6859 u40 40) u55 55),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4139⟩,⟨⟨Z925,Z5221,Z925,Z925⟩,⟨(R (R Z1948 u40 40) u54 54),Z5738,(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,⟨(R u124 Z3026 124),(R Z7348 u54 54),(R u124 Z3026 124),(R u124 Z3026 124)⟩,(R Z4286 u20 20)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4506,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1281 93),(R Z5371 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2299 45),(R Z6202 u40 40),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3382,(R (R (R Z7797 u40 40) u44 44) u52 52),Z3382,Z3382⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4687,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1450,Z5521,Z1450,Z1450⟩,⟨(R u80 Z2476 80),(R Z6576 u44 44),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3710⟩,⟨⟨Z671,Z5133,Z671,Z671⟩,⟨(R u93 Z1594 93),(R Z5653 u100 100),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2770,(R Z7061 u44 44),Z2770,Z2770⟩,Z4171⟩,⟨⟨Z970,(R Z5248 u100 100),Z970,Z970⟩,⟨(R (R Z1998 u40 40) u55 55),Z5797,(R (R Z1998 u40 40) u55 55),(R (R Z1998 u40 40) u55 55)⟩,⟨(R u124 Z3082 124),(R Z7392 u55 55),(R u124 Z3082 124),(R u124 Z3082 124)⟩,Z4346⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4532,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1330,(R Z5410 u20 20),Z1330,Z1330⟩,⟨(R u109 Z2324 109),(R Z6271 u52 52),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3464,(R (R Z7825 u44 44) u54 54),Z3464,Z3464⟩⟩,⟨⟨(R u12 Z472 12),Z5061,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1488 93),(R Z5550 u100 100),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2513 113),(R (R Z6616 u40 40) u55 55),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3760⟩,⟨⟨(R u80 Z755 80),Z5159,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1723,(R Z5682 u103 103),Z1723,Z1723⟩,⟨(R (R Z2837 u103 103) u120 120),Z7216,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,Z4210⟩,⟨⟨Z1031,(R Z5275 u100 100),Z1031,Z1031⟩,⟨Z2144,Z5855,Z2144,Z2144⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7588,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,(R Z4383 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4436,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1142 u88 88),(R Z5318 u20 20),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2189,Z6024,Z2189,Z2189⟩,⟨(R u64 (R u56 Z3266 56) 64),(R (R Z7713 u44 44) u54 54),(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩,⟨⟨(R Z270 u8 8),Z4603,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1383,(R Z5456 u103 103),Z1383,Z1383⟩,⟨(R u109 Z2361 109),(R Z6426 u52 52),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3569⟩,⟨⟨(R u12 Z519 12),Z5091,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1527 93),(R Z5600 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2556 113),(R Z6799 u44 44),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3879⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5202 u20 20),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1822,Z5720,Z1822,Z1822⟩,⟨(R u124 Z2986 124),(R (R Z7274 u44 44) u55 55),(R u124 Z2986 124),(R u124 Z2986 124)⟩,Z4251⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4471,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1196 u88 88),(R Z5350 u20 20),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2236,(R Z6148 u52 52),Z2236,Z2236⟩,⟨Z3333,(R (R Z7769 u40 40) u44 44),Z3333,Z3333⟩⟩,⟨⟨(R Z321 u8 8),Z4654,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1413,Z5498,Z1413,Z1413⟩,⟨(R u109 Z2409 109),(R Z6538 u40 40),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3642⟩,⟨⟨(R u12 Z573 12),(R Z5119 u103 103),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1566 29),(R Z5630 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2617 113),(R (R Z6865 u44 44) u55 55),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4147⟩,⟨⟨Z930,Z5230,Z930,Z930⟩,⟨Z1962,Z5746,Z1962,Z1962⟩,⟨(R u124 Z3031 124),(R Z7358 u55 55),(R u124 Z3031 124),(R u124 Z3031 124)⟩,(R Z4295 u20 20)⟩⟩,⟨⟨⟨Z88,Z4511,Z88,Z88⟩,⟨(R u93 Z1293 93),(R (R Z5380 u20 20) u100 100),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2312 45),(R Z6214 u54 54),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3433,(R (R Z7801 u40 40) u44 44),Z3433,Z3433⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4703,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u29 Z1468 29),Z5531,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2492 49),(R Z6586 u55 55),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3718⟩,⟨⟨(R Z695 u16 16),Z5139,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u80 Z1638 80),Z5658,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2780,(R (R Z7146 u40 40) u52 52),Z2780,Z2780⟩,Z4184⟩,⟨⟨Z980,Z5256,Z980,Z980⟩,⟨(R Z2003 u55 55),Z5806,(R Z2003 u55 55),(R Z2003 u55 55)⟩,⟨(R u124 Z3092 124),(R Z7523 u40 40),(R u124 Z3092 124),(R u124 Z3092 124)⟩,Z4352⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4536,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1348,(R Z5421 u100 100),Z1348,Z1348⟩,⟨Z2329,Z6286,Z2329,Z2329⟩,Z3489⟩,⟨⟨Z492,Z5066,Z492,Z492⟩,⟨(R u93 Z1492 93),Z5567,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2517 113),(R (R Z6654 u52 52) u54 54),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3842⟩,⟨⟨Z776,(R Z5170 u103 103),Z776,Z776⟩,⟨Z1756,Z5693,Z1756,Z1756⟩,⟨(R u113 Z2921 113),(R Z7244 u55 55),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4218⟩,⟨⟨(R Z1038 u88 88),Z5283,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z2159 u44 44),Z5966,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u64 Z3171 64),(R (R Z7608 u40 40) u55 55),(R u64 Z3171 64),(R u64 Z3171 64)⟩,Z4394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4446,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1146,(R Z5328 u20 20),Z1146,Z1146⟩,⟨(R Z2211 u44 44),Z6058,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u64 (R u56 Z3273 56) 64),(R Z7733 u40 40),(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩,⟨⟨Z283,Z4618,Z283,Z283⟩,⟨Z1394,Z5462,Z1394,Z1394⟩,⟨(R u109 Z2365 109),Z6494,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3578⟩,⟨⟨Z531,Z5100,Z531,Z531⟩,⟨(R u93 Z1531 93),Z5606,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2589 49),(R Z6833 u52 52),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3885⟩,⟨⟨(R Z906 u20 20),Z5208,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u109 Z1905 109),(R Z5726 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2990,Z7309,Z2990,Z2990⟩,(R Z4258 u20 20)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4482 u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1200,(R Z5356 u20 20),Z1200,Z1200⟩,⟨Z2240,Z6170,Z2240,Z2240⟩,⟨Z3351,(R Z7773 u40 40),Z3351,Z3351⟩⟩,⟨⟨(R u72 Z329 72),Z4667,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u12 Z1425 12),Z5510,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2421 109),(R Z6548 u52 52),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3672⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z5125,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u93 Z1580 93),Z5636,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2708 113),(R Z6925 u44 44),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4155⟩,⟨⟨Z934,(R Z5237 u100 100),Z934,Z934⟩,⟨Z1969,(R Z5774 u100 100),Z1969,Z1969⟩,⟨(R u124 Z3035 124),(R (R Z7370 u40 40) u44 44),(R u124 Z3035 124),(R u124 Z3035 124)⟩,Z4314⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4519,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1316,(R (R Z5392 u20 20) u103 103),Z1316,Z1316⟩,⟨(R u109 Z2316 109),Z6238,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3452,(R (R Z7812 u40 40) u55 55),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z441 65),Z4708,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1476 29),Z5535,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2502 49),Z6596,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3733⟩,⟨⟨(R u80 Z710 80),Z5143,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5664 u100 100) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2784 u120 120),Z7175,(R Z2784 u120 120),(R Z2784 u120 120)⟩,(R Z4190 u20 20)⟩,⟨⟨Z988,(R Z5260 u103 103),Z988,Z988⟩,⟨(R u45 Z2084 45),(R Z5826 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z7540 u40 40) u52 52),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩,Z4370⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4550,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1355,Z5432,Z1355,Z1355⟩,⟨(R u45 Z2333 45),Z6366,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3498⟩,⟨⟨Z504,Z5072,Z504,Z504⟩,⟨(R u93 Z1496 93),Z5579,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2521 113),(R Z6664 u52 52),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3850⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5177,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R Z1762 u100 100),Z5701,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2942,(R Z7249 u40 40),Z2942,Z2942⟩,Z4226⟩,⟨⟨(R u29 Z1044 29),(R Z5291 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2176,Z5986,Z2176,Z2176⟩,⟨(R Z3206 u128 128),(R Z7689 u40 40),(R Z3206 u128 128),(R Z3206 u128 128)⟩,Z4414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4452,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1151 24),(R Z5334 u20 20),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2218,(R Z6074 u44 44),Z2218,Z2218⟩,⟨(R u64 Z3280 64),(R (R Z7742 u40 40) u52 52),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u72 Z288 72),(R Z4627 u103 103),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1404,(R Z5471 u100 100),Z1404,Z1404⟩,⟨(R u45 Z2385 45),(R Z6506 u44 44),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3589⟩,⟨⟨(R Z559 u76 76),Z5108,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1535 93),(R Z5612 u100 100),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2603 113),(R Z6849 u44 44),(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R Z4128 u20 20)⟩,⟨⟨Z921,Z5215,Z921,Z921⟩,⟨Z1924,Z5732,Z1924,Z1924⟩,⟨Z3018,(R Z7328 u55 55),Z3018,Z3018⟩,(R Z4266 u20 20)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4492,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R (R Z5363 u20 20) u100 100),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u124 Z2274 124),Z6184,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3359,(R Z7779 u44 44),Z3359,Z3359⟩⟩,⟨⟨(R Z352 u103 103),Z4672,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u124 Z1443 124),Z5515,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),Z6562,(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,Z3684⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5129,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1590 93),Z5642,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2720 113),(R (R Z7011 u40 40) u54 54),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4164⟩,⟨⟨(R Z960 u20 20),Z5242,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1974,(R Z5782 u100 100),Z1974,Z1974⟩,⟨Z3044,(R (R Z7379 u44 44) u55 55),Z3044,Z3044⟩,Z4326⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4527,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1324,(R Z5401 u20 20),Z1324,Z1324⟩,⟨(R u109 Z2320 109),(R Z6266 u44 44),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3458,(R (R Z7820 u44 44) u52 52),Z3458,Z3458⟩⟩,⟨⟨Z459,(R Z5057 u20 20),Z459,Z459⟩,⟨(R u93 Z1484 93),Z5541,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2509 113),(R (R Z6608 u40 40) u52 52),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3741⟩,⟨⟨(R Z746 u16 16),(R Z5152 u100 100),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5671 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2831,(R Z7181 u44 44),Z2831,Z2831⟩,Z4202⟩,⟨⟨Z1024,Z5266,Z1024,Z1024⟩,⟨(R u109 Z2121 109),Z5841,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R u124 Z3104 124) u128 128),(R Z7544 u40 40),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩,Z4379⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4566 u100 100),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1359,Z5438,Z1359,Z1359⟩,⟨(R u45 Z2337 45),(R Z6382 u54 54),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3505⟩,⟨⟨(R Z508 u76 76),(R Z5077 u20 20),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1501 29),(R Z5588 u100 100),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2532 49),(R Z6678 u54 54),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3857⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5186,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1774,(R Z5710 u100 100),Z1774,Z1774⟩,⟨(R Z2970 u60 60),(R Z7258 u44 44),(R Z2970 u60 60),(R Z2970 u60 60)⟩,Z4232⟩,⟨⟨(R u93 Z1077 93),Z5298,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2180,(R Z6004 u44 44),Z2180,Z2180⟩,⟨Z3211,(R Z7697 u40 40),Z3211,Z3211⟩,Z4422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4432 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1096 24),Z5312,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2186,(R Z6016 u55 55),Z2186,Z2186⟩,⟨(R Z3260 u128 128),(R (R Z7706 u40 40) u52 52),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z247,Z4595,Z247,Z247⟩,⟨Z1374,Z5449,Z1374,Z1374⟩,⟨(R u109 Z2358 109),Z6414,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3563⟩,⟨⟨(R u12 Z513 12),Z5088,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1507 29),Z5597,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2553 113),(R Z6771 u40 40),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3875⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5196 u20 20),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5717 u103 103),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u124 Z2983 124),(R Z7269 u40 40),(R u124 Z2983 124),(R u124 Z2983 124)⟩,Z4247⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4467,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1192,(R Z5345 u20 20),Z1192,Z1192⟩,⟨Z2232,Z6134,Z2232,Z2232⟩,⟨Z3321,(R (R Z7749 u44 44) u54 54),Z3321,Z3321⟩⟩,⟨⟨Z298,(R Z4648 u103 103),Z298,Z298⟩,⟨Z1410,Z5493,Z1410,Z1410⟩,⟨(R u45 Z2396 45),Z6522,(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3633⟩,⟨⟨Z564,Z5116,Z564,Z564⟩,⟨(R u29 Z1556 29),Z5623,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2614 113),(R Z6860 u40 40),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4142⟩,⟨⟨Z926,Z5222,Z926,Z926⟩,⟨Z1953,Z5741,Z1953,Z1953⟩,⟨(R u124 Z3028 124),(R Z7349 u55 55),(R u124 Z3028 124),(R u124 Z3028 124)⟩,(R Z4290 u20 20)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4507,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1286 93),(R Z5372 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2302 45),(R Z6206 u44 44),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3384,(R (R (R Z7798 u40 40) u44 44) u54 54),Z3384,Z3384⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4688,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u124 Z1452 124),(R Z5522 u100 100),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u80 Z2479 80),(R Z6578 u52 52),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3712⟩,⟨⟨(R Z692 u16 16),Z5136,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1595 93),Z5654,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2777,(R Z7064 u55 55),Z2777,Z2777⟩,Z4172⟩,⟨⟨Z971,Z5249,Z971,Z971⟩,⟨(R Z1999 u40 40),Z5801,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u124 Z3086 124),(R Z7493 u40 40),(R u124 Z3086 124),(R u124 Z3086 124)⟩,Z4347⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4533,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1331,(R Z5411 u20 20),Z1331,Z1331⟩,⟨(R u109 Z2325 109),(R Z6272 u52 52),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3465,(R (R (R Z7833 u52 52) u54 54) u55 55),Z3465,Z3465⟩⟩,⟨⟨(R u12 Z475 12),Z5062,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1489 93),Z5554,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2514 113),(R (R Z6630 u44 44) u52 52),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3763⟩,⟨⟨(R u80 Z756 80),Z5160,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1735,(R Z5686 u103 103),Z1735,Z1735⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7240 u40 40),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,Z4211⟩,⟨⟨Z1035,(R Z5277 u103 103),Z1035,Z1035⟩,⟨Z2156,Z5862,Z2156,Z2156⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7599 u52 52),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,(R Z4384 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4438 u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1143 u88 88),(R Z5320 u20 20),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2203,Z6034,Z2203,Z2203⟩,⟨(R u64 Z3267 64),(R (R Z7714 u44 44) u55 55),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R Z273 u8 8),Z4604,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1384,Z5457,Z1384,Z1384⟩,⟨(R u109 Z2362 109),(R Z6428 u52 52),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3572⟩,⟨⟨(R u12 Z522 12),(R Z5092 u100 100),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1528 93),Z5601,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2557 113),Z6829,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3880⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5203 u20 20),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1871,Z5723,Z1871,Z1871⟩,⟨(R u124 Z2987 124),(R Z7275 u44 44),(R u124 Z2987 124),(R u124 Z2987 124)⟩,Z4252⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4472,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1197 u88 88),(R Z5351 u20 20),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2237,(R Z6150 u54 54),Z2237,Z2237⟩,⟨Z3335,(R (R Z7770 u40 40) u52 52),Z3335,Z3335⟩⟩,⟨⟨(R Z323 u8 8),Z4655,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1414,Z5501,Z1414,Z1414⟩,⟨(R u109 Z2411 109),(R Z6542 u44 44),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3649⟩,⟨⟨(R u12 Z579 12),Z5120,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1567 29),(R Z5631 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u124 Z2663 124),(R Z6866 u44 44),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z4148⟩,⟨⟨Z931,Z5234,Z931,Z931⟩,⟨Z1963,Z5752,Z1963,Z1963⟩,⟨(R u124 Z3032 124),(R Z7362 u40 40),(R u124 Z3032 124),(R u124 Z3032 124)⟩,(R Z4296 u20 20)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4512,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1299 93),(R (R Z5381 u20 20) u100 100),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2313 109),(R Z6218 u55 55),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3434,(R (R (R Z7803 u40 40) u52 52) u54 54),Z3434,Z3434⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4704,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u29 Z1472 29),(R Z5532 u100 100),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2493 49),(R Z6588 u55 55),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3719⟩,⟨⟨Z696,(R Z5140 u103 103),Z696,Z696⟩,⟨(R u80 Z1644 80),Z5661,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2781 u120 120),(R (R Z7148 u40 40) u55 55),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z4186⟩,⟨⟨Z984,Z5257,Z984,Z984⟩,⟨(R u72 Z2071 72),Z5810,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u124 Z3093 124),(R Z7531 u40 40),(R u124 Z3093 124),(R u124 Z3093 124)⟩,Z4362⟩⟩,⟨⟨⟨Z139,Z4546,Z139,Z139⟩,⟨Z1352,Z5426,Z1352,Z1352⟩,⟨(R u45 Z2330 45),Z6350,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3491⟩,⟨⟨Z495,Z5067,Z495,Z495⟩,⟨(R u93 Z1493 93),Z5572,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2518 113),(R (R Z6658 u52 52) u55 55),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3843⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5172,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R Z1759 u100 100),Z5696,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2927 113),Z7245,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4219⟩,⟨⟨Z1039,Z5284,Z1039,Z1039⟩,⟨Z2161,Z5974,Z2161,Z2161⟩,⟨(R Z3183 u54 54),(R (R Z7614 u44 44) u55 55),(R Z3183 u54 54),(R Z3183 u54 54)⟩,Z4402⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4447,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1147 u88 88),(R Z5329 u20 20),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2212 u44 44),Z6062,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u64 Z3274 64),(R Z7734 u44 44),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u72 Z285 72),Z4619,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1400,Z5463,Z1400,Z1400⟩,⟨Z2382,Z6498,Z2382,Z2382⟩,Z3579⟩,⟨⟨Z551,Z5101,Z551,Z551⟩,⟨(R u93 Z1532 93),Z5607,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2590 49),(R Z6840 u40 40),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z4122⟩,⟨⟨(R Z907 u20 20),Z5209,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u109 Z1906 109),(R Z5727 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2991,(R Z7312 u40 40),Z2991,Z2991⟩,(R Z4260 u20 20)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4483 u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1203 24),(R Z5357 u20 20),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2241,Z6171,Z2241,Z2241⟩,⟨Z3352,(R (R Z7776 u44 44) u52 52),Z3352,Z3352⟩⟩,⟨⟨(R u72 Z331 72),Z4668,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z5511 u100 100),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2424 109),(R Z6550 u54 54),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3674⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z5126,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u93 Z1581 93),Z5637,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2713 113),(R Z6987 u54 54),(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z4159 u103 103)⟩,⟨⟨Z936,Z5238,Z936,Z936⟩,⟨Z1971,(R Z5777 u100 100),Z1971,Z1971⟩,⟨Z3037,(R (R Z7371 u40 40) u52 52),Z3037,Z3037⟩,Z4318⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4520,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1321,(R (R Z5395 u20 20) u103 103),Z1321,Z1321⟩,⟨(R u109 Z2317 109),Z6250,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3454,(R (R Z7813 u40 40) u55 55),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z446 65),Z4730,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1477 29),Z5536,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2506 113),(R (R Z6602 u40 40) u44 44),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3735⟩,⟨⟨Z722,Z5146,Z722,Z722⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5666 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2785,Z7177,Z2785,Z2785⟩,(R Z4192 u20 20)⟩,⟨⟨Z1018,Z5261,Z1018,Z1018⟩,⟨(R u109 Z2110 109),(R Z5830 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R Z7541 u40 40) u54 54),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩,Z4371⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4551,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1356,(R Z5433 u100 100),Z1356,Z1356⟩,⟨(R u45 Z2334 45),Z6368,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3500⟩,⟨⟨Z505,(R Z5074 u20 20),Z505,Z505⟩,⟨(R u93 Z1497 93),Z5580,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2522,(R Z6666 u52 52),Z2522,Z2522⟩,Z3854⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5181,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1763,Z5707,Z1763,Z1763⟩,⟨Z2946,(R Z7250 u44 44),Z2946,Z2946⟩,Z4227⟩,⟨⟨(R u29 Z1056 29),Z5293,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z2177,Z5996,Z2177,Z2177⟩,⟨(R Z3207 u128 128),(R Z7690 u44 44),(R Z3207 u128 128),(R Z3207 u128 128)⟩,Z4415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4462,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1153 24),(R Z5335 u20 20),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z2223,(R Z6078 u52 52),Z2223,Z2223⟩,⟨(R u64 (R u56 Z3284 56) 64),(R (R Z7743 u40 40) u54 54),(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩,⟨⟨(R u72 Z289 72),(R Z4631 u103 103),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1406,(R Z5472 u100 100),Z1406,Z1406⟩,⟨(R u45 Z2386 45),(R Z6512 u52 52),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3591⟩,⟨⟨(R Z560 u76 76),Z5110,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1536 93),(R Z5615 u100 100),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2604 113),(R (R Z6856 u40 40) u44 44),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z4130⟩,⟨⟨Z922,Z5216,Z922,Z922⟩,⟨Z1931,Z5733,Z1931,Z1931⟩,⟨(R Z3020 u60 60),(R Z7345 u40 40),(R Z3020 u60 60),(R Z3020 u60 60)⟩,(R Z4268 u20 20)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4494,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),(R Z5366 u20 20),(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,⟨(R u124 Z2280 124),Z6190,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3372,(R (R Z7782 u52 52) u54 54),Z3372,Z3372⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4675,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1444,Z5516,Z1444,Z1444⟩,⟨(R u80 Z2468 80),Z6564,(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3688⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5130 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1591 93),Z5645,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2731,(R (R Z7017 u44 44) u54 54),Z2731,Z2731⟩,Z4166⟩,⟨⟨Z962,Z5245,Z962,Z962⟩,⟨Z1975,(R Z5788 u100 100),Z1975,Z1975⟩,⟨Z3051,(R (R Z7384 u52 52) u55 55),Z3051,Z3051⟩,(R Z4330 u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4528,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1327,(R Z5403 u20 20),Z1327,Z1327⟩,⟨(R u109 Z2321 109),(R Z6267 u44 44),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3460,(R (R Z7821 u44 44) u52 52),Z3460,Z3460⟩⟩,⟨⟨(R u12 Z460 12),Z5058,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1485 93),(R Z5542 u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2510 113),(R (R Z6610 u40 40) u54 54),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3756⟩,⟨⟨(R Z747 u16 16),(R Z5155 u100 100),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5674,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2834 u103 103) u120 120),Z7185,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,Z4203⟩,⟨⟨Z1025,Z5267,Z1025,Z1025⟩,⟨(R u109 Z2122 109),Z5842,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7547 u44 44) u54 54),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩,Z4380⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4572 u100 100),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1360,Z5441,Z1360,Z1360⟩,⟨(R u45 Z2338 45),(R Z6386 u55 55),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3506⟩,⟨⟨(R Z509 u76 76),(R Z5081 u20 20),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1502 29),Z5591,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2549 113),(R Z6690 u55 55),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3861⟩,⟨⟨(R u80 Z819 80),Z5192,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1789,(R Z5711 u100 100),Z1789,Z1789⟩,⟨Z2971,(R Z7260 u54 54),Z2971,Z2971⟩,Z4234⟩,⟨⟨(R u93 Z1082 93),Z5301,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2182,(R Z6006 u52 52),Z2182,Z2182⟩,⟨(R Z3237 u55 55),(R Z7698 u44 44),(R Z3237 u55 55),(R Z3237 u55 55)⟩,Z4423⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4434,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1107 24),(R Z5313 u20 20),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2187,Z6018,Z2187,Z2187⟩,⟨(R Z3261 u128 128),(R Z7709 u40 40),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z267,Z4599,Z267,Z267⟩,⟨Z1380,(R Z5454 u100 100),Z1380,Z1380⟩,⟨(R u109 Z2359 109),Z6416,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3564⟩,⟨⟨(R u12 Z515 12),Z5089,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u29 Z1508 29),(R Z5598 u100 100),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2554 113),(R Z6772 u44 44),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3876⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5197 u20 20),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1815 u100 100),Z5718,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u124 Z2984 124),(R (R Z7272 u44 44) u52 52),(R u124 Z2984 124),(R u124 Z2984 124)⟩,Z4248⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4468,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1193,(R Z5346 u20 20),Z1193,Z1193⟩,⟨Z2233,(R Z6138 u40 40),Z2233,Z2233⟩,⟨Z3325,(R (R Z7750 u44 44) u55 55),Z3325,Z3325⟩⟩,⟨⟨Z300,Z4650,Z300,Z300⟩,⟨Z1411,Z5494,Z1411,Z1411⟩,⟨(R u45 Z2397 45),Z6526,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3639⟩,⟨⟨(R u12 Z567 12),(R Z5117 u100 100),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1564 29),Z5624,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2615 113),(R (R Z6863 u44 44) u52 52),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4143⟩,⟨⟨Z927,Z5224,Z927,Z927⟩,⟨Z1956,Z5742,Z1956,Z1956⟩,⟨(R u124 Z3029 124),(R Z7354 u40 40),(R u124 Z3029 124),(R u124 Z3029 124)⟩,(R Z4292 u20 20)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4508,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1287 93),(R (R Z5376 u20 20) u100 100),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2304 45),(R Z6210 u52 52),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3385,(R (R (R Z7799 u40 40) u44 44) u55 55),Z3385,Z3385⟩⟩,⟨⟨(R u72 Z392 72),Z4691,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u124 Z1454 124),Z5527,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R Z2482 u128 128),(R Z6580 u52 52),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3715⟩,⟨⟨(R Z693 u16 16),Z5137,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1606,(R Z5655 u103 103),Z1606,Z1606⟩,⟨Z2778,(R Z7087 u40 40),Z2778,Z2778⟩,Z4182⟩,⟨⟨Z972,Z5251,Z972,Z972⟩,⟨(R (R Z2001 u40 40) u55 55),Z5802,(R (R Z2001 u40 40) u55 55),(R (R Z2001 u40 40) u55 55)⟩,⟨(R u124 Z3087 124),(R Z7514 u40 40),(R u124 Z3087 124),(R u124 Z3087 124)⟩,Z4350⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4534,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1343,(R Z5417 u20 20),Z1343,Z1343⟩,⟨(R u109 Z2326 109),(R Z6274 u54 54),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3467,(R (R Z7835 u52 52) u54 54),Z3467,Z3467⟩⟩,⟨⟨Z478,Z5064,Z478,Z478⟩,⟨(R u93 Z1490 93),Z5558,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2515 113),(R (R Z6632 u44 44) u52 52),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3823⟩,⟨⟨(R u80 Z757 80),Z5163,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1736,Z5687,Z1736,Z1736⟩,⟨(R Z2839 u103 103),(R Z7241 u44 44),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z4212⟩,⟨⟨(R Z1036 u88 88),Z5279,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z2157 u44 44),Z5868,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7605 u40 40) u44 44),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,Z4386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4440 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1144 u88 88),(R Z5322 u20 20),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2209,Z6035,Z2209,Z2209⟩,⟨(R u64 Z3268 64),(R (R Z7718 u52 52) u54 54),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u72 Z276 72),Z4614,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1385,Z5458,Z1385,Z1385⟩,⟨(R u109 Z2363 109),(R Z6430 u54 54),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3574⟩,⟨⟨Z524,Z5096,Z524,Z524⟩,⟨(R u93 Z1529 93),Z5602,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2558 113),(R Z6831 u40 40),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3881⟩,⟨⟨Z883,(R Z5206 u20 20),Z883,Z883⟩,⟨(R u45 Z1873 45),Z5724,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u124 Z2988 124),(R Z7284 u54 54),(R u124 Z2988 124),(R u124 Z2988 124)⟩,(R Z4254 u20 20)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4478,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1198 u88 88),(R Z5352 u20 20),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2238,(R Z6154 u55 55),Z2238,Z2238⟩,⟨Z3337,(R (R Z7771 u40 40) u54 54),Z3337,Z3337⟩⟩,⟨⟨(R Z325 u8 8),Z4656,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u12 Z1416 12),Z5502,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2412 109),(R Z6544 u44 44),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3651⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z5121,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1568 29),Z5632,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u124 Z2669 124),(R Z6876 u54 54),(R u124 Z2669 124),(R u124 Z2669 124)⟩,(R Z4150 u100 100)⟩,⟨⟨Z932,Z5235,Z932,Z932⟩,⟨Z1966,(R Z5769 u100 100),Z1966,Z1966⟩,⟨(R u124 Z3033 124),(R Z7363 u44 44),(R u124 Z3033 124),(R u124 Z3033 124)⟩,(R Z4306 u20 20)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4514 u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1304,(R Z5385 u20 20),Z1304,Z1304⟩,⟨(R u109 Z2314 109),(R Z6220 u55 55),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3437,(R (R Z7806 u40 40) u52 52),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z434 65),Z4706,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1473 29),Z5533,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2494 49),Z6592,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3721⟩,⟨⟨(R u80 Z708 80),Z5141,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5662,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R Z2782 u120 120),(R (R Z7154 u44 44) u55 55),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z4187⟩,⟨⟨Z985,(R Z5258 u100 100),Z985,Z985⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),Z5816,(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨(R u124 Z3094 124),(R Z7532 u44 44),(R u124 Z3094 124),(R u124 Z3094 124)⟩,Z4366⟩⟩,⟨⟨⟨Z141,Z4547,Z141,Z141⟩,⟨Z1353,Z5429,Z1353,Z1353⟩,⟨(R u45 Z2331 45),Z6358,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3493⟩,⟨⟨Z502,Z5068,Z502,Z502⟩,⟨(R u93 Z1494 93),Z5575,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2519 113),(R (R Z6660 u52 52) u55 55),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3847⟩,⟨⟨(R u80 Z806 80),Z5173,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1760 u100 100),Z5697,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2928 113),Z7246,(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4223 u103 103)⟩,⟨⟨(R Z1040 u88 88),(R Z5286 u103 103),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2170,Z5978,Z2170,Z2170⟩,⟨Z3202,(R Z7625 u54 54),Z3202,Z3202⟩,Z4403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4450,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1148,(R (R Z5330 u20 20) u100 100),Z1148,Z1148⟩,⟨(R Z2214 u44 44),Z6066,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u64 (R u56 Z3278 56) 64),Z7739,(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩,⟨⟨(R u72 Z286 72),Z4620,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1401,(R Z5464 u100 100),Z1401,Z1401⟩,⟨(R u45 Z2383 45),Z6500,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3581⟩,⟨⟨Z556,Z5104,Z556,Z556⟩,⟨(R u93 Z1533 93),(R Z5610 u100 100),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2591 49),(R Z6841 u44 44),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z4123⟩,⟨⟨Z908,Z5211,Z908,Z908⟩,⟨(R u109 Z1917 109),(R Z5730 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2997,(R Z7313 u44 44),Z2997,Z2997⟩,(R Z4262 u20 20)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4486,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z5358 u20 20),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2269,Z6172,Z2269,Z2269⟩,⟨Z3353,(R (R Z7777 u44 44) u54 54),Z3353,Z3353⟩⟩,⟨⟨(R u72 Z332 72),Z4670,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1440,(R Z5513 u103 103),Z1440,Z1440⟩,⟨(R Z2433 u103 103),(R Z6554 u55 55),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3675⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5127,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1582 93),Z5638,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2714 113),(R (R Z7009 u40 40) u44 44),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4162⟩,⟨⟨(R Z957 u20 20),Z5240,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1972,(R Z5778 u100 100),Z1972,Z1972⟩,⟨Z3038,(R (R Z7377 u44 44) u52 52),Z3038,Z3038⟩,Z4320⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4523 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1322,(R Z5397 u20 20),Z1322,Z1322⟩,⟨(R u109 Z2318 109),Z6252,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3455,(R (R (R Z7818 u44 44) u52 52) u54 54),Z3455,Z3455⟩⟩,⟨⟨(R u65 Z447 65),Z4731,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1478 29),Z5537,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u113 Z2507 113),(R (R Z6604 u40 40) u44 44),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3737⟩,⟨⟨Z724,Z5147,Z724,Z724⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5667 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2786 u120 120),Z7178,(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z4194⟩,⟨⟨Z1019,Z5262,Z1019,Z1019⟩,⟨(R u109 Z2115 109),(R Z5831 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R Z7542 u40 40) u55 55),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩,Z4374⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4552,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1357,Z5436,Z1357,Z1357⟩,⟨(R u45 Z2335 45),(R Z6372 u40 40),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3501⟩,⟨⟨(R Z506 u76 76),(R Z5075 u20 20),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1499 93),Z5586,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2530 49),(R Z6668 u52 52),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3855⟩,⟨⟨(R u80 Z813 80),Z5182,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1765,(R Z5708 u100 100),Z1765,Z1765⟩,⟨Z2965,Z7255,Z2965,Z2965⟩,Z4230⟩,⟨⟨(R u93 Z1070 93),Z5296,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2178,(R Z5998 u40 40),Z2178,Z2178⟩,⟨(R Z3208 u128 128),(R Z7691 u52 52),(R Z3208 u128 128),(R Z3208 u128 128)⟩,Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4463,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1154 24),(R Z5339 u20 20),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2224,(R Z6082 u54 54),Z2224,Z2224⟩,⟨Z3317,(R (R Z7744 u40 40) u55 55),Z3317,Z3317⟩⟩,⟨⟨Z290,(R Z4632 u103 103),Z290,Z290⟩,⟨Z1407,Z5476,Z1407,Z1407⟩,⟨(R u45 Z2393 45),(R Z6514 u54 54),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3595⟩,⟨⟨(R Z561 u76 76),Z5113,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1552,(R Z5616 u100 100),Z1552,Z1552⟩,⟨(R u113 Z2605 113),(R (R Z6857 u40 40) u52 52),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4134⟩,⟨⟨Z923,Z5217,Z923,Z923⟩,⟨(R (R Z1945 u40 40) u54 54),Z5736,(R (R Z1945 u40 40) u54 54),(R (R Z1945 u40 40) u54 54)⟩,⟨(R Z3021 u60 60),(R Z7346 u44 44),(R Z3021 u60 60),(R Z3021 u60 60)⟩,(R Z4270 u20 20)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4495,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1254,(R Z5367 u20 20),Z1254,Z1254⟩,⟨(R (R Z2290 u76 76) u100 100),Z6191,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3373,(R (R Z7783 u52 52) u55 55),Z3373,Z3373⟩⟩,⟨⟨(R u72 Z383 72),Z4676,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u124 Z1446 124),Z5519,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u80 Z2470 80),(R Z6570 u40 40),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3707⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5131,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1592 93),Z5646,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2768,(R Z7029 u54 54),Z2768,Z2768⟩,Z4167⟩,⟨⟨Z967,Z5246,Z967,Z967⟩,⟨Z1976,(R Z5791 u103 103),Z1976,Z1976⟩,⟨(R u124 Z3080 124),(R Z7385 u52 52),(R u124 Z3080 124),(R u124 Z3080 124)⟩,(R Z4338 u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4530,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1328,(R Z5406 u20 20),Z1328,Z1328⟩,⟨(R u109 Z2322 109),(R Z6268 u44 44),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3462,(R (R (R Z7823 u44 44) u54 54) u55 55),Z3462,Z3462⟩⟩,⟨⟨(R u12 Z470 12),Z5059,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u93 Z1486 93),(R Z5546 u100 100),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2511 113),(R (R Z6614 u40 40) u55 55),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3758⟩,⟨⟨(R Z748 u16 16),(R Z5156 u100 100),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5675,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2835 u120 120),(R Z7207 u40 40),(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z4206⟩,⟨⟨Z1029,(R Z5271 u100 100),Z1029,Z1029⟩,⟨Z2133,Z5845,Z2133,Z2133⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7559 u54 54),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩,(R Z4381 u100 100)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4584 u100 100),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1368,Z5443,Z1368,Z1368⟩,⟨(R u45 Z2339 45),Z6406,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3546⟩,⟨⟨Z510,(R Z5083 u20 20),Z510,Z510⟩,⟨(R u29 Z1503 29),Z5592,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2550 113),(R Z6694 u55 55),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3866⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z5193 u20 20),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1811,(R Z5712 u100 100),Z1811,Z1811⟩,⟨(R u124 Z2973 124),(R (R Z7265 u40 40) u44 44),(R u124 Z2973 124),(R u124 Z2973 124)⟩,Z4235⟩,⟨⟨(R u93 Z1083 93),Z5302,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2183,(R Z6008 u52 52),Z2183,Z2183⟩,⟨Z3254,(R Z7699 u52 52),Z3254,Z3254⟩,Z4426⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24317 ok24317)
