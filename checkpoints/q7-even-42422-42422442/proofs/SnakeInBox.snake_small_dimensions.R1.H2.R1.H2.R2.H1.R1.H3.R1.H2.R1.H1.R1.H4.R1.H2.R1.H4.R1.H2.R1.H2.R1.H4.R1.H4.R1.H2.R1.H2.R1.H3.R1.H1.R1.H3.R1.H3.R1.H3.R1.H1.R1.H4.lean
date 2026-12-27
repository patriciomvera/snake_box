import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s37754 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424537) (lf 8707836070477622345764) (lf 57349)) (node (lf 1035927981061849222) (lf 12885426216) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 614467) (lf 7379562420672666271798) (lf 614467) (lf 614467)) (node (lf 1843421) (lf 1130533263338471512) (lf 1843421) (lf 1843421))) (node (node (lf 9195012228) (lf 3195219) (lf 1044953873154637912) (lf 9195012228)) (node (lf 91277957943850287122169894) (lf 138551887888456) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15772246155) (lf 1044920334828765192) (lf 15772246155) (lf 15772246155)) (node (lf 15638241481) (lf 7674638242969750470664) (lf 15638241481) (lf 15638241481))) (node (node (lf 14161436819) (lf 3473791) (lf 14161436819) (lf 14161436819)) (node (lf 134702322458773) (lf 1144001175226744862) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564368533) (lf 1130494775867523092) (lf 14564368533) (lf 14564368533)) (node (lf 15638077617) (lf 7674512145478718750734) (lf 15638077617) (lf 15638077617))) (node (node (lf 10478164998020038606860) (lf 95662746656814) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056347) (lf 1144026463994478632) (lf 2056347) (lf 2056347)) (node (lf 778323) (lf 1130537658029604902) (lf 778323) (lf 778323)) (node (lf 7852597337) (lf 6493992586751244533782) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 1335443) (lf 3309861) (lf 972878685722574886) (lf 1335443)) (node (lf 7181033515) (lf 116559775957036) (lf 7181033515) (lf 7181033515)) (node (lf 47834058006599) (lf 7822338327135587500096) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892515) (lf 1108015261108060268) (lf 1892515) (lf 1892515))) (node (node (lf 1155085) (lf 3375457) (lf 8560262136579375169606) (lf 1155085)) (node (lf 8781505959783715651750) (lf 139652204838996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15906611405) (lf 1130493675819008012) (lf 15906611405) (lf 15906611405)) (node (lf 13429720636300764741676) (lf 8560226073697495678984) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 117108525670533) (lf 12885450816) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957927) (lf 7527091324072197799966) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215052822) (lf 1130500273559961622) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389566579) (lf 9076536752677232869390) (lf 8389566579) (lf 8389566579))) (node (node (lf 8191210140077751713934) (lf 918839882200670272) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685058205) (lf 6715425585324827770924) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956932425629850) (lf 1130534360165761072) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16980549869) (lf 1062950677196406806) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 11074183301) (lf 3309873) (lf 9076861025044543668262) (lf 11074183301)) (node (lf 33538124849165) (lf 100067638165556) (lf 33538124849165) (lf 33538124849165)) (node (lf 57729796874311) (lf 9298113888429124780108) (lf 57729796874311) (lf 57729796874311)) (node (lf 1941733) (lf 828740405888663560) (lf 1941733) (lf 1941733))) (node (node (lf 918820095354028164) (lf 3342697) (lf 9003056061838852423768) (lf 918820095354028164)) (node (lf 11879702701) (lf 6641602571436743295004) (lf 11879702701) (lf 11879702701)) (node (lf 53331750412361) (lf 1130533258238197772) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 7969660049559096819724) (lf 1957999) (lf 1957999))) (node (node (lf 47832446984211) (lf 15033172035) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653869361651826838) (lf 783720896249823272) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191327264458147414166) (lf 1130512369127571492) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135041812513980596) (lf 7674737325460087685134) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1368227) (lf 10469310492) (lf 1368227) (lf 1368227)) (node (lf 8523341855) (lf 7822338316140471222316) (lf 8523341855) (lf 8523341855)) (node (lf 16980353237) (lf 138004682702958) (lf 16980353237) (lf 16980353237)) (node (lf 2072801) (lf 8707610890496253411364) (lf 2072801) (lf 2072801)))) (node (node (node (lf 11208302727) (lf 3506497) (lf 8560262124484747264048) (lf 11208302727)) (node (lf 6936768500368374268044) (lf 123157516910646) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119310502125705) (lf 698140414741495816) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040927463) (lf 7305649318299359805448) (lf 16040927463) (lf 16040927463))) (node (node (lf 783713206178758790) (lf 3424633) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64324987297813) (lf 9371810766343270563868) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309215443) (lf 1130512367651176462) (lf 16309215443) (lf 16309215443)) (node (lf 16040960233) (lf 7969786150348663422988) (lf 16040960233) (lf 16040960233))) (node (node (lf 1543675913) (lf 819744752982736926) (lf 1543675913) (lf 1543675913)) (node (lf 417835) (lf 954862082686615592) (lf 417835) (lf 417835)) (node (lf 6510288969) (lf 1130500274633703462) (lf 6510288969) (lf 6510288969)) (node (lf 113039213249465437307715638) (lf 7305649324896429572116) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 1368103) (lf 95668115193886) (lf 1368103) (lf 1368103)) (node (lf 1441187619047702576) (lf 9371846805035894243374) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101321431) (lf 1130537660177088582) (lf 15101321431) (lf 15101321431)) (node (lf 3514795) (lf 1098979475154960420) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 90119) (lf 3440925) (lf 8781713118765142343716) (lf 90119)) (node (lf 57727112241189) (lf 14227767336) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758963845) (lf 900819986267308086) (lf 13758963845) (lf 13758963845)) (node (lf 1843409) (lf 1130538760896692312) (lf 1843409) (lf 1843409))) (node (node (lf 13422895238) (lf 3391829) (lf 1108004267937939544) (lf 13422895238)) (node (lf 97318524510351) (lf 117661435084876) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928820162573) (lf 1071941932593037320) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449960491) (lf 891813890416492552) (lf 7449960491) (lf 7449960491))) (node (node (lf 3556941843) (lf 10469531676) (lf 3556941843) (lf 3556941843)) (node (lf 9002839869819446395028) (lf 7822194193255813709854) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443416725) (lf 138001058529300) (lf 16443416725) (lf 16443416725)) (node (lf 7986913395) (lf 7969669057857863204878) (lf 7986913395) (lf 7986913395))) (node (node (lf 12684861581) (lf 819754099167117364) (lf 12684861581) (lf 12684861581)) (node (lf 4362575901) (lf 1144030862041055272) (lf 4362575901) (lf 4362575901)) (node (lf 1810635) (lf 138001058758704) (lf 1810635) (lf 1810635)) (node (lf 2056315) (lf 8560027923010472411158) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1409359877) (lf 3227943) (lf 1098979475289178150) (lf 1409359877)) (node (lf 11745452171) (lf 139649520484396) (lf 11745452171) (lf 11745452171)) (node (lf 98531217821735768159698950) (lf 954868679756595264) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876069) (lf 1130537662861443182) (lf 1876069) (lf 1876069))) (node (node (lf 9887652997285959254020) (lf 3514795) (lf 8707908146763358076998) (lf 9887652997285959254020)) (node (lf 8781505959233624260750) (lf 138553498501216) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028331806791) (lf 1130500272888872972) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104127639757) (lf 8560262102494514708488) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 954848892909928580) (lf 13691543628) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802102669479) (lf 900806792127774750) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610110881991) (lf 936833944711200790) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566517) (lf 7969741115451901263886) (lf 8389566517) (lf 8389566517))) (node (node (lf 15101075613) (lf 918844280247222339) (lf 15101075613) (lf 15101075613)) (node (lf 16980091037) (lf 7527091331768779194412) (lf 16980091037) (lf 16980091037)) (node (lf 8389402717) (lf 1130538758212337712) (lf 8389402717) (lf 8389402717)) (node (lf 14093884496544902529118) (lf 7969930271034297679894) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1006706695) (lf 3424565) (lf 1044936280431722544) (lf 1006706695)) (node (lf 90673421238059478307651620) (lf 12080234548) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729259986953) (lf 9372081008709192351820) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876133) (lf 6493920521460625080328) (lf 1876133) (lf 1876133))) (node (node (lf 918828892453707908) (lf 3162479) (lf 9003074085033454960744) (lf 918828892453707908)) (node (lf 1466419) (lf 783712102304301084) (lf 1466419) (lf 1466419)) (node (lf 1513254010252525640) (lf 1130537656284774412) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 69826438291503) (lf 8559964867118130970636) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 118208171532435) (lf 17046683715) (lf 118208171532435) (lf 118208171532435)) (node (lf 105565532897460) (lf 900814488306286632) (lf 105565532897460) (lf 105565532897460)) (node (lf 9076798001593970114710) (lf 1130522264732368932) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135041811574325428) (lf 8560226076996030562318) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 29140078370853) (lf 100066027552796) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114341567) (lf 1135001672419491884) (lf 17114341567) (lf 17114341567)) (node (lf 16980353181) (lf 138005219573878) (lf 16980353181) (lf 16980353181)) (node (lf 139654889996480) (lf 7305703376888051138596) (lf 139654889996480) (lf 139654889996480)))) (node (node (node (lf 13355835527) (lf 3211591) (lf 9076861030542101807152) (lf 13355835527)) (node (lf 8707709974640019669132) (lf 112163071557696) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027399305) (lf 747682759421771784) (lf 14027399305) (lf 14027399305)) (node (lf 16577847527) (lf 8707601867903835865096) (lf 16577847527) (lf 16577847527))) (node (node (lf 95668115988614) (lf 3187075) (lf 95668115988614) (lf 95668115988614)) (node (lf 101716973740197) (lf 9371864809538799108124) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327403610133) (lf 1130522263255973902) (lf 64327403610133) (lf 64327403610133)) (node (lf 16040927441) (lf 1062950676525318156) (lf 16040927441) (lf 16040927441))) (node (node (lf 153937533648916) (lf 1134993975838007326) (lf 153937533648916) (lf 153937533648916)) (node (lf 1548459) (lf 900819985864507432) (lf 1548459) (lf 1548459)) (node (lf 119311441764553) (lf 1130512369261789222) (lf 119311441764553) (lf 119311441764553)) (node (lf 140204310323415) (lf 7969786154746709934100) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 88858040197222780681601030) (lf 109961766567966) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953575609) (lf 9371864819434403758126) (lf 12953575609) (lf 12953575609)) (node (lf 14967038111) (lf 1044949473161969744) (lf 14967038111) (lf 14967038111)) (node (lf 3227913) (lf 8560181053094384680996) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1138821) (lf 3408159) (lf 7305703377987562766374) (lf 1138821)) (node (lf 26940786647049) (lf 17046683688) (lf 26940786647049) (lf 26940786647049)) (node (lf 15369674957) (lf 9298077847537477845046) (lf 15369674957) (lf 15369674957)) (node (lf 843843) (lf 1130534363923857512) (lf 843843) (lf 843843))) (node (node (lf 5033287691) (lf 3408215) (lf 1108013064030961768) (lf 5033287691)) (node (lf 131403519221927) (lf 14227767374) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912724082829) (lf 1107970729612066824) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943819) (lf 1062950676256882696) (lf 16040943819) (lf 16040943819))) (node (node (lf 5704491029) (lf 11544059948) (lf 5704491029) (lf 5704491029)) (node (lf 65424633258007) (lf 7379481342685233922078) (lf 65424633258007) (lf 65424633258007)) (node (lf 48934106488855) (lf 1044920335634071572) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577896691) (lf 6493992582353198022670) (lf 16577896691) (lf 16577896691))) (node (node (lf 10551816850382935736334) (lf 954862087988478004) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8389107765) (lf 6715398563727063498796) (lf 8389107765) (lf 8389107765)) (node (lf 1827019) (lf 1130517867491098672) (lf 1827019) (lf 1827019)) (node (lf 2089211) (lf 828753600967917590) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2483200005) (lf 3375405) (lf 7969930279830390702118) (lf 2483200005)) (node (lf 1417261) (lf 109962840309806) (lf 1417261) (lf 1417261)) (node (lf 127008023044231) (lf 9371909865326282195008) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852630117) (lf 5460866824533992112136) (lf 7852630117) (lf 7852630117))) (node (node (lf 95118293049483) (lf 3228003) (lf 8781623070961850581072) (lf 95118293049483)) (node (lf 35737416622121) (lf 6641539521041959993372) (lf 35737416622121) (lf 35737416622121)) (node (lf 61028197556239) (lf 1130512367516958732) (lf 61028197556239) (lf 61028197556239)) (node (lf 15906676909) (lf 9076770936559321677832) (lf 15906676909) (lf 15906676909))) (node (node (lf 1237015) (lf 639043) (lf 1237015) (lf 1237015)) (node (lf 135801968418967) (lf 7822338308443889827870) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441649815) (lf 1071941933532561430) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664576213) (lf 8560081961807954444302) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 123158188507292) (lf 1144026466477916236) (lf 123158188507292) (lf 123158188507292)) (node (lf 4362592303) (lf 9297978762848117375020) (lf 4362592303) (lf 4362592303)) (node (lf 6241820701) (lf 138002669437008) (lf 6241820701) (lf 6241820701)) (node (lf 17114783983) (lf 8707908120375079010326) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1543626759) (lf 3359035) (lf 7674737344151785357360) (lf 1543626759)) (node (lf 95119232770189) (lf 138550545711156) (lf 95119232770189) (lf 95119232770189)) (node (lf 57730333745161) (lf 9298122900026426048596) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274567) (lf 8707529810309797806088) (lf 7047274567) (lf 7047274567))) (node (node (lf 43432789794823) (lf 3309935) (lf 43432789794823) (lf 43432789794823)) (node (lf 12148170899) (lf 7527082315773431414812) (lf 12148170899) (lf 12148170899)) (node (lf 15101206733) (lf 1130485979371716622) (lf 15101206733) (lf 15101206733)) (node (lf 17114718443) (lf 7674584201973245181964) (lf 17114718443) (lf 17114718443))) (node (node (lf 118209782210711) (lf 864780749122306076) (lf 118209782210711) (lf 118209782210711)) (node (lf 516157) (lf 963864884028997672) (lf 516157) (lf 516157)) (node (lf 6510288983) (lf 1130533259848810532) (lf 6510288983) (lf 6510288983)) (node (lf 7986896951) (lf 9076770939857856561166) (lf 7986896951) (lf 7986896951))) (node (node (lf 88255274414894044026257412) (lf 10469621788) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819226783) (lf 7527091332868290822190) (lf 12819226783) (lf 12819226783)) (node (lf 8523620447) (lf 1130522267014070342) (lf 8523620447) (lf 8523620447)) (node (lf 3219847) (lf 9002803831672416895012) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7305658333200028598407) (lf 3244363) (lf 1071965575314260038) (lf 7305658333200028598407)) (node (lf 61026184060967) (lf 123158187999296) (lf 61026184060967) (lf 61026184060967)) (node (lf 119311039013001) (lf 101165472743432) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577781927) (lf 828753600028393480) (lf 16577781927) (lf 16577781927))) (node (node (lf 3422724115) (lf 3416479) (lf 3422724115) (lf 3422724115)) (node (lf 134702322573461) (lf 9298113862040845713436) (lf 134702322573461) (lf 134702322573461)) (node (lf 12544308436063486623764) (lf 1130533258372415502) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16040730801) (lf 7969930265536739541004) (lf 16040730801) (lf 16040730801))) (node (node (lf 237595) (lf 139646432993320) (lf 237595) (lf 237595)) (node (lf 1564843) (lf 1144014369366392872) (lf 1564843) (lf 1564843)) (node (lf 123159866687700) (lf 1130522264866586662) (lf 123159866687700) (lf 123159866687700)) (node (lf 1144050111280365782) (lf 1044936278552674324) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 88859811120685952352403462) (lf 117658348077086) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953559225) (lf 9371900848231422787630) (lf 12953559225) (lf 12953559225)) (node (lf 12986944728738600517712) (lf 1071971070926241872) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195149) (lf 9076689887159191650340) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204359) (lf 3522847) (lf 8781442903887011250214) (lf 1204359)) (node (lf 10920940892388331929608) (lf 105564659515436) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 125358017413252) (lf 1144014369366589494) (lf 125358017413252) (lf 125358017413252)) (node (lf 1990885) (lf 1130534364192292972) (lf 1990885) (lf 1990885))) (node (node (lf 11476787339) (lf 3359067) (lf 7969930297422576746566) (lf 11476787339)) (node (lf 131403384971407) (lf 17046683726) (lf 131403384971407) (lf 131403384971407)) (node (lf 14832771277) (lf 1130484879725854732) (lf 14832771277) (lf 14832771277)) (node (lf 1941613) (lf 7969885227341442498568) (lf 1941613) (lf 1941613))) (node (node (lf 99516339626131) (lf 12080144436) (lf 99516339626131) (lf 99516339626131)) (node (lf 11437512784544503578662) (lf 7527082316872943042590) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103367511432038939215151174) (lf 1130493676490096662) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880243) (lf 7969732108252646506510) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671546511) (lf 1135006073083625524) (lf 10671546511) (lf 10671546511)) (node (lf 12953559221) (lf 7822203208151649861676) (lf 12953559221) (lf 12953559221)) (node (lf 2056403) (lf 1130531061630828592) (lf 2056403) (lf 2056403)) (node (lf 14020088513050675347516) (lf 891813891356016662) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1122437) (lf 3506479) (lf 8707836071577133973542) (lf 1122437)) (node (lf 59926403964941) (lf 117659421818926) (lf 59926403964941) (lf 59926403964941)) (node (lf 1035945575462789254) (lf 1144024264971239496) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16443580645) (lf 8559919828922833928200) (lf 16443580645) (lf 16443580645))) (node (node (lf 112710479093893) (lf 3178857) (lf 9003056057440805912656) (lf 112710479093893)) (node (lf 1369129474381430828) (lf 900805692213231644) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 100949364644900102929465358) (lf 1130522263121756172) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127590605) (lf 9076842994153359736840) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5838725143) (lf 14362632278) (lf 5838725143) (lf 5838725143)) (node (lf 7010591510958326464662) (lf 1134993975838097438) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068487) (lf 1130500274499485732) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104664461493) (lf 1044936278150021134) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 319523) (lf 139646433083459) (lf 319523) (lf 319523)) (node (lf 4228309023) (lf 7527172396562072010796) (lf 4228309023) (lf 4228309023)) (node (lf 15101305045) (lf 138004280049768) (lf 15101305045) (lf 15101305045)) (node (lf 17114833089) (lf 7305658340891777351716) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 4764917767) (lf 3350935) (lf 7969930285327948841008) (lf 4764917767)) (node (lf 130304007577765) (lf 112162400469046) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490512009) (lf 1130480481410842632) (lf 13490512009) (lf 13490512009)) (node (lf 7449927719) (lf 8559964864919107715080) (lf 7449927719) (lf 7449927719))) (node (node (lf 9961593105863866925062) (lf 3252619) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16308920467) (lf 7527091322972686172188) (lf 16308920467) (lf 16308920467)) (node (lf 102158438002440724053245970) (lf 1130494775464869902) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17114718383) (lf 7969741114352389636108) (lf 17114718383) (lf 17114718383))) (node (node (lf 963870386419851410) (lf 963856087936163868) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 516147) (lf 95662746484776) (lf 516147) (lf 516147)) (node (lf 6510288981) (lf 1130537657895387172) (lf 6510288981) (lf 6510288981)) (node (lf 69826975260727) (lf 828744804740546580) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1026919682631049378) (lf 138548935098396) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1581121) (lf 864786791201767470) (lf 1581121) (lf 1581121)) (node (lf 6376054815) (lf 1130533262130511942) (lf 6376054815) (lf 6376054815)) (node (lf 3350935) (lf 972878685588357156) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4899020805) (lf 3457359) (lf 1044949475108126800) (lf 4899020805)) (node (lf 61026049810447) (lf 13422411848) (lf 61026049810447) (lf 61026049810447)) (node (lf 5302231115) (lf 936833943771676680) (lf 5302231115) (lf 5302231115)) (node (lf 7047258185) (lf 8707610875103090622472) (lf 7047258185) (lf 7047258185))) (node (node (lf 12013707411) (lf 3359103) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 864777994169024542) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443416787) (lf 1107970730014720014) (lf 16443416787) (lf 16443416787)) (node (lf 1941713) (lf 8707908114877520871436) (lf 1941713) (lf 1941713))) (node (node (lf 1269907) (lf 810742495423397932) (lf 1269907) (lf 1269907)) (node (lf 1466523) (lf 963880277192015912) (lf 1466523) (lf 1466523)) (node (lf 778333) (lf 1130533259983028262) (lf 778333) (lf 778333)) (node (lf 1144050110474928310) (lf 8707836061681529323540) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 127005875298439) (lf 11543085096) (lf 127005875298439) (lf 127005875298439)) (node (lf 12953526449) (lf 7896125296833490157620) (lf 12953526449) (lf 12953526449)) (node (lf 1585320401323098192) (lf 1130538760359821392) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3244303) (lf 8781587017975575740452) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 90117) (lf 3473689) (lf 8781623046772594769956) (lf 90117)) (node (lf 8486322024707295297670) (lf 13422362664) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 680003) (lf 7527136373262611120182) (lf 680003) (lf 680003)) (node (lf 15101272273) (lf 1071975468972752984) (lf 15101272273) (lf 15101272273))) (node (node (lf 109960357789828) (lf 3277139) (lf 1062968271664152664) (lf 109960357789828)) (node (lf 91277957943850287122169870) (lf 139651399532616) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128656552321162) (lf 1130531058946473992) (lf 128656552321162) (lf 128656552321162)) (node (lf 128108541542600) (lf 7969786148149640167432) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7748434236364146507923) (lf 3506559) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6936804533563976614036) (lf 6641602572536254922782) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704738771093) (lf 792718756500865044) (lf 134704738771093) (lf 134704738771093)) (node (lf 1712305) (lf 6051207674188580175886) (lf 1712305) (lf 1712305))) (node (node (lf 10537312397) (lf 954858784151855150) (lf 10537312397) (lf 10537312397)) (node (lf 9224227824150015983770) (lf 117653516173352) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 104576584825608356753915930) (lf 1107976778201088038) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 206716105818200) (lf 828752501456273430) (lf 206716105818200) (lf 206716105818200)))) (node (node (node (lf 729663413244969092) (lf 3326245) (lf 1044936279760633894) (lf 729663413244969092)) (node (lf 11745468587) (lf 117659287601196) (lf 11745468587) (lf 11745468587)) (node (lf 98530627489893313900199942) (lf 7896125303430559924288) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990891) (lf 1108015258960576620) (lf 1990891) (lf 1990891))) (node (node (lf 24740957888523) (lf 3408225) (lf 8707836089169320017990) (lf 24740957888523)) (node (lf 8781442908838841073806) (lf 123159664394326) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14832738445) (lf 747682759690207244) (lf 14832738445) (lf 14832738445)) (node (lf 16980484331) (lf 8707800026287440527368) (lf 16980484331) (lf 16980484331))) (node (node (lf 117110136348821) (lf 13422362659) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015777091751) (lf 819741998834958366) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441748167) (lf 101165472858134) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727329415221) (lf 6494001589552452780046) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12953313437) (lf 1135012670153392192) (lf 12953313437) (lf 12953313437)) (node (lf 16980091061) (lf 7527082324569524437036) (lf 16980091061) (lf 16980091061)) (node (lf 1810525) (lf 1098975076504469552) (lf 1810525) (lf 1810525)) (node (lf 9335178535360133824700) (lf 1098979474215436310) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1220741) (lf 3277107) (lf 891813893100847152) (lf 1220741)) (node (lf 59927477723173) (lf 105565196386356) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535120453641) (lf 9371900864724097204300) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676901) (lf 7674485120582419595272) (lf 15906676901) (lf 15906676901))) (node (node (lf 918828891447050372) (lf 3178861) (lf 8781713147352444665944) (lf 918828891447050372)) (node (lf 12953460911) (lf 7527046286976412385308) (lf 12953460911) (lf 12953460911)) (node (lf 53331750395977) (lf 1071941932861472780) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438324303) (lf 6124994649384040972300) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 47832447049751) (lf 16912769148) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653868811560468630) (lf 810742494416699432) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571222) (lf 936838892849070116) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135041812513849524) (lf 7969885230639977381902) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1400995) (lf 94568469331996) (lf 1400995) (lf 1400995)) (node (lf 12953575607) (lf 9298077842039919706156) (lf 12953575607) (lf 12953575607)) (node (lf 14832803997) (lf 134152767889524) (lf 14832803997) (lf 14832803997)) (node (lf 2072769) (lf 9002758795676143108132) (lf 2072769) (lf 2072769)))) (node (node (node (lf 13355786375) (lf 3522881) (lf 8707836077074692112432) (lf 13355786375)) (node (lf 8707709976289488486564) (lf 138550679928886) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128106595147913) (lf 1130485978969063432) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577798375) (lf 7674584199774221926408) (lf 16577798375) (lf 16577798375))) (node (node (lf 86871016292486) (lf 3449251) (lf 86871016292486) (lf 86871016292486)) (node (lf 11363716799950764785700) (lf 7822338307344378200092) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 14430134419) (lf 936833944174329870) (lf 14430134419) (lf 14430134419)) (node (lf 1958125) (lf 8781442889593360089100) (lf 1958125) (lf 1958125))) (node (node (lf 5972877333) (lf 918823944785068062) (lf 5972877333) (lf 5972877333)) (node (lf 94905178124558540946620442) (lf 1008905279020367912) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 794713) (lf 101166211096614) (lf 794713) (lf 794713)) (node (lf 140204310421719) (lf 7674584206371291693076) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 30239724216359) (lf 98966650126366) (lf 30239724216359) (lf 30239724216359)) (node (lf 175926223028272) (lf 918829986730311726) (lf 175926223028272) (lf 175926223028272)) (node (lf 17114603743) (lf 1107994370387132486) (lf 17114603743) (lf 17114603743)) (node (lf 3547567) (lf 1107986674409717796) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548871) (lf 3490077) (lf 9076861023945032040484) (lf 548871)) (node (lf 26940786663433) (lf 14362001448) (lf 26940786663433) (lf 26940786663433)) (node (lf 15369674953) (lf 7896107283534492270646) (lf 15369674953) (lf 15369674953)) (node (lf 843877) (lf 1062977065811017832) (lf 843877) (lf 843877))) (node (node (lf 13422895236) (lf 3424597) (lf 1062977067757174888) (lf 13422895236)) (node (lf 131403519221931) (lf 123158993305676) (lf 131403519221931) (lf 131403519221931)) (node (lf 12249124504285802504266) (lf 1130534357481406472) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16040960235) (lf 936849886690279432) (lf 16040960235) (lf 16040960235))) (node (node (lf 29139004465171) (lf 10940039198) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857884217955877012) (lf 7895981169550786134046) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406036) (lf 891797948303196180) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852679219) (lf 8559964868217642598414) (lf 7852679219) (lf 7852679219))) (node (node (lf 14832345229) (lf 864790095440904244) (lf 14832345229) (lf 14832345229)) (node (lf 8389140541) (lf 1144031961552699432) (lf 8389140541) (lf 8389140541)) (node (lf 2056413) (lf 891809493645049904) (lf 2056413) (lf 2056413)) (node (lf 1024123) (lf 8781388851895389683734) (lf 1024123) (lf 1024123)))) (node (node (node (lf 2483101701) (lf 3309863) (lf 1107986674543935526) (lf 2483101701)) (node (lf 15772016811) (lf 98967723868206) (lf 15772016811) (lf 15772016811)) (node (lf 127008023060679) (lf 1135012667535769664) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315726437) (lf 1108016360619688046) (lf 7315726437) (lf 7315726437))) (node (node (lf 9887797112474035109892) (lf 3539297) (lf 9076861042636729712710) (lf 9887797112474035109892)) (node (lf 1450033) (lf 139653010145376) (lf 1450033) (lf 1450033)) (node (lf 44535523106831) (lf 101165472776204) (lf 44535523106831) (lf 44535523106831)) (node (lf 130307900154029) (lf 8707836055084459556872) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 954862087519248530) (lf 13690830915) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 135802102669463) (lf 7822320294045380313118) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653084887) (lf 1044920335768289302) (lf 135804653084887) (lf 135804653084887)) (node (lf 7852433461) (lf 8560036925811680657422) (lf 7852433461) (lf 7852433461))) (node (node (lf 12886196380) (lf 112161125417036) (lf 12886196380) (lf 12886196380)) (node (lf 9298023808193998979228) (lf 819749695416352812) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510321693) (lf 108864000450630) (lf 6510321693) (lf 6510321693)) (node (lf 14093884496544902398014) (lf 8560226081394077073430) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1543577607) (lf 3359031) (lf 1062950678941237296) (lf 1543577607)) (node (lf 90673421238059478307651596) (lf 116560312827956) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57730333810761) (lf 1144030862041055310) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892455) (lf 828743704423596040) (lf 1892455) (lf 1892455))) (node (node (lf 1171471) (lf 3211631) (lf 9076861061328427384936) (lf 1171471)) (node (lf 3691421747) (lf 7822203199355556839452) (lf 3691421747) (lf 3691421747)) (node (lf 1513262256791076940) (lf 1107970729880502284) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 69826438094895) (lf 6493992581253686394892) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 118209782145171) (lf 810737553593761820) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416630964) (lf 918828887084204072) (lf 12416630964) (lf 12416630964)) (node (lf 1777753) (lf 1044925283906158628) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 8781587005880947834894) (lf 2023543) (lf 2023543))) (node (node (lf 88253503491431971867082756) (lf 105563585773596) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819292335) (lf 1144008871808450604) (lf 12819292335) (lf 12819292335)) (node (lf 9298167940976408625308) (lf 936857584546742342) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3162371) (lf 7674638258362913259556) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208417415) (lf 3227975) (lf 936857586492899398) (lf 11208417415)) (node (lf 8707709976289488437388) (lf 12885540928) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15638143177) (lf 1130494775062216712) (lf 15638143177) (lf 15638143177)) (node (lf 16040911047) (lf 8781388844198808289288) (lf 16040911047) (lf 16040911047))) (node (node (lf 783713206178758790) (lf 3219847) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973740181) (lf 954848888547295260) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544308438262711230546) (lf 1044920335231418382) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16040927409) (lf 1107986672799105036) (lf 16040927409) (lf 16040927409))) (node (node (lf 153937533648904) (lf 94568939094056) (lf 153937533648904) (lf 153937533648904)) (node (lf 1548443) (lf 918834384642424872) (lf 1548443) (lf 1548443)) (node (lf 123709622509769) (lf 936839992360697894) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204310323383) (lf 891813891221798932) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 88859811120685952419553314) (lf 112160789856286) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953575601) (lf 954858784151945262) (lf 12953575601) (lf 12953575601)) (node (lf 17114587295) (lf 1130531063778312272) (lf 17114587295) (lf 17114587295)) (node (lf 3293449) (lf 8707755005684329529380) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3440927) (lf 7674638259462424887334) (lf 1204357)) (node (lf 57727649128485) (lf 95669054717996) (lf 57727649128485) (lf 57727649128485)) (node (lf 14295867525) (lf 9371864823832450269238) (lf 14295867525) (lf 14295867525)) (node (lf 106994141370981130044981282) (lf 1099005862830047336) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9597722763) (lf 3424599) (lf 1108015263054217324) (lf 9597722763)) (node (lf 131403519221903) (lf 14362001486) (lf 131403519221903) (lf 131403519221903)) (node (lf 15906480331) (lf 1130538755527983112) (lf 15906480331) (lf 15906480331)) (node (lf 16040943787) (lf 1071957875511640072) (lf 16040943787) (lf 16040943787))) (node (node (lf 5704687637) (lf 11543273516) (lf 5704687637) (lf 5704687637)) (node (lf 65425170161703) (lf 783713201815928862) (lf 65425170161703) (lf 65425170161703)) (node (lf 65426915254295) (lf 1062934734143586324) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443662547) (lf 828752500919402510) (lf 16443662547) (lf 16443662547))) (node (node (lf 10551960965571011592206) (lf 954862082686738484) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4094009373) (lf 7084333445201925619756) (lf 4094009373) (lf 4094009373)) (node (lf 2056415) (lf 972874286937866288) (lf 2056415) (lf 2056415)) (node (lf 2056435) (lf 8560036930209727168534) (lf 2056435) (lf 2056435)))) (node (node (node (lf 9463472261) (lf 3391789) (lf 8560226090190170095654) (lf 9463472261)) (node (lf 59926672416811) (lf 112161863598126) (lf 59926672416811) (lf 59926672416811)) (node (lf 126458200129735) (lf 918844280381472840) (lf 126458200129735) (lf 126458200129735)) (node (lf 7315693605) (lf 5534653800828964536328) (lf 7315693605) (lf 7315693605))) (node (node (lf 112710479093899) (lf 3260771) (lf 9002983999846767853648) (lf 112710479093899)) (node (lf 35737416605737) (lf 711654508266242076) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232104501263) (lf 936833944040112140) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980484301) (lf 8707908112678497615880) (lf 16980484301) (lf 16980484301))) (node (node (lf 2080563219) (lf 14228414548) (lf 2080563219) (lf 2080563219)) (node (lf 105015642742935) (lf 9298077834343338311710) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415255) (lf 747687708499165220) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664576181) (lf 891813890819145742) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 15033958558) (lf 116559171977294) (lf 15033958558) (lf 15033958558)) (node (lf 4362592287) (lf 7527136367765052981292) (lf 4362592287) (lf 4362592287)) (node (lf 8389369933) (lf 118759605100632) (lf 8389369933) (lf 8389369933)) (node (lf 9408965512754617893054) (lf 9076861016248450646038) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2617368583) (lf 3391803) (lf 7969885249331675054128) (lf 2617368583)) (node (lf 130303739125901) (lf 139650057355316) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027399367) (lf 137997836312584) (lf 14027399367) (lf 14027399367)) (node (lf 7047274535) (lf 6493929528659879837704) (lf 7047274535) (lf 7047274535))) (node (node (lf 43433863667727) (lf 3342703) (lf 43433863667727) (lf 43433863667727)) (node (lf 16308936883) (lf 9297969746852769595420) (lf 16308936883) (lf 16308936883)) (node (lf 123159329734856) (lf 738675560569667598) (lf 123159329734856) (lf 123159329734856)) (node (lf 16040943791) (lf 7969732107153134878732) (lf 16040943791) (lf 16040943791))) (node (node (lf 118209782145159) (lf 864776894858919964) (lf 118209782145159) (lf 118209782145159)) (node (lf 499763) (lf 1135001672419213352) (lf 499763) (lf 499763)) (node (lf 6510288983) (lf 1071946881670430756) (lf 6510288983) (lf 6510288983)) (node (lf 8523800663) (lf 8707908115977032499214) (lf 8523800663) (lf 8523800663))) (node (node (lf 99517413499013) (lf 116558702215196) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325167) (lf 819750794927980590) (lf 17114325167) (lf 17114325167)) (node (lf 6510338079) (lf 1044943975603830854) (lf 6510338079) (lf 6510338079)) (node (lf 3227907) (lf 9076590807967389319204) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1122313) (lf 3293515) (lf 1098987173078532166) (lf 1122313)) (node (lf 61026184060943) (lf 138551351017536) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107668906121) (lf 138001058430984) (lf 128107668906121) (lf 128107668906121)) (node (lf 15503777959) (lf 7674593206973476683784) (lf 15503777959) (lf 15503777959))) (node (node (lf 5570207763) (lf 3441021) (lf 5570207763) (lf 5570207763)) (node (lf 103916265447589) (lf 9372080982320913285148) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308438262711230484) (lf 1071941932995690510) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1941737) (lf 8707800028486463782924) (lf 1941737) (lf 1941737))) (node (node (lf 253979) (lf 783720896249823267) (lf 253979) (lf 253979)) (node (lf 1564827) (lf 105558351282216) (lf 1564827) (lf 1564827)) (node (lf 119311374647496) (lf 1044926383417786406) (lf 119311374647496) (lf 119311374647496)) (node (lf 1144050111280365750) (lf 1071957876316946452) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 100617059360903) (lf 123155906297886) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953559217) (lf 9372080992216517935150) (lf 12953559217) (lf 12953559217)) (node (lf 1585320401457348696) (lf 1130534362313244752) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3244301) (lf 7969930278730879074340) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335431) (lf 3178789) (lf 9002803832771928522790) (lf 1335431)) (node (lf 1400875) (lf 109962706092076) (lf 1400875) (lf 1400875)) (node (lf 125358554284164) (lf 9372080996614564446262) (lf 125358554284164) (lf 125358554284164)) (node (lf 1876131) (lf 1099008061853302892) (lf 1876131) (lf 1876131))) (node (node (lf 13624270987) (lf 3391835) (lf 8560226107782356140102) (lf 13624270987)) (node (lf 131404458746023) (lf 117661971955796) (lf 131404458746023) (lf 131404458746023)) (node (lf 15906513101) (lf 698140415009931276) (lf 15906513101) (lf 15906513101)) (node (lf 68726792478765) (lf 8560181037701221892104) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 117108525670547) (lf 12215148598) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512784544503578646) (lf 810734799580200990) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103366625961301253300994070) (lf 747682760361295894) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16309182643) (lf 8560027918612425900046) (lf 16309182643) (lf 16309182643))) (node (node (lf 12819095703) (lf 1144013272338382900) (lf 12819095703) (lf 12819095703)) (node (lf 12953559213) (lf 7895990184446622285868) (lf 12953559213) (lf 12953559213)) (node (lf 1728667) (lf 1062946279485440048) (lf 1728667) (lf 1728667)) (node (lf 14020088513050675216444) (lf 936849887629803542) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 10000375941) (lf 3178801) (lf 8781623047872106397734) (lf 10000375941)) (node (lf 26941055082509) (lf 123156980039726) (lf 26941055082509) (lf 26941055082509)) (node (lf 126458200121478) (lf 954875276826361932) (lf 126458200121478) (lf 126458200121478)) (node (lf 1908965) (lf 8707493781512778776584) (lf 1908965) (lf 1908965))) (node (node (lf 112711552835717) (lf 3211625) (lf 9076843033735778336848) (lf 112711552835717)) (node (lf 1369129474381430824) (lf 1134992876326158364) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1712209) (lf 1044920335097200652) (lf 1712209) (lf 1712209)) (node (lf 130307497500845) (lf 9003074032256896827400) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5838921751) (lf 14362001475) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651925158) (lf 1144001175227056158) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976533143) (lf 101166076878884) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104664330421) (lf 1071957875914293262) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 352291) (lf 1135023665269669972) (lf 352291) (lf 352291)) (node (lf 8523341879) (lf 900814488709169196) (lf 8523341879) (lf 8523341879)) (node (lf 15101305037) (lf 129754721378412) (lf 15101305037) (lf 15101305037)) (node (lf 2089185) (lf 7674593222366639472676) (lf 2089185) (lf 2089185)))) (node (node (node (lf 4765048839) (lf 3375425) (lf 8560226095687728234544) (lf 4765048839)) (node (lf 103915728511117) (lf 12214452278) (lf 103915728511117) (lf 103915728511117)) (node (lf 119311039013063) (lf 698136016694919176) (lf 119311039013063) (lf 119311039013063)) (node (lf 7986798663) (lf 8707538817509052563464) (lf 7986798663) (lf 7986798663))) (node (node (lf 9961593105864873598982) (lf 3309943) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 8929043885775664726162) (lf 819740899323330588) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430150867) (lf 792718756098211854) (lf 14430150867) (lf 14430150867)) (node (lf 140203773485231) (lf 828759097855049740) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 963870385950048390) (lf 1134992876326379548) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516139) (lf 963865983540641832) (lf 516139) (lf 516139)) (node (lf 6510288981) (lf 1107975678689460260) (lf 6510288981) (lf 6510288981)) (node (lf 65428660084791) (lf 7674521155976508391444) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1026915284114751620) (lf 139648446742556) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1441187619047702576) (lf 9298023799943902789678) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8523604047) (lf 1071965573368102982) (lf 8523604047) (lf 8523604047)) (node (lf 3416479) (lf 1044936279626416164) (lf 3416479) (lf 3416479)))) (node (node (node (lf 40134925950981) (lf 3178833) (lf 1071971072872398928) (lf 40134925950981)) (node (lf 34637770711055) (lf 116561655005256) (lf 34637770711055) (lf 34637770711055)) (node (lf 99740291179273090748661770) (lf 1130517864806744072) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7047028777) (lf 9002758780282980319240) (lf 7047028777) (lf 7047028777))) (node (node (lf 14161191059) (lf 3383707) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025317) (lf 900806791724859422) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295916693) (lf 1130538755930636302) (lf 14295916693) (lf 14295916693)) (node (lf 1941681) (lf 8781713105571002810380) (lf 1941681) (lf 1941681))) (node (node (lf 1269899) (lf 918828892922937388) (lf 1269899) (lf 1269899)) (node (lf 2056371) (lf 1008916274136809512) (lf 2056371) (lf 2056371)) (node (lf 761939) (lf 1071947981182058534) (lf 761939) (lf 761939)) (node (lf 7986913385) (lf 8707908119275567382548) (lf 7986913385) (lf 7986913385))) (node (node (lf 819750800901554310) (lf 11677319208) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1581241) (lf 9298077846437966217268) (lf 1581241) (lf 1581241)) (node (lf 15101321433) (lf 1044953871208480856) (lf 15101321433) (lf 15101321433)) (node (lf 3293455) (lf 9002947946860493013028) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 286725) (lf 3375389) (lf 8707908128071660404772) (lf 286725)) (node (lf 26940786663461) (lf 13690830888) (lf 26940786663461) (lf 26940786663461)) (node (lf 14295867593) (lf 864791189248278582) (lf 14295867593) (lf 14295867593)) (node (lf 15101272273) (lf 1130534362850115672) (lf 15101272273) (lf 15101272273))) (node (node (lf 109960357789828) (lf 3342675) (lf 1071975470918910040) (lf 109960357789828)) (node (lf 91277957943849737030778894) (lf 13690847308) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1679437) (lf 1062934733338279944) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 8560081958509419560968) (lf 7449976939) (lf 7449976939))) (node (node (lf 1220629) (lf 3539327) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759972) (lf 7527046288075924013086) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443482325) (lf 1130500273425743892) (lf 16443482325) (lf 16443482325)) (node (lf 1071986469257216176) (lf 7305586271203111387150) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 12684861589) (lf 1135002774548742190) (lf 12684861589) (lf 12684861589)) (node (lf 4362575925) (lf 139646433083432) (lf 4362575925) (lf 4362575925)) (node (lf 1827037) (lf 1130538757541249062) (lf 1827037) (lf 1827037)) (node (lf 206716105719896) (lf 7305649325995941199894) (lf 206716105719896) (lf 206716105719896)))) (node (node (node (lf 1089541) (lf 3162407) (lf 1062950678270148646) (lf 1089541)) (node (lf 11611234443) (lf 123156845821996) (lf 11611234443) (lf 11611234443)) (node (lf 98531217785703672605851654) (lf 9298077853035035983936) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990819) (lf 1130538762238869612) (lf 1990819) (lf 1990819))) (node (node (lf 42333143932939) (lf 3440993) (lf 8781623065464292442182) (lf 42333143932939)) (node (lf 8781505959783715651726) (lf 138552827412566) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15906480269) (lf 1130494775330652172) (lf 15906480269) (lf 15906480269)) (node (lf 15906726093) (lf 9002947931467330224136) (lf 15906726093) (lf 15906726093))) (node (node (lf 117110136283269) (lf 13423108168) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015777091735) (lf 7527136360068471586846) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804250415315) (lf 891797948437413910) (lf 135804250415315) (lf 135804250415315)) (node (lf 8389566565) (lf 828753600431046670) (lf 8389566565) (lf 8389566565))) (node (node (lf 15100797085) (lf 1135012667535679552) (lf 15100797085) (lf 15100797085)) (node (lf 12684992669) (lf 9297969755648862617644) (lf 12684992669) (lf 12684992669)) (node (lf 6510321749) (lf 1130537658700693552) (lf 6510321749) (lf 6510321749)) (node (lf 2089087) (lf 1107986673470193686) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1351813) (lf 3326259) (lf 936849889374634032) (lf 1351813)) (node (lf 59926403915789) (lf 109963242962996) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333745223) (lf 9298122895628379537484) (lf 57730333745223) (lf 57730333745223)) (node (lf 2007269) (lf 7969633025762309292040) (lf 2007269) (lf 2007269))) (node (node (lf 918828892453707914) (lf 3244397) (lf 9076861052532334362712) (lf 918828892453707914)) (node (lf 12953460909) (lf 6715398554930970476572) (lf 12953460909) (lf 12953460909)) (node (lf 12396644407632502292552) (lf 1130534357749841932) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 69826438324271) (lf 828744804203675660) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 84023517546408279781031942) (lf 16912449603) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115288719541) (lf 819749693805658152) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076770979996205891734) (lf 1130517866685792292) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1103514964915290292) (lf 9076689875064563744782) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1466531) (lf 95667980976156) (lf 1466531) (lf 1466531)) (node (lf 12953575599) (lf 9371864818334892130348) (lf 12953575599) (lf 12953575599)) (node (lf 16980353229) (lf 138005085356148) (lf 16980353229) (lf 16980353229)) (node (lf 16980385985) (lf 9076545771971115532324) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 10134610055) (lf 3547567) (lf 8707908134668730171440) (lf 10134610055)) (node (lf 8707655931444491223180) (lf 139650191573046) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564335817) (lf 738675560167014408) (lf 14564335817) (lf 14564335817)) (node (lf 15638257863) (lf 7969732104954111623176) (lf 15638257863) (lf 15638257863))) (node (node (lf 95667109314694) (lf 3506553) (lf 95667109314694) (lf 95667109314694)) (node (lf 11363716799950764785684) (lf 7896125283639350624284) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1089988771796639890) (lf 1130517865209397262) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16040960209) (lf 972878683977744396) (lf 16040960209) (lf 16040960209))) (node (node (lf 5972877321) (lf 918821190502998046) (lf 5972877321) (lf 5972877321)) (node (lf 1564861) (lf 1135006070465789992) (lf 1564861) (lf 1564861)) (node (lf 729161) (lf 138001058676774) (lf 729161) (lf 729161)) (node (lf 140204310421687) (lf 8781388850795878055956) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 30239724199943) (lf 100066161770526) (lf 30239724199943) (lf 30239724199943)) (node (lf 175926223011888) (lf 7822338317239982850094) (lf 175926223011888) (lf 175926223011888)) (node (lf 15101321375) (lf 972891879123910736) (lf 15101321375) (lf 15101321375)) (node (lf 3178761) (lf 7674737337554715590692) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522845) (lf 9003083054849314373668) (lf 77978150488493595035746308)) (node (lf 57727649128487) (lf 15033172008) (lf 57727649128487) (lf 57727649128487)) (node (lf 14295834757) (lf 9371846809433940754486) (lf 14295834757) (lf 14295834757)) (node (lf 876645) (lf 1130533264412213352) (lf 876645) (lf 876645))) (node (node (lf 1138699) (lf 3490133) (lf 1071984267011932264) (lf 1138699)) (node (lf 105015240155303) (lf 138552156323916) (lf 105015240155303) (lf 105015240155303)) (node (lf 12249052440094493458444) (lf 1098963530357309448) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 15906726091) (lf 972878683709308936) (lf 15906726091) (lf 15906726091))) (node (node (lf 1946329093) (lf 10603749406) (lf 1946329093) (lf 1946329093)) (node (lf 9002857885867424645268) (lf 9297933719155262193694) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 1130512368053829652) (lf 1761367) (lf 1761367)) (node (lf 7986896979) (lf 9076473702282449567758) (lf 7986896979) (lf 7986896979))) (node (node (lf 8117414155484147122316) (lf 918833285130903604) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074925) (lf 1144052852273938472) (lf 4094074925) (lf 4094074925)) (node (lf 1810587) (lf 1130512369932877872) (lf 1810587) (lf 1810587)) (node (lf 1040507) (lf 9002749780780306956310) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1409392645) (lf 3326247) (lf 7969885243834116915238) (lf 1409392645)) (node (lf 15771984011) (lf 100067235512366) (lf 15771984011) (lf 15771984011)) (node (lf 118210990497927) (lf 1144019866924728384) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852597349) (lf 1130538762373087342) (lf 7852597349) (lf 7852597349))) (node (node (lf 9887797121270128132100) (lf 3162467) (lf 8560262142076933308496) (lf 9887797121270128132100)) (node (lf 26941189365801) (lf 139654889193596) (lf 26941189365801) (lf 26941189365801)) (node (lf 61028331806735) (lf 138001058463756) (lf 61028331806735) (lf 61028331806735)) (node (lf 16980484325) (lf 8781623031379431981064) (lf 16980484325) (lf 16980484325))) (node (node (lf 954862087049461892) (lf 639011) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 100617327796375) (lf 7896107270340352737310) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610110881943) (lf 1062934734277804054) (lf 122610110881943) (lf 122610110881943)) (node (lf 68727329300533) (lf 828759097989267470) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 15033680028) (lf 112155421147203) (lf 15033680028) (lf 15033680028)) (node (lf 1564735) (lf 7822239236948668891180) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 138001998348358) (lf 6241820749) (lf 6241820749)) (node (lf 14093884496544365527102) (lf 9076734915458884042774) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2617319431) (lf 3424567) (lf 1071957878195994672) (lf 2617319431)) (node (lf 97318390292645) (lf 117659824472116) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933703852041) (lf 1144052852273938510) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449944167) (lf 7674512142180183867400) (lf 7449944167) (lf 7449944167))) (node (node (lf 43432789794827) (lf 3244399) (lf 9076870070726705397868) (lf 43432789794827)) (node (lf 92487031301390908245950482) (lf 9371729701549977747484) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123709085556937) (lf 1130538755796418572) (lf 123709085556937) (lf 123709085556937)) (node (lf 13503584176538450182190) (lf 828752500785184780) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 100615985488007) (lf 810733699330375708) (lf 100615985488007) (lf 100615985488007)) (node (lf 12886417590) (lf 94563234840616) (lf 12886417590) (lf 12886417590)) (node (lf 53332287348821) (lf 1130531060825522212) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800691) (lf 8707836058382994440206) (lf 8523800691) (lf 8523800691))) (node (node (lf 88255274378863047984037892) (lf 109961632350236) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819292319) (lf 9298113870836938735660) (lf 12819292319) (lf 12819292319)) (node (lf 6510338135) (lf 1130517868967493702) (lf 6510338135) (lf 6510338135)) (node (lf 3187075) (lf 7969786163542802956324) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355901063) (lf 3293511) (lf 972886383511928902) (lf 13355901063)) (node (lf 1433647) (lf 116561118134336) (lf 1433647) (lf 1433647)) (node (lf 14564270217) (lf 792718755695558664) (lf 14564270217) (lf 14564270217)) (node (lf 16040911015) (lf 9002749773083725561864) (lf 16040911015) (lf 16040911015))) (node (node (lf 1204243) (lf 3375485) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 1134992876326469660) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544200349672429731860) (lf 1130531059349127182) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1958097) (lf 8560181039900245147660) (lf 1958097) (lf 1958097))) (node (node (lf 153937533632520) (lf 100059182333987) (lf 153937533632520) (lf 153937533632520)) (node (lf 2056381) (lf 100060793061416) (lf 2056381) (lf 2056381)) (node (lf 123709622493385) (lf 1130517866820010022) (lf 123709622493385) (lf 123709622493385)) (node (lf 140204310192311) (lf 936849887495585812) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 88859811084653856798556166) (lf 10603839518) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1581247) (lf 1135002771931119662) (lf 1581247) (lf 1581247)) (node (lf 1843297) (lf 1062963871671484496) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 8781541981979301953572) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335429) (lf 3473695) (lf 7969786164642314584102) (lf 1335429)) (node (lf 57727112224777) (lf 98967589650476) (lf 57727112224777) (lf 57727112224777)) (node (lf 125358554317000) (lf 954863182198456374) (lf 125358554317000) (lf 125358554317000)) (node (lf 1892581) (lf 1130538761970434152) (lf 1892581) (lf 1892581))) (node (node (lf 11476770955) (lf 3490135) (lf 1099009163311087726) (lf 11476770955)) (node (lf 96218744414351) (lf 15033172046) (lf 96218744414351) (lf 96218744414351)) (node (lf 13758980237) (lf 698136016963354636) (lf 13758980237) (lf 13758980237)) (node (lf 15772246187) (lf 1107986672530669576) (lf 15772246187) (lf 15772246187))) (node (node (lf 29139004465157) (lf 11678277678) (lf 29139004465157) (lf 29139004465157)) (node (lf 65424633159703) (lf 9297942726354516951070) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003799) (lf 1130533258775068692) (lf 65426781003799) (lf 65426781003799)) (node (lf 16443662515) (lf 7305649321597894688782) (lf 16443662515) (lf 16443662515))) (node (node (lf 10551960982613777399830) (lf 963869287243235380) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389107757) (lf 7379481350381815316524) (lf 8389107757) (lf 8389107757)) (node (lf 1826971) (lf 1130522265537675312) (lf 1826971) (lf 1826971)) (node (lf 2056427) (lf 7969786155846221561878) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10000343173) (lf 3359023) (lf 8781587019075087368230) (lf 10000343173)) (node (lf 24741897609229) (lf 11677581358) (lf 24741897609229) (lf 24741897609229)) (node (lf 117661167575174) (lf 963880277192065096) (lf 117661167575174) (lf 117661167575174)) (node (lf 7852564517) (lf 828739306377019400) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552835723) (lf 3309923) (lf 9076770976141740277840) (lf 112711552835723)) (node (lf 11215908654132681343016) (lf 774704900767809564) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 61028197523471) (lf 1130517865075179532) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980484269) (lf 8781695088973470040072) (lf 16980484269) (lf 16980484269))) (node (node (lf 3691175955) (lf 14227767363) (lf 3691175955) (lf 3691175955)) (node (lf 135802505322663) (lf 9371864810638310735902) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116164807) (lf 1130494776941264932) (lf 135804116164807) (lf 135804116164807)) (node (lf 134706483601589) (lf 936849887092932622) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 15033958556) (lf 116553870327875) (lf 15033958556) (lf 15033958556)) (node (lf 8523358271) (lf 864785691690139692) (lf 8523358271) (lf 8523358271)) (node (lf 6241755165) (lf 138003206307928) (lf 6241755165) (lf 6241755165)) (node (lf 2089213) (lf 6494001601647080685604) (lf 2089213) (lf 2089213)))) (node (node (node (lf 4764852231) (lf 3473723) (lf 8560181059691454447664) (lf 4764852231)) (node (lf 103915728511141) (lf 105565330604086) (lf 103915728511141) (lf 103915728511141)) (node (lf 14564270279) (lf 129752774959212) (lf 14564270279) (lf 14564270279)) (node (lf 7986864231) (lf 828744803935240200) (lf 7986864231) (lf 7986864231))) (node (node (lf 9961448981879698046982) (lf 3482023) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12282388627) (lf 9371756723147742019612) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 1130493675953225742) (lf 1728595) (lf 1728595)) (node (lf 17114718439) (lf 8781388846397831544844) (lf 17114718439) (lf 17114718439))) (node (node (lf 819742003734659206) (lf 89620667285532) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 499739) (lf 1144008871808172072) (lf 499739) (lf 499739)) (node (lf 5973401673) (lf 1130534359360454692) (lf 5973401673) (lf 5973401673)) (node (lf 8523800631) (lf 9076861011850404134926) (lf 8523800631) (lf 8523800631))) (node (node (lf 125906229502117) (lf 117658213859356) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325151) (lf 9297978763947629002798) (lf 17114325151) (lf 17114325151)) (node (lf 6376054863) (lf 1130531063107223622) (lf 6376054863) (lf 6376054863)) (node (lf 3293443) (lf 891813892295540772) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4899020807) (lf 3391821) (lf 1107994372333289542) (lf 4899020807)) (node (lf 25841409253391) (lf 139650862661696) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560262142083443769480) (lf 891797947497889800) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9076870068535266164902) (lf 7969741112153366380552) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3422740499) (lf 3506557) (lf 3422740499) (lf 3422740499)) (node (lf 103916265447573) (lf 774706000279437342) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564368595) (lf 1130534357884059662) (lf 14564368595) (lf 14564368595)) (node (lf 15906709713) (lf 8560262104693537964044) (lf 15906709713) (lf 15906709713))) (node (node (lf 1286299) (lf 783720904101576748) (lf 1286299) (lf 1286299)) (node (lf 2056383) (lf 1144019866924613672) (lf 2056383) (lf 2056383)) (node (lf 123159866687688) (lf 1130531060959739942) (lf 123159866687688) (lf 123159866687688)) (node (lf 1144050111280234678) (lf 1098979474081218580) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 127005875364007) (lf 138549069316126) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581245) (lf 9297978767246163886132) (lf 1581245) (lf 1581245)) (node (lf 1585320401457348688) (lf 1130537660848177232) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162383) (lf 8560226089090658467876) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204363) (lf 3195173) (lf 891813892429758502) (lf 1204363)) (node (lf 3154485291) (lf 112161729380396) (lf 3154485291) (lf 3154485291)) (node (lf 125358554316932) (lf 900825483825446976) (lf 125358554316932) (lf 125358554316932)) (node (lf 1925351) (lf 1130537662727225452) (lf 1925351) (lf 1925351))) (node (node (lf 13624500363) (lf 3440987) (lf 8707800060372300988486) (lf 13624500363)) (node (lf 131403384938639) (lf 123159530176596) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027432077) (lf 1130485979237498892) (lf 14027432077) (lf 14027432077)) (node (lf 68726792429613) (lf 8707754990291166740488) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 117110136283283) (lf 12214362166) (lf 117110136283283) (lf 117110136283283)) (node (lf 11437512780695877238806) (lf 9297969747952281223198) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103367511432038939215151126) (lf 1130494776001740822) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9224480056519836713138) (lf 8781388847497343172622) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14966579351) (lf 1135007172595253302) (lf 14966579351) (lf 14966579351)) (node (lf 12953559197) (lf 9297942734051098345516) (lf 12953559197) (lf 12953559197)) (node (lf 2056395) (lf 1130533260654116912) (lf 2056395) (lf 2056395)) (node (lf 14020088513050138345532) (lf 972878684648833046) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 11074117765) (lf 3211569) (lf 8707908129171172032550) (lf 11074117765)) (node (lf 59926672416805) (lf 138550143057966) (lf 59926672416805) (lf 59926672416805)) (node (lf 1646665) (lf 1135019264605536332) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 6051171642093026263048) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552966797) (lf 3228009) (lf 9076861048134287851600) (lf 112711552966797)) (node (lf 1369129474381414440) (lf 1144000075715117084) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 44535523156041) (lf 1130531059214909452) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127393965) (lf 9076861008551869251592) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 30238650327059) (lf 15033172003) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653869361651925142) (lf 9371900839435329765406) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 138001058660388) (lf 135804116066455) (lf 135804116066455)) (node (lf 134705544077493) (lf 1098979473678565390) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 417827) (lf 1144030864524427348) (lf 417827) (lf 417827)) (node (lf 4228243487) (lf 9298059827641410191404) (lf 4228243487) (lf 4228243487)) (node (lf 15101304989) (lf 138004548485228) (lf 15101304989) (lf 15101304989)) (node (lf 2089153) (lf 7969741127546529169444) (lf 2089153) (lf 2089153)))) (node (node (node (lf 9597689991) (lf 3408193) (lf 8707800048277673082928) (lf 9597689991)) (node (lf 103915460010125) (lf 116560447045686) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035271) (lf 1130481580922486792) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986798631) (lf 6493992579054663139336) (lf 7986798631) (lf 7986798631))) (node (node (lf 96217938911371) (lf 3375481) (lf 96217938911371) (lf 96217938911371)) (node (lf 1482805) (lf 9297978754052024352796) (lf 1482805) (lf 1482805)) (node (lf 16309199059) (lf 1130500273023090702) (lf 16309199059) (lf 16309199059)) (node (lf 140203773452463) (lf 7305703363693911605260) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 963870386419851398) (lf 1144000075715338268) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 516123) (lf 900818886352863272) (lf 516123) (lf 516123)) (node (lf 729173) (lf 1130538757407031332) (lf 729173) (lf 729173)) (node (lf 69826975162455) (lf 6125057704176870785044) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1026919682161262724) (lf 10603528222) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1441187619047702576) (lf 900815588220796974) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6375989279) (lf 1130534361642156102) (lf 6375989279) (lf 6375989279)) (node (lf 3449251) (lf 1062950678135930916) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4899282953) (lf 3244369) (lf 1098992670636671056) (lf 4899282953)) (node (lf 61026049777679) (lf 117661166649416) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772262603) (lf 972862740790706184) (lf 15772262603) (lf 15772262603)) (node (lf 13282128667113555558440) (lf 828759097586614280) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 12013723795) (lf 3408255) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025301) (lf 918821190502776862) (lf 134702591025301) (lf 134702591025301)) (node (lf 14832836821) (lf 698140415546802196) (lf 14832836821) (lf 14832836821)) (node (lf 1908945) (lf 9076861010750892507148) (lf 1908945) (lf 1908945))) (node (node (lf 1286173) (lf 94568939372588) (lf 1286173) (lf 1286173)) (node (lf 1400987) (lf 1135017065582231592) (lf 1400987) (lf 1400987)) (node (lf 1007709) (lf 1130534359494672422) (lf 1007709) (lf 1007709)) (node (lf 7986913369) (lf 9076861015148939018260) (lf 7986913369) (lf 7986913369))) (node (node (lf 1035927981531652258) (lf 12080021544) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1581233) (lf 9371864822732938641460) (lf 1581233) (lf 1581233)) (node (lf 1843423) (lf 1130531064315183192) (lf 1843423) (lf 1843423)) (node (lf 3326223) (lf 9076734923155465437220) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 548869) (lf 3391773) (lf 9003056033251550101540) (lf 548869)) (node (lf 22542605918217) (lf 639016) (lf 22542605918217) (lf 22542605918217)) (node (lf 15369609417) (lf 9298023804341949300790) (lf 15369609417) (lf 15369609417)) (node (lf 1843417) (lf 1130537661385048152) (lf 1843417) (lf 1843417))) (node (node (lf 109960357789828) (lf 3375445) (lf 1098997068683182168) (lf 109960357789828)) (node (lf 97318524510375) (lf 116561923440716) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928551710733) (lf 1130533257969762312) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449960523) (lf 9002803816279254106120) (lf 7449960523) (lf 7449960523))) (node (node (lf 1946329107) (lf 10940022812) (lf 1946329107) (lf 1946329107)) (node (lf 9002857885867424759956) (lf 774706002561171486) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832803989) (lf 101165472841748) (lf 14832803989) (lf 14832803989)) (node (lf 1990771) (lf 7674521152677973508110) (lf 1990771) (lf 1990771))) (node (node (lf 14832345237) (lf 1144009973803499566) (lf 14832345237) (lf 14832345237)) (node (lf 4362575917) (lf 1135023662652096552) (lf 4362575917) (lf 4362575917)) (node (lf 1810643) (lf 101166882185264) (lf 1810643) (lf 1810643)) (node (lf 206715971502168) (lf 7674584207470803320854) (lf 206715971502168) (lf 206715971502168)))) (node (node (node (lf 872488965) (lf 3211559) (lf 1071957877524906022) (lf 872488965)) (node (lf 15772000427) (lf 138550008840236) (lf 15772000427) (lf 15772000427)) (node (lf 98531217821732469624815622) (lf 9371864829330008408128) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1089999768121016482) (lf 1099009161364930670) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 42334217805837) (lf 3490145) (lf 9076770970644182138950) (lf 42334217805837)) (node (lf 8781505959783715618958) (lf 139652339056726) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854109071898132620) (lf 792718755963994124) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726061) (lf 9076734907762302648328) (lf 15906726061) (lf 15906726061))) (node (node (lf 810733704834072708) (lf 13422362691) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107859607) (lf 864777995108745246) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748119) (lf 1130512368188047382) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566549) (lf 7674593210272011567118) (lf 8389566549) (lf 8389566549))) (node (node (lf 15101075615) (lf 1144019866924638272) (lf 15101075615) (lf 15101075615)) (node (lf 16980091053) (lf 7084369473998944649260) (lf 16980091053) (lf 16980091053)) (node (lf 6510321741) (lf 1107982275759226928) (lf 6510321741) (lf 6510321741)) (node (lf 69826975227967) (lf 7674737329858134196246) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 1105927) (lf 3391797) (lf 972878686393663536) (lf 1105927)) (node (lf 90671650296583557193433100) (lf 112162266251316) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48933166964745) (lf 9371909871923351961676) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547813) (lf 8559928836122088685576) (lf 16443547813) (lf 16443547813))) (node (node (lf 7527046286980775231620) (lf 3342701) (lf 8781713156148537688168) (lf 7527046286980775231620)) (node (lf 105564995961004) (lf 7527055294175667142684) (lf 105564995961004) (lf 105564995961004)) (node (lf 12396644407632502292552) (lf 1098963530625744908) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 69826438291535) (lf 7969669056758351577100) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 100615985488019) (lf 17046986878) (lf 100615985488019) (lf 100615985488019)) (node (lf 105565532897460) (lf 864785690750451752) (lf 105565532897460) (lf 105565532897460)) (node (lf 9076798002144061472918) (lf 972867689868099620) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9298262528114529304756) (lf 7969930266636251168782) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1351717) (lf 98966515908636) (lf 1351717) (lf 1351717)) (node (lf 12953575583) (lf 963864884029276204) (lf 12953575583) (lf 12953575583)) (node (lf 14832738461) (lf 135252279517302) (lf 14832738461) (lf 14832738461)) (node (lf 1843393) (lf 828759099465662500) (lf 1843393) (lf 1843393)))) (node (node (node (lf 11208351879) (lf 3162439) (lf 8781713125362212110384) (lf 11208351879)) (node (lf 8707709976289488486540) (lf 109964048269376) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15638077641) (lf 1130493675550572552) (lf 15638077641) (lf 15638077641)) (node (lf 15638257831) (lf 8560027915313891016712) (lf 15638257831) (lf 15638257831))) (node (node (lf 95668115988618) (lf 3539321) (lf 95668115988618) (lf 95668115988618)) (node (lf 11363716799950764670996) (lf 9298077833243826683932) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1744981) (lf 972862741193359374) (lf 1744981) (lf 1744981)) (node (lf 1958121) (lf 1044936278015803404) (lf 1958121) (lf 1958121))) (node (node (lf 5972860937) (lf 1134996726899245086) (lf 5972860937) (lf 5972860937)) (node (lf 1548467) (lf 1144013269854748712) (lf 1548467) (lf 1548467)) (node (lf 123709622509781) (lf 891803996086911014) (lf 123709622509781) (lf 123709622509781)) (node (lf 135805995245751) (lf 9076536755975767752724) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 56628540203047) (lf 105563719991326) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115691389105) (lf 9298077843139431333934) (lf 106115691389105) (lf 106115691389105)) (node (lf 17114587351) (lf 1130522267685158992) (lf 17114587351) (lf 17114587351)) (node (lf 3211529) (lf 7969885242734605287460) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1106053) (lf 3359007) (lf 828759099599880230) (lf 1106053)) (node (lf 57727112241161) (lf 16912449576) (lf 57727112241161) (lf 57727112241161)) (node (lf 15369576581) (lf 7896125297933001785398) (lf 15369576581) (lf 15369576581)) (node (lf 827459) (lf 1071984265065775208) (lf 827459) (lf 827459))) (node (node (lf 1006739467) (lf 3359063) (lf 1099005864776204392) (lf 1006739467)) (node (lf 97318524477583) (lf 139651667968076) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432139) (lf 1130537656016338952) (lf 14027432139) (lf 14027432139)) (node (lf 15906726059) (lf 1044936277747367944) (lf 15906726059) (lf 15906726059))) (node (node (lf 3557007381) (lf 1335336) (lf 3557007381) (lf 3557007381)) (node (lf 1499191) (lf 9371720695450234617886) (lf 1499191) (lf 1499191)) (node (lf 65426915254343) (lf 936833944576983060) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986896947) (lf 6125057700878335901710) (lf 7986896947) (lf 7986896947))) (node (node (lf 1302559) (lf 98966985883700) (lf 1302559) (lf 1302559)) (node (lf 4094074909) (lf 6641611587432091074604) (lf 4094074909) (lf 4094074909)) (node (lf 1827027) (lf 936845489918836784) (lf 1827027) (lf 1827027)) (node (lf 2072827) (lf 9076536757075279380502) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2483134469) (lf 3457321) (lf 8560181054193896308774) (lf 2483134469)) (node (lf 8633859947400709554314) (lf 105564793733166) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 127007083520135) (lf 9298113881832055013440) (lf 127007083520135) (lf 127007083520135)) (node (lf 7047258149) (lf 1130538762775740532) (lf 7047258149) (lf 7047258149))) (node (node (lf 81000834017453136196747268) (lf 3195235) (lf 8707836094666878156880) (lf 81000834017453136196747268)) (node (lf 35737416622125) (lf 711654505716105244) (lf 35737416622125) (lf 35737416622125)) (node (lf 43435743043599) (lf 891797947766325260) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906676941) (lf 9002983960264349253640) (lf 15906676941) (lf 15906676941))) (node (node (lf 954862087519248516) (lf 1335374) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 135801968418983) (lf 918821190637289502) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415303) (lf 1130533258909286422) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329169461) (lf 7674638246268285353998) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 123158188507292) (lf 954875276826345539) (lf 123158188507292) (lf 123158188507292)) (node (lf 4362592311) (lf 7896026213243641315372) (lf 4362592311) (lf 4362592311)) (node (lf 8389369941) (lf 114361558589520) (lf 8389369941) (lf 8389369941)) (node (lf 115457101795695841518534718) (lf 8707836062781040951318) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4764803079) (lf 3506487) (lf 1098979475960266800) (lf 4764803079)) (node (lf 97318390292621) (lf 123157382692916) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729796874249) (lf 8265105231896812109908) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986815079) (lf 8559955857719852957704) (lf 7986815079) (lf 7986815079))) (node (node (lf 43433863536651) (lf 3285391) (lf 9076897092324469669996) (lf 43433863536651)) (node (lf 12282405043) (lf 6715425576528734748700) (lf 12282405043) (lf 12282405043)) (node (lf 14027432137) (lf 698140415144149006) (lf 14027432137) (lf 14027432137)) (node (lf 13503516619794991923246) (lf 7305649320498383061004) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 118208171532423) (lf 819740898585133084) (lf 118208171532423) (lf 118208171532423)) (node (lf 12886417588) (lf 954857684640038952) (lf 12886417588) (lf 12886417588)) (node (lf 5973401685) (lf 1062939682415673380) (lf 5973401685) (lf 5973401685)) (node (lf 7986896983) (lf 8781623034677966864398) (lf 7986896983) (lf 7986896983))) (node (node (lf 88255274414891845003001860) (lf 112160655638556) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325175) (lf 9298122878036193493036) (lf 17114325175) (lf 17114325175)) (node (lf 6510338127) (lf 972886381565771846) (lf 6510338127) (lf 6510338127)) (node (lf 3195139) (lf 8560081973902582349860) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13356032135) (lf 3342663) (lf 1044943977549987910) (lf 13356032135)) (node (lf 26941189316623) (lf 117660629778496) (lf 26941189316623) (lf 26941189316623)) (node (lf 15638012041) (lf 1130500272620437512) (lf 15638012041) (lf 15638012041)) (node (lf 16577781959) (lf 6494001586253917896712) (lf 16577781959) (lf 16577781959))) (node (node (lf 1543675923) (lf 3391869) (lf 1543675923) (lf 1543675923)) (node (lf 134702322573477) (lf 1144000075715428380) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726248130400632852) (lf 1062934733740933134) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1958065) (lf 8707754992490189996044) (lf 1958065) (lf 1958065))) (node (node (lf 1269787) (lf 109962102112296) (lf 1269787) (lf 1269787)) (node (lf 1564851) (lf 954863182198259752) (lf 1564851) (lf 1564851)) (node (lf 1008925627905638600) (lf 972868789379727398) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 135805189939383) (lf 972878684514615316) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 88859811120682653817520134) (lf 116558836432926) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115557171377) (lf 1144009971320078382) (lf 106115557171377) (lf 106115557171377)) (node (lf 12986944728738600517712) (lf 1130533262801600592) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178765) (lf 9002902910864219226148) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138823) (lf 3490079) (lf 8560081975002093977638) (lf 1138823)) (node (lf 57727649128457) (lf 100067101294636) (lf 57727649128457) (lf 57727649128457)) (node (lf 116561924391044) (lf 963870381587415094) (lf 116561924391044) (lf 116561924391044)) (node (lf 1925349) (lf 1071986464089030764) (lf 1925349) (lf 1925349))) (node (node (lf 13624254603) (lf 3539287) (lf 1108019661100728436) (lf 13624254603)) (node (lf 131403384971431) (lf 16912449614) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886871693) (lf 698139315498287116) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224444023324234301610) (lf 7674737322161552801800) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46732801187861) (lf 12080930868) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437260579116744491030) (lf 9371729702649489375262) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 65426780905495) (lf 738675561106538518) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880275) (lf 7674584203072756809742) (lf 16577880275) (lf 16577880275))) (node (node (lf 10551960982613777399822) (lf 1008905283517022260) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389107741) (lf 783720898397323308) (lf 8389107741) (lf 8389107741)) (node (lf 1728715) (lf 1044931880975925296) (lf 1728715) (lf 1728715)) (node (lf 2072701) (lf 8560081966206000955414) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11074084997) (lf 3457327) (lf 8560262118987189125158) (lf 11074084997)) (node (lf 59926403964965) (lf 116559910174766) (lf 59926403964965) (lf 59926403964965)) (node (lf 126457260597382) (lf 1135017065582280776) (lf 126457260597382) (lf 126457260597382)) (node (lf 15906709733) (lf 7969624018563054534664) (lf 15906709733) (lf 15906709733))) (node (node (lf 95118293049477) (lf 3342691) (lf 8707908152260916215888) (lf 95118293049477)) (node (lf 1369121227842879528) (lf 819740897712603164) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 100948774286038799349235726) (lf 972862741059141644) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906480301) (lf 9003056017858387312648) (lf 15906480301) (lf 15906480301))) (node (node (lf 3691241495) (lf 14362001443) (lf 3691241495) (lf 3691241495)) (node (lf 135801968320663) (lf 963857187447881758) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211661586583) (lf 792723704772952100) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664461525) (lf 972878684111962126) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 303139) (lf 117653516173347) (lf 303139) (lf 303139)) (node (lf 4228309039) (lf 9371810775139363586092) (lf 4228309039) (lf 4228309039)) (node (lf 8389369885) (lf 127555698122856) (lf 8389369885) (lf 8389369885)) (node (lf 17114833121) (lf 828753601907441700) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 2617434119) (lf 3522875) (lf 8707755012281399296048) (lf 2617434119)) (node (lf 97318390243469) (lf 109963377180726) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638012103) (lf 698134917183275016) (lf 15638012103) (lf 15638012103)) (node (lf 7449927751) (lf 7674521149379438624776) (lf 7449927751) (lf 7449927751))) (node (node (lf 9961593097067773902854) (lf 3211639) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 16308953267) (lf 7084369465202851627036) (lf 16308953267) (lf 16308953267)) (node (lf 5839167571) (lf 747682759824424974) (lf 5839167571) (lf 5839167571)) (node (lf 16040911023) (lf 7305658327697637818380) (lf 16040911023) (lf 16040911023))) (node (node (lf 963857191810515078) (lf 954852741669879836) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1007677) (lf 900815587817930792) (lf 1007677) (lf 1007677)) (node (lf 729175) (lf 1098968479434702884) (lf 729175) (lf 729175)) (node (lf 7986667575) (lf 6493929535256949604372) (lf 7986667575) (lf 7986667575))) (node (node (lf 810742502000967812) (lf 123155772080156) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 9371810785588483047582) (lf 7527136368864564609070) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 8523604055) (lf 1062958374113345606) (lf 8523604055) (lf 8523604055)) (node (lf 3326211) (lf 936849888569327652) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2751537157) (lf 3359055) (lf 972891881070067792) (lf 2751537157)) (node (lf 61026049810471) (lf 112163608428616) (lf 61026049810471) (lf 61026049810471)) (node (lf 1663051) (lf 1130512367248523272) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 8560036922513145774088) (lf 1908841) (lf 1908841))) (node (node (lf 10134659219) (lf 3539325) (lf 10134659219) (lf 10134659219)) (node (lf 134702859493557) (lf 810734797835272222) (lf 134702859493557) (lf 134702859493557)) (node (lf 134704738771155) (lf 1098963530759962638) (lf 134704738771155) (lf 134704738771155)) (node (lf 15906709681) (lf 8707836057283482812428) (lf 15906709681) (lf 15906709681))) (node (node (lf 1302683) (lf 810742501865848876) (lf 1302683) (lf 1302683)) (node (lf 1466539) (lf 109956397858856) (lf 1466539) (lf 1466539)) (node (lf 123159866671304) (lf 1062940781927301158) (lf 123159866671304) (lf 123159866671304)) (node (lf 1112522164304265398) (lf 7969930269934786052116) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 127005338427527) (lf 139648580960286) (lf 127005338427527) (lf 127005338427527)) (node (lf 12953526449) (lf 7527136372163099492404) (lf 12953526449) (lf 12953526449)) (node (lf 1585320401457315920) (lf 1107999867945271376) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211535) (lf 8707800041680603316260) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1335435) (lf 3227941) (lf 936849888703545382) (lf 1335435)) (node (lf 3154468875) (lf 11543363628) (lf 3154468875) (lf 3154468875)) (node (lf 1630279) (lf 918839882334961728) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 1108015258624950299) (lf 1990887) (lf 1990887))) (node (node (lf 7453250302387237781643) (lf 3318163) (lf 9076734941847163109446) (lf 7453250302387237781643)) (node (lf 7010555477762724118670) (lf 138552693194836) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323533) (lf 738675560435449868) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792233005) (lf 7969930263337716285448) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 99516339626117) (lf 12886237248) (lf 99516339626117) (lf 99516339626117)) (node (lf 11437512784544503480342) (lf 7379517371482252951582) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 103367511405016791359471638) (lf 792718756635082774) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007157) (lf 9002749776382260445198) (lf 2007157) (lf 2007157))) (node (node (lf 12819095695) (lf 1144014371850010678) (lf 12819095695) (lf 12819095695)) (node (lf 12685058221) (lf 9371729710346070769708) (lf 12685058221) (lf 12685058221)) (node (lf 1663131) (lf 1071953478740197424) (lf 1663131) (lf 1663131)) (node (lf 114852565098911132447113276) (lf 1044936278686892054) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1155205) (lf 3244337) (lf 9003056034351061729318) (lf 1155205)) (node (lf 59926672416781) (lf 139649654702126) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933703852103) (lf 1144026463994495052) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443613413) (lf 6124958618387998687240) (lf 16443613413) (lf 16443613413))) (node (node (lf 774704907278172292) (lf 3309929) (lf 8707908156658962727000) (lf 774704907278172292)) (node (lf 106114751783085) (lf 6420241642551826022428) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750412365) (lf 1062934733606715404) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298226494919463764140) (lf 5534689831825006821388) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 47830836371475) (lf 15033720928) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076626847213796245654) (lf 9372080983420424912926) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571270) (lf 891802896575283236) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135041812513980628) (lf 1107986672933322766) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1351843) (lf 1144052854756982908) (lf 1351843) (lf 1351843)) (node (lf 8523341871) (lf 9371846803936382615596) (lf 8523341871) (lf 8523341871)) (node (lf 14832804045) (lf 130854233006190) (lf 14832804045) (lf 14832804045)) (node (lf 17114603713) (lf 8560036937906308562980) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 10134560903) (lf 3440961) (lf 8781587024572645507120) (lf 10134560903)) (node (lf 130303739076749) (lf 117659958689846) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906183) (lf 698139315229851656) (lf 128107668906183) (lf 128107668906183)) (node (lf 6912794663) (lf 828752500516749320) (lf 6912794663) (lf 6912794663))) (node (node (lf 96217938911367) (lf 3408249) (lf 96217938911367) (lf 96217938911367)) (node (lf 64324987412517) (lf 7527136358968959959068) (lf 64324987412517) (lf 64324987412517)) (node (lf 14295916691) (lf 891797947900542990) (lf 14295916691) (lf 14295916691)) (node (lf 1144045712696983726) (lf 7674638245168773726220) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7896026205551422750854) (lf 810737553727979550) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1007679) (lf 918833285130780712) (lf 1007679) (lf 1007679)) (node (lf 6510288969) (lf 792724804284579878) (lf 6510288969) (lf 6510288969)) (node (lf 69826975031351) (lf 6493992585651732906004) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8412526040113556504708) (lf 94568603549726) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 175926223028284) (lf 7896107279136445759534) (lf 175926223028284) (lf 175926223028284)) (node (lf 8523603999) (lf 1098987171132375110) (lf 8523603999) (lf 8523603999)) (node (lf 3482023) (lf 1071957877390688292) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740205152082650513412) (lf 3342673) (lf 1107999869891428432) (lf 9740205152082650513412)) (node (lf 91276186993368266130636814) (lf 123158724870216) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13758980235) (lf 1130522262853320712) (lf 13758980235) (lf 13758980235)) (node (lf 15638257865) (lf 7305703361494888349704) (lf 15638257865) (lf 15638257865))) (node (node (lf 14161207443) (lf 3441023) (lf 14161207443) (lf 14161207443)) (node (lf 103915996881045) (lf 86866653413406) (lf 103915996881045) (lf 103915996881045)) (node (lf 16443449557) (lf 1130493676355878932) (lf 16443449557) (lf 16443449557)) (node (lf 1908913) (lf 6051198666989325418510) (lf 1908913) (lf 1908913))) (node (node (lf 10478164998020038606868) (lf 1135001675037114412) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056363) (lf 1144024264971190312) (lf 2056363) (lf 2056363)) (node (lf 761883) (lf 1098969578946330662) (lf 761883) (lf 761883)) (node (lf 7986815065) (lf 6125057705276382412822) (lf 7986815065) (lf 7986815065))) (node (node (lf 1035923583015338118) (lf 12214255656) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 581699) (lf 9372080995515052818484) (lf 581699) (lf 581699)) (node (lf 15101305041) (lf 1062968269717995608) (lf 15101305041) (lf 15101305041)) (node (lf 3162391) (lf 8560262117887677497380) (lf 3162391) (lf 3162391)))))))
set_option maxRecDepth 524288 in
private def p37754 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x642808128a49f181c2b8425b84b6093c1c1524d8a66492e3038574a493003c00c850305fa04b2923c3f7069948c644f882a8a5b188c36f40078a5a149c2d04005a36622e2001c06b1f7601b47f2865f00ca3c5c0018001000a001c137923103da063c416885910de109c286850f02b20cac7fe458f84e207b22a3c19902b115162a2858f0a8d450e0379142a48b136c2a152438e22191431352418c8a13fc8e0523f8076060c8fc5223862a488a91ec3f7035548ee3c08fd705fa3fea91cc02b004e3b4291bc65b0a2e109a1a0c89f0fd50cfe19f836f068148d631c8682a4670144047800ca44706e49115231837209bc0f6922f81aa48b6414922b91b21fe2914c5310871489e009800f02a948960078156a447194c02b81eea44311cc044430d80d210da184c30d06ce0c22894c06f2251487e2978432974b0e2c1c28387174905760198081002e030a0acc15d0032056290ec1bf007a075a90dc3b30ba646823a4c0f7024d1d0e3a486190e85486610e8282a42f13ec2d05215812602fa909c7110c8a1d02908c3cb0671483e07b8156a41b216446041cd836e00bc12281cca4171c448fd520981ee04b2903c123060d481604980e0a407024c06152018f221e3c3e447798e221d123bac7750c3e1de28ffc671040546761e2919ca3fb0394112809304d1215e1b1886510ad2136471884ca3f719a43d88772a3f3024c06051f782f605d406051f589ba1c728f9c09301c547c60e182250045474602791d0a3df006c31351ed8cbe10961ff8424a3d7425c3c09088a3d30ffc02d8426a3cf0b3c1c151e58efa42028f1c36b06fa09828f0c0430251477e0e0866d0c4d477643187e4a3b7110c8dd51d984de28d28ebd1d714a21c9c52551d78e521cac54f481d80fe207447587e6907f236441f51d58cfa07b48e9c86311714736474883aa37746ec8e6807e90f746cc43d51d187fe10948e7c07f10ce473647487e4a2ff00648bf51cb8ef637e28e4c44f088231da8e3c223053d47162558a78a38713ac479888b91c6222a8e0c46d237f00e420d51bd8c4e1e4c38b85a0a3770ffc0dc882510ce07bc3ab8426a3730d8c42d88fb10a123be1d883dc8fb723bc3ed88a30be546de47988e18f061f763ee88e0a36b0e2c3cc51b391d2219a8d8c1b703991e663c58798a35f017c04151ad8f160e443cc47138f261c4c2d040c981ee04a2062c0c5002203228d0d1a10be546ae0b983b9026e06528d4c173077a034c0cb5171876245c28d3c7370e62189a3d4c78d0ea61ea28d2c3950d3e1e728d1c5f523430f848cfc8a7115221828cec223057e0a928cdc51d23334494409519782e217cc274817e825704ac009812e811706fc01b864705f60772044c08b001e02228cac043082d1f4600687d10f9d464e3488482a31701b48c551918bea1eb48c7c8f9114146364718800a2f71814298917aa31714f4899518987a61eca8c3c63b0829461631781cca30707048c140e9a25a19cc07481510875460e19382008a0b14bc21c44f989f214142d051818382199c0ff517f803a038a8bec1b30b7a06aa8bdc45b0ae945e616b8382a2ef16fc2535175859e0cea8b9c043025945c61c583e0a2df41dc83c877f20fd3cfe07b815a9e6f3cfc79b877f1e711ece3c887b2a2db06fc0228022a2d7136c2d0516988ae454a464c8e91191459e29b85a099e733d467985a0a2cb456c45d51638c92011420c51618332457e0aa915d803a03828adc8eb103945660cc80e6a2af1c443bb515585ba0d2222ec45d22a7199421b51518a62116c21c514f81f20e0a8a3c041060204b2411c199228d1f663ec8822813f05ec04f514d851a0a1c1c1514b8136038a8a4c66b227319cc150480fa272203a40ac6c105491f7e3ef8814a28f038c00e8154a28b1e44101866d0ce21eca8a1c673086d45063388200a27f0704101513d81fa055289dc0f702a944e647d88a0a26f048408d8022a26b088c15251338cde10ea898d1270be944be339843aa25b070433982028fe723643f9487791f621da462c8d9118944ae388873ea25319cc100488f91f6223a43cc80711451f7e3ef8878906723c44195127a1c2228a44ac8a9112944963ee8892909f2254454884ea2470e6c886512182ee05ec071511f8e520e443cd48499092238c479511d84460a8288dc3e511e9446605086992219445e3348772a22b23e44765103871e440a889c34322230ddc154510f838607141c1510d8446099a885c47f0b4144263c783a70d7a1e8a874c78b21d1441e00880e2a20b019407151038f1616dc394879aa20343bc1ef50ff90ba201e4788806a1fb43bc1ee50fb873e09825dec38b070e2ef287cc85d108f23c44234491892216822a7c54f09ae13ba87bc1050e3e142a87ac2cf21e7088c1cf8382a1e305c42db817ea1df438442e50ed94f2034c4f450eb85960c6a874c5b70f3522b6322841a90c723a441240e781ce005c07447e38fc6218a3e6c7cd115a184a873c283120220de46a8836906b23ec41a50e581ee008a871c4db0a15438647888eea1bf216c86ec8fb101d436e48188179152205a47cc8fb11f143660508266a1af0e7c131480b87c21f8647c88fb10b50f963f0880a87c70f941a883e2a1ab05c42d5838902fd17e60b985d3076606522fbc5f90af217da869c3af07c5434634b837d0b41) (ReplayFast.packedGroup 6 0x125400352d383e248c421448259fca000c21e88251fe6111c92f8e62904b457c41252d191d21fd28afc6ff1fe9233646c88cc904b3fd49108e631fea000c9358f631fee199c7dd8fcb041605847c3864b009e06e43308ff904e207b441488d90ff218ec21e8825007e3b448af818f03323c5c04780d4a2bf000c21e8fcb1cc63fd431d8ff70cce3eec9358f6302c23e1c41280130c3a35146a181570a4e214400884fd0826120c0034825841620927fbcff5000610f494648258cbe013c6a28d430832106c2df84f5000e12542498ed11fee08fc4128f1704de499c41dd1cd056d20960cc915f104a23a441d809b0bf703ac13682b6800f001c2fd85a0a2bf197c0dc926d03da0c3c136915ea59f3d8c0b08f86a55f06e495752cd8d9e4b2e416885911a54a0e0cc8156a4e3004494a525f8072020a428c6070aed15ce47d885106c5000e7fa8573000601a478b80631cc601b47c3806f1f76011c93e928308be199410592710fd6227c41592670cba487c7fe40038ae6011c7fa8fe507fe3f5c001805f00c201747c38fbb1e2e197c96592211fe61444213886d113e20ac0dc83f7069a0c3c92f81f0a59701847dd805d1e2e3f2c137804700be3e1c32f81b907fe48847f98511084e21b444f882b03e20c547fe866325514a16187928187f60d3232dc5012381000e7fa8e630ae63f5c32d8fbb1fca197c94280031f96019478b804707ee0d34187865f0372497c0f8882d10b221bc9629280a4bf09f4940400380ca3c5c023820b24ce209447487e500fe497c0018ff2a4cf06e41059266a50b398c7c381651fe6497c32d8fe51f76011c942807f0cbe0ffc3f687eb10b2227c437882b084e04ec93652c98e221dc232dce6300d63e1c32d927ca58f12d495a92c48cb7019c78b806b1f0e3f5c3338fe5008e006c007801902c23d8c92492c71ff6351418783291ffa1c2432d87a50a0204a40968187030a0d1430387c90de61e8a963cd451a860d2c1a681fd05d60bd41e2826d07060a5c7fc84b5258a21ac46c87f90a020364094808f03063b42962c657096a1092961c1c122514b0691680d8a57f140c2bb45738ae6398c7fa92bd88de022295cc16325714aee43588d90ff20352919c65f00b606e41ff808f04de48cc3eb87d50f9e216444f88eb10de20ac3fb842703e2050c06a52b99ec64ade01a8080a56b0364915886aa5670ddc14f52b180660202957c1ed057647368e68824a55b0da414f52ab8066020a954c46f25191ffe47487fea4cb00fc93252a7896a1b3a952c2f5069d4a8e195834ca5430fdc127818303560d3c1a683cd253f0bd41758382a53b1a14350529b8306030294cc50d0ee94a5e0c181aaa453199422f9228a52b06640715293851e4602948c62100454a1e1ff8315246e49b4918d23110d949ee0cc91f2a4eb18dc01f845724cb129420c44a38946498e24a85a0a37714d42d0475b84da03922fdc5fb0ae91416331845f0a0918c60c1803b018115ce7fa875b0ae64a1c31486670d063f5c8c18f8708d649f2307c04f24b50cd61978335070515ce37991690c163f9402785730cce198c7dd8ffd24c6497c8dd4573809e3fdc3188ffb0c1e182c2b98ff30e921fb442c886f24b63ff438892648e9301fc0b28167004a48e47eb8f871ec6060c17e8748a4cb183c30587ed0fd6216444f886f1056109c932850d0a2249d47dd4573809e497c23584ff00fe1fb442c886f084e14342b9475b9fea49ec3ad48db91d622bc309465b8cb60ffc91b851710da1d8444f88daa48f0cac923528f8cca115c946c63b0d054a2e43686cf113e234293dd27b1fad4a2628482fd0e8949ee93d92879f764a1610592838dfe3f2a940c6eb1ff149fe04980e4849f00ec0c18095049e02fa93dc66723063e1c93d927d82ca3fca93dc1611ec649ae280863b24d549e619482008eb73fd4379875aa4ef1c443d0873ea4eb1ddc19b8f868eb73fd48b4875aa4e708ac1c1513b8372197418a81ee8eb73fdc7fa8fe50eb644ea935c04324d549b60dc865f03dd49a633391828eb7013c92f807f0fda216443783ff0eb63eec9348ffd246e3e1c33391831fad49a63ad8fbb24d20ca47eb52698cce49760e082008eb7013c92f807f24ba1d6a92fc025005249b23adcffd0cbe06e41ff87e70fda1fac4758859113e22bc437882b084e07bc3ad86130d0a49a292ec04f24ba3e1c92f927180fe0584012926d9ec6140431d926b88d6106a92fc65f03721fac936889f24d63f2a92ec65f0372013c1ff85331fae0cac0ac815b01da03dc7b1802900fe47443f387eb11d6227c3e7882b001a07b406781991e2d44ee7f98fd722763eec333925ea2773fcc7f2926324ba3f5c195913b24df491c7e5526d8cc6197c0dc83ff0fce1fb43f588eb10b2227c37588af10de20ac7fc92650d0a1c1c309513b9fae0cac89d526b905607b413892698dce3fe289dc65f0372013c1ff81670aae3d8c213913b10da066444f8f171056499e13781eca4cb0ffc0dc865f03de109c187850d0eed498e7f2865f03723fcc0278ffd24b621b4433889f11d220ac3f281ef00fe0c3c18a8167004a48e47c38f63030603dc89d80c902b6067427d853ea4c321b491881eca4bf460c92ec1651f0d496e1ff865b0a1e109a92cc30f0699495e007864509fe106a92ac1611ec5494e0c19251801e)) (q (ReplayFast.packedGroup 6 0x3cfe42c882c9da31ec43ba4e63841a19f26a2c3f9069d350e23f84a691a70f341a648c186420e0a32dc0770c52196a44ec00323f63fe493781b90ca20ffc106827107de07b4306882d10b221bc46984270d9a143479f486781021fe600880e48f9f19a48ff43f180061944460867c87df06e413891d4866f474c33e42eb807211b48d7428d82b6004c040425b83820cdc8a04203a20e0202002c0050cf908063e8886880ef398c7eb8077009e22747f240779cc6000c1f88fd704063f2c6a18d45041e3eec03b806f0ce64b9c1f791291f0e05849528f6280ef398c00183f11fae01dc7b1820f1f76080c7e583f705d63ff496f8fd680ef398c0018fe50ca20ffc22480770a1a109c43588d90ff20fc41078fbb03823f5c1018fcb1a8a350c9678f87064e01ac8c181fb0cda09b4146828f1ff23c5c25a80db01b2063c046808f07ee489c89e8ed1068e453412d83a1017d01de0018e631fca11241f8820f1f7607047eb82031f9601dc193806b040207ec336828f10ce3fe478b886b096a23643fc82031f96000c73183f1041e3eec03581c11fae0c9c0fd828f1e2e09b40ac818f01b501de7318f8724fa000c73183f1041e3eec03b8f87259e3d8c7eb82031f9649247fd83f724f20bae194834c825f0704194867103f901de7c38e6324fa000c73183f11fae083c7dd92cf1ec607041018fcb1a8a350c28083f7008604bc03b81fb068e0bac8a640778006398c1f8820f1f76350c6a282031f963f5c9678f631fca0ffc22487ed1ffa48dc43488eb00ee140428b87cf008604bc973866d1ff221ac46c87f906420c8c0fa8383049e3b449748f17096a023c4db800d0266035a974c09901c94b9e0e0820103fe0c848a6412f85ea061409752cf82c2398a3f6c1c10fd90fc6731800307e211447f984491fca10f496785010086106c30a86451ff610cc2979278a59f398c00183f108a23fcc2248fe5087a4b3c925c53124954b3e9678e62a43f19bc90f52e591462226478888887e33f5c1f88ff31cc6000c3c08ffb02ce3d8c001877f0fea3ff2971d0ff07b54b661ff92e2a4ab060c90bc3fd036914ae283921687e3000c731852b07e214bc7fe85311f0e1dec7fd81611ec6181c28184550aed2bfe0dc827d03d914ae96c83f083df06e40f743f19cc63f940278fd7000619441ff83f10a1a109c436889f1056080c7e5852b07f249dc7dd81b903da181c0d981991e2e09f43778ff88a57398c7eb800304063f2c7c3852b1ffa1dec7fd83f9069e0bf492a452b9f0e398c7f2804f1fae000c32883ff07e21434213886d113e22fc41582031f9614ac57f8fbb037207bc18781611ec60fdc1a482fd1ff62db6316867c95ff3e1c7f282031f96350c0e083290ce208040fe8067051a0a4478b81a11ff212d45b6813715fd49de193834ca4c306e4962827d24c147fe3d887709e7f1e943ba4b7980d6070419b91fe90cf0a3c1488f17258a3fe23a4c63f24ed080e731820316f214343a48fe5000605947c3853d25c91d260018451042e0ffc328804f084e219c47487e50f021d247fd4b798006398c1018b791fae05947c3806d02ce3d8c79f832b25cb1dfc7fe5129838244a25bcc0031cc6080c2a5867708ea000c10b84510aae2de2971c511084d163e0dc858e8407080c7f98e631fae4b8c29785311ffa3e1c0b092df1ec54b8e7f9820325b31154925489d809a4b640e08fba912714642c1889311c62272970cffd25bf000c3bd8ffb25bb0bf496dc3fb069d4b66026804b1f763e1c894c32722514b563299266a5a7025c2d0524f80d210ea101cff31cc63f940278003089219441ff821704063eec7eb83f10a1a109c436889f10564a1493643f19fae000c1f88f8725123ff43bd8ffb09fe493a944c3fb254549e63bd8ffc8feb1c44322928884073f94731804f0006112432883ff042e07047eb82030a1a109c436889f10821fd47c3806b064e0d340fd83d904da0aea3fac0031fca19441ff8e630892013c101850d084e219c47487e51fae070410b81611ec64b4c2b4804300fe48e49298183025e0bf47fd877b1ffa1fb6338927884073f5c7f28e6307e2080c7c343f19cc605847b18501249d080e027800308920c9c03581c11a8a350c0ad8159003a004c07b80fd031e3d8c96a87ed0fca066c0cc885911d23c5c43787f5258a3fe4336820304da0a5c06a8383011e0fc47688349031243cc05f52d7880a15c296ac04f0006112410b802900fd49369268ffc8fd7227c3f5807ea25f01bc89752d380063f94224865107fe085c925850d084e21b444f88bf25a60094280841b0c5219f2969c0031fca19441ff84490a1a109c43388e90fca085c03f52a98c9e19f2906c7ed241a19f28ddd20d0fd914e629c91ba9feb1fac15b889f1081000e7fa928f000548a60369228919701b429e8438915f1a143678613119623ac45751918b7e142a8afc43d086d3fde0378436904b17448c84003904a011c7f283ff1fea000c731805f00c201747c38fbb1e2e06e432f8ff70cc2198c7fc8ffd04fa12d428b831525a53fde7fa80032552398a27ac17d000f0f640d54003904a011c0078fe5000610f47fa8d451a86111c7f9863b24d6106420d8f630b7e13d47fb864b0cce19847dd8ff90372457c7e5820b04e205840f68f871052019446c8f170ff212d406c808f1da2) (q (ReplayFast.packedGroup 6 0x23347ae8f6588da3ef27aecfbf0efe1e047db8fc51f860fdc3fa92a31eba058c7bf48cd8112233421e8003225a21bc79f865f00aa3d941fb834d061e07c413e846d0dde400a7b2c46d1fb12336044843d000644b44378f3f10d62334255803922823d949708f889ecb197c02a877f0f023f8c1fb834d069e0c3c16781f104da09f4163839f1f16058c7b282fd0dde40327b2cf650616474c7b34f8b9f163e3a7f1c7811fc63f848e98fdf04fa236434286fb1fb93ee622c8fb89f0b02247f380891f0a11647f44f8581124bb43c0877f25de11647c292df1fe14bbe22c8fd49fcf11b422c8fe6a5db11647f4877f1faa491c7f852eb9fca21ec26352558bda4952974c3cf07053e362f681ac9f173e2c8e98f8ca5c3144454951838cd610ea78fc05323053bfe3c08f1f0fea058c77f52df9fde1fd40b18f60a5ab014c7f891831fa54b3e8e98f1e981721ec2644b2d823a040a58fcb1f165a04dc6054b1f827604e458f52cd8276109a962c501083549e6264867d090a49e28d4cf85095646a2960cfcd02c63d7a95cc26f03d9451632f826f22894a9e1b28342801b003406c44cb89960362949c039250f18ec20c487f8ca6197c7f447fd84de4582265c4cb0ffa21fa214c139085149f60318082a4f318a420c51a99efe014c7c28f891f0208348d4527185a2040a937c061010949b633192c8a4d33f6c7db820d1f8d0036915800c84030804212526781de00b404787d0a4cb14244564fe39fc61dfc7ed5261940e1304506524d925e130449f52498bd6068291dc47f013d48de69f8d410b41444e1e59112a463041c3e8522d80aa44b4435922b01ae036c047826f1d9547fe7f48fb9041a3f228fdc85b07bd47d63288424a3db014c137865303d947963358438a3b73f948ead2311ff5474e38887cea353197c1379157a2ae3f928d2c6410831465e01687d0a30b1c743134fed9e3a3c542568feca30744b432f826f22ad3c7625584a91e39458606c922d03d9455e4378f3f03d9454633681fea28b4b040f8511f861e0562868c685259923ee339843891e319748ed48eb8b56465a428c03b10a10fbe32983ee91d3195c93048d98cae4a9a46ac06522c1208e0328822919f07048a248b78f2a434245ac067010922ce02e80809163012496a48a9809a499a453c05b250d227e1ff923691371dec8f24899836e4612446c78b23491ea62eb87a882ff05c40bf419182e606420cbc173032d1e7e3c5879e83a306dc0e841cb836e072a0e7c1b7039d06060b88180832b05cc0ca419382e6064a0f8c1b903e107a60dc81e8884f0ffc21341ed837207b20f5c1b903d51ebe3c687ae8f571e343d548658f16447a3cdc78b0f35108e1ff842288530ffc214479d8f161e723d6c78d0f5920664328818901b219440648859152229a42cc8a911190b3642c82cc8faf21643eb47fd90b21ff2422c89f10891f5644f87d490db227c43647fb913e1fea417c8d5105d21c64788870908723c4421487591e221d22c1c8fb0b05212e47d884a90a7233c42947d3919e1f4a23dc8d908f521f646c887c90ab23ac42a47f191d61fc23e5c8e90f95184e45b8612910722d430948819166184a439c8b10c25160e44c858290e3226c2c144d9910a136242ac88109b1214e44184d888f721c423d484590e611ea1b1c85506c5210e4298362859b211416647d390860b32006c7d300191f2e3e5800c8fab1f5400647d78fae0032896c65f00b612ac21251098cd610ca874c05525893ff602f92b09ff7016c936460f888e183a7f9c79323e9073631981cc9fcb016c8f64fd78bba46a27e5c06b23053eee0369150820705e4081471d8f261c72117c1c3045d07fe0e081fe83fb07040fe418d82ea06320efc1bf03bd07760df81dc83b306fc0ec41db837e076a0fdc1c103f51a5e3ca869685b7071416d41d7837e075a0d0c17703411e8e3c787a29f0f0e5c874425b80d6096a465c66f11953d8e03592689e2f019c9494e6380de44b244ec5c522110fc624e841880ef0ddc1b8833a8007000c7f283f100ee227402f80551e2e49c4040426b89b614fa001c077113a000c7f984612495000e44e80030efe1e047eb8ffd1ff614f4337832b22ad0996132836904d5227603b889d00c2398c7f98f871ec60fc27c3c0771cc63fcc44e80611f0e01647f28f638ce6118421b4e6380ee227403092b91f0d22767c38fbb113a3fcc0b18f6300ae0fc403b80351a8b018c04048e38cde10da44ec07700ae0fc4230808900ed21460c18127003a02fa1f7c20d07dd20b6335843687e301dc0018fe507e220b421e84451fe649047fd877b249920b61f88fe500ee000c7eb882d1fe61dfc3c08ffd1ff63fe41958711113a3eea416c3f105d601da1f8cf8707e23d8c03b81631fe62006236808887e30fc47e5882d10023fca416c003247635147eb480187e23f2c03b8fd70a96041403983f702da2004471885f114a17dc1f1860714e1196e030808087e33f9400183f1087a11144288ff287e33e1c7f2800323a63eec10692871ffa0fc4314862d0cb63fec7f985090e2248ec3a243f19fca000c106865107fe0fc442c882d24da04ec213886d113e22fc73151d39fae01dc7fc92e0a35f1904932514180be020287ac3cb21e944f601c8080a20f066407048518a0221427fcc0610fd9398e00186511cc5) (ReplayFast.packedGroup 6 0x4be2981c16721894b9e332845f0d054a960188ebd02c2059c7d992292189476e33380311d7a389471091db1f6605848498f7d25ce0fdc952530180623af410a92f9808a402a97bc1611f6511ce86680311d7a389471084731dfa4be4980900b2606432c107821708924104849906925ee42aa981d301201618f421e80311d7a4c0c834820b20824c163338682a60700c475e928f0e0242ac22190bca60300c475e843d042a081c10890cb208241a498090ab00de454a980c0311d7a110c38090bca5f300c475e92f921960f9c80582072082424c7b18fb302c205947be92ffa4d643121f3c0311d7a3894710863d03ba076c1cf92fb1f664bfc820820b212641a412683e6a5ff01ac96743e7a5f63ecc7128e2105d20e0c1f392fd864a0d3297dc0311d7a058484982f91ef94be60188ebd004e3894710820f042e0854820909320d2402c97c801900de01ac03390ab1f663d540b0808f21d23df443482f90fe2075c093823102fa02a297cd2f525ce18540ee81db05d209348a68383064607ea97bc06f0ce64b9c97ac25505e6075a978c45708314a8633981fea50b09341c1447380623af4239900b042a081c10890cb208241a48498f631f6600c475e8e251c4205849508f7ca28b00c475e843d08864b627bfc13714b511ce0188ebd212611cc820820f041641a48658257255d11ce0188ebd1c4a38846a2847320d13516043825703b6487430a861705d24b9c8a6801703fa08bc191838288e7085c865863d1ec607747d982f904bb05847be408785e60972018cf7f0112021c8a2803120d211cc865820d1a8945167bf8087228a42ac03184612555451604380331efe4514328865f21964104239926ea28b3dfc8a29221219545167bf803120d24bc4942806100ba41047aa91ed10c622e493c9144a50b021c019808308da3dfa93cc4410cf9021e7bf8087228b49e485e4087806241a477e8f7f212600e42368087008e018c030805d215641047aa84ab011e4a148a24005800a1092979c02f047646c2978cf7f0c5a490486752ef8c8e0772976c615086d4b7e1cf910ca55f18f40ed51db9ec6424a7bfc03922823dfa12ec25d03ad3dfe95790ab00c63dfc8ed52d5893a42f2957d2af218a107c2a292d501114b6685e863b07e14b5696a846921794b567d985111f0a3d52957cf7f22ae3bf292cc511087e109a7bfcfb3218a3dfc7aa9259255d4aee01b8082a55f017495752a3806e099292cd25908b242aa92cd0c51f66107c2888545141611bc865803120d2084c849925920153dfe7d990c5011e022421e8f7f031e4a8c95b8051006241a4031806121564104288865f04de4aec21352a3a5463eca967c6670c7a48ce92e81ff03ba43d40ed4f7f811210f401890691f66431422c90ab0a8a14444f8909302c604cc7be92cf24663dfc82052cf806a00bc80582f9258319240ee52b582661f2a957c083006a4a8e0b18f7c806300c478e9040a4f311c40444d45a082018495840858c92076a018c0312196351402f8084a353095c0ed4d459f6635147be880102c64312018c801218a35147be80310412402c01b914102c63eca018d09323523d546a28f7d23fe2004018900b218a49660458781219d00c63298053006218bc92c8899212608c433e88b910c607b413683f7058d49663299247a2b622ec33e522d806e075a8ffc43d011135160448d4508da43128edd2b11df9351601a8d4522823eca6a2c03523b6351485551db806a196c820865f2126022421e8f8b10de3cfc1fb91a91eaa014492c81f104fa1bbc86651a980ba44f2042c03908de02128cbc01d0259455e01988b2a2a300dc040500d8ca6083c0f64ff18cbe016c13884a922ad1d6e32f805b10c61d6c0f64fef8d6e1c127f3c6510882109443591b310fa22e493c4fe3853a19b489f4fc5853a45427dfc023028e03827dcc3cd06793e3e16e812a9f17016496c4f898ab62a6a7bfc0350cb521fe2888f8284a7094c347887e9ecf17cc43888a29ecb0154874827325693d8616783029e4319c40ff40db81b63c76030913c9e2b08ac3134c0b98161092781c2730d9d3bfe284841c919b1a4c43fc095045d036e06d80891e06036c78780030112233422c8f151e2221fc2378f1a90ff10f41068eff10fe3c7277fd1db061e4a04789487f8efe1e047b340db8112036c7b2800301b621fc25580891dfe4b847bf4eff88de3efc7db877f25123f1206dc87f00aa022421e8003225a21bc79f865f1e4209bc0f8830f095621ac9158eff01b604dc9408f829e4321fc4668003011210f47908f811ec211cc7e685111f0b12ac5494f61811210f443f8003225a21bc79f886b2456197c02a84ab083e23347b0826f01b607c477f813723513d8646680891ec211b47e64f61919a022421e887f00063f3c20f8f2123523f1c2a5877f0f023f4c7e887f525813d762f681b29e4344b443481b900aa12ac1ff805f1ffa48b4765818f011e483c0ab8f5f01da465a77fceff01b521fe0448fb9119a0224001845908de3f241378053087a3fa48ff887f23da4abc43183d9117219f43168fe71fde3f543bf834f069a4b5417e832b1ec2058c8d44eff831e447c0f848cd8112233477f8f0388da3c6277fc08908de3c4c78d877f1eba3c8477f8f029ecf4b3c7904f5d9e261dfc9238f20919b022423780891f0a)))) (q (q (ReplayFast.packedGroup 6 0x3884193832306423ecc294826d052e07cc1c1808725f200940188ebd042e18bc7fb90ab086e10f415d4087a12600c475e82170092188c8558437087a021c805802b0c5e0aee03f87e70fd2456c41f81cf05760b748bdc3d9069d3fd642e83de810f00c475e808705e63bf40eb927b04623fd2866c83f056d188e0188ebd00923fdc805808705e63bf40eb82310c453fde32884491fed14a61938fb306420c8c046866d00623af402481ff002e003c03790ab08921944294900b1fef00ac6a2c62f093114a67128e210a5208c43118efd010e4c7a311c65100623af42248027011e49ec8e887e70fca0d0425587f1236622fc85e80ad1f1619f424290c50c52119420c452983ae076c1798617045e0e0a12ec08d0cda00c475e8e251c420a4412e81ff03fa005c00786eb21960854849900b06460c8497a8383049a11ce349822e84bb023412e86eb21950976046866d1eaa00c475e825d08e610f42248ff7215511ce0188ebd009249ec77e8473201600ac03f44739c4a388401e8d4484bb0234148866d00623af47aa80490fca46cc0ff806f215611243288425095603b637890bc81d3188c30b8744811b4c242948fb3219a11cc04690cb01da3bf412e917b20164c948349323208201ac0188ebd0092013c7aa90ab051e03a2992c62f0c9a491c979532380623af4026930980623af48668473011a432c0768efd04ba45ec805862f0add49ee013804900fd45ee8bd8341117e0974866808d21961934239867d0c5218b402290cf1816424a8bdc5291f6600c475e917b009a0124820927b1ea94c06298845511f549ee8498327104545ee12e80311d7a03b477e802708e601fa294d0930a52402c04690cb01da3bf402280311d7a4334239825d009615bc31690cf0c52302a8a2c04106024bba605c2fb03b91fbe022841a8adf009c32684988a530234865862f00623af4025825d01da3bf401390cd0c9a11cc24cd20d00fd097624c825d1f65126604690cb00623af422790bd089242ac22887ee84bb10f404690cb00623af422790bd089242ac22890c51c4a38840b08f7d0a0218148ca856f091e126429485230b4103b604690cb00623af4076843d089e112422890bd2156431401f849d262e105c30a85011f7609723ffc28f24fd03b604690cb01da402c31790cd0c9a11cc605920d0ffd302e0188ebd008e012c0248fb324f63d523ffd30108e600c403f8ebc8fdf45ec86243eb8c0a093e1fb81b481db4c0423980311d7a03b47aa804900fe03b47aa87ef2156433404690cb0c9a11cc3f28341228a232445f90690cfa18343148f03262e12b485e40ed81da3df43f790ab00d247cc0a2c0311d7a058498440ed80623af401e87ef215606fc1278f5500d2024c01180f71f66012c980847300fe1f943ff886301da023486591f301ca0fac0c7826d0a1a40340a29041061e4b0a1f5c06900623af4072843b04da19cc605424f807a4c041f5824f20d10fae0188ebd0092433404690cb0c9a11cc139807f0fd20d0441f88bf056e19f4118862d03ae0c04867424f9c4a388412b8183049e214417f82ed25f60e0c7d983eb033606aa8a2c0311d7a012401e808d219643343f28863228a4104990c27d20194c063f790ab00623af4015900b0c924c5c990825726014c860468704a63f09441c1531788a60fc2987c18301ee4a6e17c81268fdf00fc3f74c0ba01a41023f7c7ef181545167128e211a8b35148494c0ba19a3d5425a8473140d1fbe04980311d7a013c866808d219619343f780291efa4a6c242849d217a12a460547ef812600c475e9145217a12743f7929b218a059c7be514580623af4866808d21961934239930e8fdf1194302849d09a5001632684a9000913f631d846707e1023604680311d7a1fbc8559317087a45142238443218a42f49358f7d00623af40b08fb3033218142bb81ad036613f41ce818ca62f43343f790ab0cae00c475e804f0dfe41a4239863b262e41041388ff103da42f4415846706820fc403f80271df94c5e86687ef2156195c0188ebd011a1bfc2398e251c42019c98c900b262e00ac98790bca633011496753178c76119c1f88efd20d2402c132823b16914bfe021926487e300fc1f852d980623af422692fe8fdf023403491688b1f19642c7445d83064852046c6ff20d243340188ebd1eaa012413990930fde218c8d992d1262e4104333845d01b202340478efd263242ac03792c303fe0c8c152822325b2060c01d80bea5b33d5484980311d7a433437f90690fde218c98b90411ec6097222ec4ad096a42f4855806f08b91fbe849931f00623af437f9069009211cc86687e50fde01fc96c8efd011e4c847be92a502c242ac7d98657096a3d8c3fe9040a6434b6477e843d263e18ec021931d0832402c242823b01594b6621e80311d7a451485592a51efa00ec93590c5089a4b6298fc0311d7a0094015802920163df498ec63d26370be40ee5319a28a43a298bc65911514c560369152a627218c8d981ed1f1609b48ac8fb2a623195c013930f89524742986c47d0d2d4c2e167833ca28b00fc8a2510780ca441a984c1991f654c1e03291f2a60300c475e80250056076c80551dba3ba07b2239c4732602432c0188ebd23b641a410582112082424c8058f630082097612e8fb2a3b74c04865800f00623af48ed9041040e) (q (ReplayFast.packedGroup 6 0x4d061ac82e4a67f1a643d1533d911613ba99dc1f32421220e3ea8882a6731ac43538626a66f0ed497cc5d725f14cd61da87aaa66723dc834533187221cbc3cd532f912a1472996c2cf060d4cae2c884a6a653190420d50fda1fa1e6a993c5df1ea9388e2d787831c461e6a991c3dd21de1e7298fc597094d4c7623c848a90930e44424879aa6272134409530f8c8a1062984c8f90f594c0e26f8102a02f081c80b48e78fc6239a97dd0e10f354be63a987aaa5ef098432181dca5eb0e5c2db86990f394bae26d8540a5b71c7c18352d983c60c6225cc47909714b560828308a58b019c01152a591ea22142f747df8fbe12e2941c5510bed49fe1e087ab24cb436c0cb52558cd21dc2919c66f0865457636587aca2ab043c0bf50e582761482424c84905c9433e47e90cba1c22192862c30b217b0ddc13150ab8b5e1c9c3cd50938bb63d52834c7271f0d41063c1900b8fba23fa7e2c3c505493ece21085209f1f1d7c3d54f7d82760c6a7aac3bb1dfb1d543d54ebd83c20a820fec66703f9388e3ee88f2912b22544814e1f89061682458c04103ad22a6098874b06791fbe31e81d88a0f07640eb8615001e07fa1f3c06d08690d8e01b81da852701948724275903a4bca120c0f905b508d60338fe2828b01948ae815e819f0194941408d8c5e00ac3f387e522b6218c44c81cf201a0e3410e808c815700ac40e8528811b194c026900d06c607ba018c0cf0156032c04686c100623af470f8e2301da41040268145201600ac13a829300d201fc3f387e522b6218c3f7850724fe3bf41f390cb0ca618bc44c900d03de073c120823506c70b2c1db8283106e0d8a283c27500623af404680ab01da410402680cf028a402c015807f0fce456c149827b11523bf4294850691531fbc055829300d249fa427c653106318bc33e47ef84ea00c475e808d015603b4820804d019e0514805802b00fe1f94431829304f609b4806850788ae432a149c50721560a4c04680ab01da41040188ebd028a402c02680cf1fee11ac8654507a18a42ac04680ab01da410432f827500623af40a2900b00560134067807f26261f921f3c6e701190a4e13a80cf140509d6055808d00623af421e827b2156112413a90ca84f701a44164275811a00c497a8ebc828b424c05592db05f23df40a28649011a02ac13a804503b6039c8f9829325bd09d605580651f66424c97d92da81e7192423283f0819f02ac04680ed019e4102076c0671f89033e04680311d7a083c1059233219502ae0678087208200c475e8f550092387c711804301563bf407980ed218a49ac28090cb07ce402c015827500fe10f422792d5232909d6317802b0ca601243f387e522b6218c44c81cf116240340f782cb071a09d413d84fb8ae620c412543e7810e4104067804301e603b4862850101563bf47aa86490576188c20d8485093a42ac21e90bd1e3e12ac834925525d503ce0678087208200c475e8207041e402c849931d219503b60558efd019e03cc86584fd217a4b6407640f380623af422880ed81da02ac77e80cf008600c475e8f55009201fc0b2802b1f66424c987900a81db0f9c86580ed01e6424a1f3c7e5236602ac77e80cf010e41047aa80311d7a13f485e92d9225a42ac22b87ee81db0d0445f8087208200c475e865308a219f2055c0cf00860f9c86584fb24ca433c0558781218902ae1f390cb019e010c27d9265219e18b404390410ca600c475e820f1eaa023c0138049011a140420d84170c92121480580ab0fce209c03f88a9089e03b483440ab80623af401387f122b602ac0e7817d1f1d13ee043904100623af41f390cb041e3d5421e927b0fca46cc27d90c508ca115485e912d215513ee21e9093010e41040188ebd1eaa01241f390cb0ca6083c93d87e510c607bc18788a920d2033c1fb878106920bf486743e79eaa00c475e8027019e010c043904124d6431442790ab0cbe111c27d8467217a12ac8e8820707ce402a27dc0cf0c76023405080430836106428384fb0dd2129a27dc63b019e010c20c8485083613ec93590c500623af442790ab088e3d5404390410b22123c29f90bd09564bac2a98c34909f033c22b926b218a00c475e87efa2a601b40b28fb28fd700f40ed40cf9efa00c475e80cf260512ce8aa81ce819f00c475e8161019d03ce314862f0c5a402c8678045181503c632487ee819f3d543f590cb00623af40148049010e410410792a500fe1f94431900d0372194c2a581ef04f6033c855808d0cd63ecc03685310875033e014804900fe1f948d987e707fe474421384b3019e1f4407780f301e20c6c427851ca54b00c475e808d089e112485e90ab0cd63eec97b47eb80623af4014808720823d54024808d0fd6402c10392a52156197c9629069257220ac1a0807f25eb110c37490bca58b1bac04647eb811a1fac919c6eb20d11fae31e808d0cc200c475e8029010e41047aa804904164a94855865f11521a0c415843d0fd5464e020931c8e2b1c5416d4e258c920114919462388aa4b12294c62f25e50aee32480450839097604b9192810f3d5412e9069011a021c37390ca853708ec4fc408780623af410b808d0cda01247128e212126021c0fe92c324ba0a6c14b90ab0032003c0358ff71f66402c311838305d20b6c30c81dc810f424c0188ebd042e023433680491c4a) (ReplayFast.packedGroup 6 0x2d22383c0451a6e366c65381cd1036218c0218d03007231b400a8177248e48d43838d8b0cce357c7fd8161061e489c68f524788d6329c6cd8d37048a340c1b5837d04ce167c2c68379094e363c8c3848909fe368c18582e117451c1e31d8d371b36073440d8633036e340c91a8d8b0dd20ffc6cd859f0b2a16342cd88b71b3e189c34286570e0d48d6914920d82c2347a6d5c03918da010c68181671b25072e4ba8dab039525ee8908cee881f116c41641cb997e00940228039008625ec6a78c851a2608440e5840f02ce37fc0b08d2d241a382c44c881b10c605e40bb922702ae36ec1878531064e375c7fd8d76a41b00940b08d2d02ea05dc9148dd7009e01fc2218ded244e36ec1878f630c0a35dc0d78ffb07b220a441f82bc881f32fc10887e722b646c429486290c6a382c70d840f227f059c6ff440f8b3e163427f84150dfa129a0e5c039190a01146a782110086344c012840f081a44fc3f387e522b646cc8d881cb0a5218d416e8e0b1c36115c2358dd71bfe183c3a287111c4144fe21e807f02ce013c6ff84551bad36ae4ba8039241a25d49c18dab227e009463e9295248e20b463a939f0c66010c62f923522b622ec3748c8104261944222867ca757023c056524792ea36ac89f9295087a4e7c319846708a6320463a82130ca2491c0e65295847e0dac1be82670b3e163494a520d86d60df413389751b5644fc11f859f0b1a00e49069295894e1f3463c520d92ea4e0c6d58039227e08fc012939f036e010c2328c5f246a11944168c7507fe4a548908c5b011e483294ac17b00aa016462d929518c14ea610993a78dd2320291ac633038e08fc0e681d1270e084c170866d190248d4646520da41a317a9d1c17502ee18140d6513f8072315a6d5d3911b5625d4012817502ee25ec64f8633042244fc40f883f000e0af289fc97b2362327a6d5d38312ea00949d193a71b5644fc24c912119d51266027862b042e11243288498a27f013c1ff823f004a023c89f80450086352c68881b704220734906c81b103e1f2c3f98107015144fe315821708921944906927a9b574ea411f8dd3042e4eac413883d056e09b40218d0b2726337c8f68d6702c219b489f8d25064e36aa9d5c59f02f216542c6859b02f6456c0e6916d246d4ea63358453086d4e9e9d1823f12ea0dac1be82670b3e163425393a7091237a40228217000606dc294881b103e20fc15b826d2726338c024802502ea28744e189130912029402187cb020e343a9d3c23f06d60df4133859f0b1a129c50e53a5a74a372c2268dcea74b110c2238de4a7471b9c9c153a182f605dc14e80ea8f9b122450e47078e0e1f329cfc045007231929c1c37d06e64e0c9ced12105494e6643688d0a71b0c9c9135383a7224e749c1939f06d60df41338975271a25ec9cc53618ba64d829ccc17b02ee4e645a0539f98ca4e1c10b81ff0cce352a9c1d39d27224e0c9c38211042607fc3338c80a7074e0c1b5837d04ce25d49c8938d0d0a25ec31981cd103e23143508489107e4e6c15e817b02ee4e7c0758ce2a73f0f640ba81770c1206c29c1d39d06d60df4133897527224e344bd8c9f18ae08441b5837d04ce05ec0bb938316814e7601c8974a73709cc15b539984e60384669538d92f6354c9c6803919114e3610889f8a70b09c41058b40a39b09c432c804d056e47340f64975a71225d29c1c27301d632524bdd399270632fa4bad38512f60dac1be826702f20dcc0bd802303820a849c9939712ea4e649c68cbea73308ec11f8d4ea72f4e5c139826f1af54e5e2cf85950b1a166c66b939584e233ca9c9c17b02ee03aa9c2c97b06d60df4133817906e605ec0bb8d9b194e367c69b8245004607041508d5f12ea09f40758cda92f70dac1be82670b3e05e42c6817b270a366c65393911a6e09144bd84a7004607046af896b04121ba46cb497b9a6e09140bc817b12f612246c780230382186c6af841908d231b4103896aa72305e40bd916ca71b328c64a8c9f04de08f44ba538982f205ec9c65385a70a05e40bd9389047a08fc8b68c9ea71f477403f538d837e008a9c5c3b307bd25ee0bc817b12f6008a9c4c36b06fa099c0bc817b1222008a9c3d387040a084463453879a66082c632538582f205ec65f8023037e353c11d836b06fa099c488497582f205ec4ba8022a70708f464f41938272064a712c67300de38929c0c0a703011a9635286af0c4d4dfe2d4937da2021e729bdc7950d2216829bcc5ab22a94dde0a4814f00454dd62a2854909b615da9b9c22905494dc635686a30c4d4dbe39987390c4d4db62e88efd231e17ca618c5cd0ba230c29b5c61f0c2a1d1277ec3bb1df94da697f818ca6cf191497f841b26cb02e40c653638b2e16442a15361832e203e40785f2a6bf1a3424152a584ba1682125c387055e092a7e0ce69200a083c7e042a780d21522151c2a706e20a8a446c5a7254a2232125c21d04954d7603b82a0a1cf1f843d547af8d96439c3d7535b838e091a9acc5a910c94d5e2718102a67b019c0fd48f3a67a23ca9aac3c10bbe1eb29a9c38d03920b9a9a8c64303b54b6e08292daa69f1c5c272534d8e32090241cc78320161eaa40ac0cb10290a0e141881710714d2e1b082e2a6930b2c17153478b4a15642f753458c8e190c3d14efd8ba23bf23cfc69f0b661e7a9a1c5b31119))) (q (ReplayFast.packedGroup 6 0x32443748c810f02474c6464f65888a4e9a715c17902ea00a43d0929b192d384e0f6826d01cd373e0ba81771b9d378e8768a309b9f0fec0d5404b9ab6433440f40258096373c0124ddf806e4e226e7c1c10c692b062cf85950b1a166c657823b246d244e675826f1ae518d60bc817b0072008a2fdc26f13f50096890804b004a072c1b9837d053e05e40bd8039004624543719396881f29dc4e680a714350a6e4e08a05014e27e2056c7f1015903ae25484c88097009402580eb0536103c65d8c811bd2374c0278443004e05e40bd817722da352c108823b00fe09d43f4860b107e474425585fb19d50a6e025829b081e32040bd81790382008c0218d1102c234ac98086348e930584695470782ea05dc0d7445b80fe47742c7429ba2d2012c012837d02f20dac0bd8cbb190235cc105916d04c20a6c6a540eb8096009448987071976383c640802701d6116c6e78d73041601342c7882b068201fc21e874919d62b040218daa9b9f05e40bd81c10086008a560d15f24f5116e075804b0e0e32040128cbb1226383c1be817906d60dcc0bd845b0e920a946758273158245b41308d4b04762d02560c20b254235ca22dcd1108b618d60b38dfa81d7012c383891306fa0dcc6e9939d01d5057e0bc817500824a6a075c04b0e0e32044898e0f1b9e07040128cbb03960df40bc836b02f605dc320916d0936008c13080430c6a057c6fd84471afe03ac675415f88ca057a31acd111a9608ec10881b7009e0ffc013836b02ea0de4709830b0c6a0b849798ba31582041c40d80a50f95373e489804b0e0e383c640802519760df40bc836b02f635cc8b682611a9608ec9c24d83994635ec6b38d7f19ad355e0ba81770359351e32b91d092271b940e547a18056009c64f4529809e473c307404b83961e8437281cb0f421a2c025843d004a0df40bc836b06f2166c0bd864122da09844898c5718ca31e411d802f042614a4220844b103e31d463e87f30cd609ec8f28c5b0a5e4eac48884850c4e105435f87310e39244e1b5837d02f605e4025916d04c21e8421e802502ee114410b844f0892379465992390006372c0db823b0a5209ec8f2881b19c614c448989df011e012495a8d288f4305e40bd916d0f42012c012817502ee351c62b8c6518f208ec10985290896207c63e883f057a0f6430381ae9a8f05e40bd8451042e113c2248de5196637c40018dcb047614a440f883f056e09c46b581c12602008c694804302c2343a692c2e11685342e10b859f0b2a16342cd92371bb6373c11d85290c824a5424d8043082a207c68584ff107e377c15b81610ef609b41388d251bc62de46b347a18df2072a3a4c37d06e605ec0bb80eb22720c320afc4ff0829012e0128d57042e1d246c187a1004e012c9c8815f0ca2370c8e8800309564484669415f842e167c2ca858d0b3648dc0559325009a01246ed8d6701da337a025cd57004a1d243d0817902f6012c6a3821701564c9402680491c0635bc9d08ce6809700943a48d570f4205d40bb804b2722181c0d783fb1a75012e10b823b0a5202ac40f8049009620fc15b826d02be4e4c66747a1842e32dc7158fe3193e18bc0158f65068222fc33e864d0c9e115466187a10a5e47927b2c07f00963d927f1c2171c5605e40bd81bf0046010464b81611ecb057c64d4e2b82f205ec8b68e269b07355c3a4802503961b949d18d829c4f327c6578dc3809e3fda6c1c21702f205ec65b8e03264a351e8b68d4687df016c1f74d7f811e12d47b24d5b842614a26abcc57004a072c0bc817b1aad1d2601281cb02f205ec3a48c571aaf45b46328213264a33f63718c888e93009410b81cb02f205ec3c0877f22da1e843a48cc71b86355c0559325009a01247138d7f19ee0ca47f147a1842e332c6ad80ab264a01340248e2b1b064e8467c47498e921424388817b02f245b4320836b06f21e843a0830302f205dc0b2816719fa0cac0aa520d809e109a6d3c68b23bd00960128d869b4718240d64025804a103c6cb817902ee368c0aa832b0efe369a6d1cd1f081e365c012877f1b4e058c68187f50f02368a3bcc641252100962078d97246a00943bc803918d91de610a820f1a6e361c6af80411a0605dc9c6920c804b103c6cb92350396009401c8c6d089e1be46c7415f82f205dc2988156804b48d401c840f1b2e48d49239383004a364c636815f0ef201fa923c62f008a34da3bcc7e722b64aa46d39247004a01140218d371a06073c16e82e10ef2368a923d15b004a011469b9247039d4aa61a088bf2551057e0bc8177009e01340258d8b1abe347c298815f064e361a9c1c64103954c1610a8d87263634da94ac64108ca4a4624d8418a48f140427f8d0305c2368a91ac40f02f605e40118d97037e34dc0e08d5f0412243a7ddc60707f606ba6d5c17902f64a424bac61d0d7d1c1e37a81ca881f1bcc0e5c9750396011401c8d3718da36ac2078215040e365c6af863b08d64c12207c36b06fa099c4ba81cb1b36329c6d580451a6e09140218d03007231b401281cd103e20843f983410e0e365c2078d8f0912113c056800900fd103e6cb8d37039a20841a08c6d08ca103c7dd8d8b009e112403f4fbb9f764832207cd971a6e073440d8863048a31b42ca83730c9648d42248d8b081e19cc3378d5f1b4e1ecc02681ef0eaa2d5291acd37048a) (q (ReplayFast.packedGroup 6 0x21e25d859f0b1a02842538087190a035c2558dd700c600e431a84590c36106206bc087190a12ec2cf858d0142129c1be836b02ea16542cd80d700c6017c6eb8d2d108209a48b1846d0a824b846ff40d7810e321425d859f0b1a028425380a106fa05e41b5817502f618d48b68955135609a4053897c810f12ec2cf858d0142129c1be836b02ea04f4043802504ce01bc8768dd6810f36ec09e8027011e02840aa80d71a9e021c14881e9175e0ffc6eb4087827a009c024808f1c2e25cc705812f1bae0ffc043412f9ec6199c2ca859b00de1fb421b843b08be150a06bc0a1011e04f40aa80270976167c2c684a7130207a470b865d010f12b402480cb1bae110c96390e904da21ac097922b010e035c4348d2d00d60c9c0fd48698b2a166c0988517026615244db87d083d3012406585950b3605dc6a2866d05223f2c5d7812f1a5a15246eb80870956227c28b886f166e26dc09987d682ab0124065886902aa385c6a2866d05223f2c5d7812f1a5a375c44f808682ab21a43fb8049095a03641368baf1bae110c874413d804e012404784bb0b3e163405084a71aee06e40aa8d2d027a3fdc10582071b76366c6a791931a2607a407789810fa21fdc37580d9095a385a4c0c3ff0cba375a09ecd770092023c05089811c2e04f46a2c4bb0b3e16342538443089e375c705863b25e2003c37581ca827b023c0248d771302385c0aa8d2d004e49ec3f291b3027a44b41378dd71b36009c25d859f0b1a02842538dbb0dd6382c32e8d451a9d19762c6859b22c6011432482bb08aa184660581dd05f2142a0aacd7700921844564927b0fca46cc8968dd70cba218c0f7830f02a91976329865d1c16388422b88ca9593110c227844d1bae382c9148dfe82ab1f948d9817902ee44b46eb806d02a9260613e8659095a4582308cd770372009c024808f01960df40ba83731fee082c1038dbb1b36353c8c98d130c2207a406c87f70dd60aa45648981246107a613e81e88c2312b40f4c6eb1c2d04f60dc92d110c607b40f480d50c2204f43e54d45840e113c3298d44a1db12ac42050cd8bbe065a7fbcd77041e382a7f1c04127113e16315820f0cf93dfe02e91209ecb34c40b28e029c4f16dc1cb879c9a4b363c2548d8a99233f5c646d0df07bd317e6cb84491b15315e675844119bd2f1e25684ab1bb52ebe03792a092e7113c31782150add21b62db879c9083274450f80a7150920ee2cf85950b1a166c6718cf30952337a3fec17502ee06aa3fdc7fb1abe085c6b947fb8416083c6cb47f182ee27742cf837d0b2a0dcc2c6859b054a281c4fd80d319b6338c6799397095201bc66f46e18bbe4c9c86d91aa89d3389c65d42b984de2d020afc443262102a6012800f18da02a462d806702be0dac1be82b904ce13a46428c57047e01a463a8c6900ca31840bb8af5255e31940e6881b10c604dc7fd44e9a55e4e1a15cc6f302bd0806138883b0b1d057e01280a918b6315c0af826d0401057e62d8c6d1902019c634820d008e01a463a865f03da20a441f815f190a003c15c420182ee039a054cc5718da009400780a918ea01bc634826f0402320410691ed105220fc0af8c8505730ae415b420198da00940548c7500de01b41b980cb06fa0a7c634826f18e2318462b800f06d613a415c863704020984973919318fa058c62f4201a55e0802274cc6d004a02a463a806f18d209bc1b980cb06fa0a7c62b800f06d6099c64292af047e08069c38b4082bf08fc15b40a998da02a41398c8918ae0df41b5817702be0984632823b04024ea4214caf501a62d32100cc5718da319411d836b06fa098463c84ab143d057e3f88c6d015209cc644802500d631841ff8c57011e011c3708c810ca2057c62f80ef005a10a463c84ab088224b4100442998da02a41398c8909d210a463e415f82be31c2370c025001e0df41b592af0dc2099a214cc5718da0094007837d06d605d41bc929508ca494492b8267190a317c646823f010a319418593a91a4902a62748c7d274602a215cc23110d902a601287f1015207cc0358c6102ee31e42558f7f13d902a63fe84e918fa181401287f100d6318462b808f008e05d40bb81af07b202a406c922b10d60ae4644865708522c4a15cc025008e315c04780d90ff6210415c8c6c815313a463e860502ee05d40d783d9004a0ffc62b808f18da011c1be836b096a32245d78c5f0dca0ae41338c85107a08fc4b980a8975f05d492842b98dca0ae411f8c848fe313a463e80cb18da0df41b98c69053e09bc5d740a98fe200b43e88107015208fc3728c84975f05d40bb81ad0c0a1ff663c86e9895628d2274c54b083e00942ca859b09d231a40358c610a8214443748f8518f11ba601284e918d201ac63085110a9616542cd841f0a82315c636837d06d605dc374827319121b941338c85047e2c2c0698bc68dd300942748c6900d631842a585950b36107c2a086e903e61ff42888c5718da0df41b5817704ce321411f8baf026e2c2a436c23b26a231923fec37d01960dcc37282a48dd300940358c610a22152c2ca859b083e150451c44e98a96032c6368025001e0df41b9858d0b360784137829f0dd24e1c1068c8118e218f48c981dd18be0bec646850b09d228da374c02518da197c62b808f008e4ae43fe882b095612d44368c7919123d94213925b0a1a) (ReplayFast.packedGroup 6 0x325465188e91e3e330c3728cb28c1701cc01280710ca21124023816f02ee01fc3f288632366109c286860b0e02335a305c4490ca20094023816f00fe1f948d984270a1a218c039807102ee182c6af8701a23e3fea305c65102de11248e884ab010e47b46c186e51ad509d60438d9719d632ec012800f09d235fc3718e0e827f08c40ed40ab88a60094023816f010e0df41b9817723c61e84214807f0fce1f948ad91b30e020ffc055826d053e07cc03587cb1b2e352c65d8ceb1a5606dc13a823b011e1f443058af5027e109a3e5c3ff004a011c0b787a100fe1f9496891b30ca2109c3f88cd3193e345c04780d5027e050c4b687ca8fe305bc6e147019ba6362c56088991a7d10a6012800f18be10a422484e989d2110c6f44429887a374c657844f08a2372c3728d0a81571e848f18453004a003c0b7808702ee1c043f88869015613a45608cdf08522d02274c449088e4a546fd40ab82de114c3d087f10b3e165401280470b1a166c03f87e5236627ec0558955246d02ae3d0886923c60094023817709d202ac11d842919d5255666990e91aa521a662f8d8b19b6365c6cf864d096a47423f8c7010dca021a380c02502de1c02229c02502de021c03484530ef31b8c3f84453804a003c04384530ef1210622986f0903b18b43888cf68e9301fc93d8e2a8e03072c3f846f7887a1bc624d916283971b8c043416f810e05bc37981cb0dee190c0f48025001e19740ee82f90ff601ac37882170e923442378c6f303961fec37b81e9004a01ac37846f78dee365c10a8d368def085c1088d4a83971bcc0e580a918da32040f4821318c91bc63798d1f1b2e085469b864303d20094007930502c2340a32ecdb7042e361a0f4c03d03d117ee020815482df05bc04345058a0a31c20b7c16f0adf01140aa416f82de072c638816f0dee17ea24fc56f093e320231ac76d068517ee6db82151a7515be2b78d73040e352a2b7c20f042a34ca282cdb7041e358a24fcc69041231920f4c64304be076a0e5c1cb00be05d40bb8ffd093e00920e5cdcf03d200d495e81ca893f0ff40d541e983d248846e78d231a0e058c6d941e98072373c0e5cdb71b9e072c0f48d87041a358a0f4c06103d1072e6e781cb1a76082432d8d62881f127c8fb41e9a56200920e5c03702a905be0ba81772479055612c9350828300d409440d78c8e302a043c1411a26010c0438ded01ae119c70584651bfe05543c08e1a82ab0504689817902ea14240944141810e37b406b8469190a119489f40d7828205540b78cef00d2017403280d683631c04133416f82de06c40438ded039607a43808ff683d3072c0d880cb010e37b41be837303d227ec37882a883d305dc4ee80d3140d072e06581b11aee0df41b98d9b053e082c2fd41b182aa0504037806100d6035e6eb8c851a5a11242238e0b01ae37fa0aaca0302aa05be0448c8482ab05bc0aa8e0a82df050400780871bda05d42c6859b02ee085410b8d4f1b76366c32481dd18160fdc20d82f90362181428541558282003c0438ded09fa1c041be836b1b36099c10892af1a9d05060aa8141039505560438ded007e12748fb414586fa0dac0ba817b0182031401e826281c305e40bd81c100de008a046c3291da1021e0468087197e0df41b580e1028305d40bb923d1b7504f60ba81771f7504be40e91b081c3098c052c17502f600fc05f408d82f205ec8b68087197e00f40ba817b011a34b40978140811b02946eb808d1aee021c65f837d06e6038467784ab027a366c14f91d8827b00f40ba817b027903860438cbf007a05d40bd80e10283366c09ec257017d038602e8c85011a35dc0528dd70cbe011c0708087197e05dc105813d0fca218c709413d808e01fc01481651a26494c6ff412f814a375c070808d1aee019402f8cef190a082c78f40a580da34b40348cef00c63214070808d1aee021c65f837d06e6029412b8d9b053e09bc1058b5708aa05946ff40e181c23214227844d1592382c6ff8d2d01af49ac06b40e1a722018c6eb8441087e382c9108dfe811b023464280611bbd0236046817902f6110c6eb806f22d902360438cbf2722019c030806f00d633bc69680a504ae366c0468c851b76464c06bc1611a2502366428e0b042e0232052c03d010902366eb8e0b0ca232142558087197e12ec5bb91d108ea00a49298d12810f02840438cef011a02940708d76811b023425d859f0b1a0284253843d22c5029606b8c8503c202340438cef014a3fdc6dd91931a2604bc03281611a5904be043897a814b023406b8c85010e33bc25d817902f645b4013804d00fe1f948d988630fce06e42cf858d0142129c0ba817700d201946eb8d2d07fe197c7fd84270286050457e8aaf014a1f42046c0d7190a009c0438c5502de353c0978e0b089e0854317813d1aee01342b7807f0156023209ec08719de0284070c17b02ee019c0e5828f01c104be0438cef014204bc6bb8f1700ce0092097cd4f027a0df4050836b04d2035c6428207025d04f631d80d7190a12ec2cf858d0142129c2ca83790b3610f4221844d1a8a10648c38dd71bfe22dc00780150cca141427f9184825f035c642804d004e021c67784bb0b3e163405084a702ea01fc3f288632366103c0bb845708d6375c6ff865f1ff6496421381ed061e34b4286826d0289035e0438f7f19dd))))) (q (q (q (ReplayFast.packedGroup 6 0x33de033925c99e70b4c1c14cef8c3218543bb4ceb98d20c2a673c383221e089c3134ce38126099a66fc1d504c9336e64691aa99af47f466b806908e9335e02e91fc99a70e7c1749284999f00fc20e4ccb803a056a38bc7170c4d331e03081fa998702641174cbf85d20e0a65dc5eb07aa1eca65bc123031932ce36e8626995f1d943134cab8aae05aa653c2272619328e1d79100993f1f8c1ef4c9b874a02f41334c978db64c3264ac3cd0705322601e91a8990b23dc3f183e298eb0e7c09180bd031931b6360828098d30ddc1344c6585da09a262fc2cf1f71316e1cf82c103aa315e111826298ab1b4c36b86269817171c9b448258f1a20920e5c44103952f1e3298f8497070e2c9bf4529888e14a2427c213109d0016220800495fb194493c47cb8c8a1f2a0c9c5d903252bd62ef927e95930e3c8aa4ac184264c92557c2151b8526de026932090a7100c42948558806215226cc40309b10b360de82cc8fa706f43e9447b880211ea422c401108921a61c98868903b177c40e47e987761fa2207c397081d1ffe03387fe935716bc998479f872a1e7a311c0430c45260631e81dc92fb08348f6489f80b2227a4bdd1eb0ef61dfc84341ed8c8a07b2042c045010925b6237929291f701bc47d4955808a075a489c3c121ba23e42ef881d032a1d2c098854291d34d2c12348698b6a4e0241dc5ab071e158c2f9887926f120a6090818c903b0f043d547f5872e16dc40390e102fe4b6c7c347f18b5e04441cb817e8fd3175c7c747e78bae0ed43a990e707c51f2e20a85c726cd1e862e885f28ef301741514749826e17e2380c5cd0b5617ca37bccb9196e168237ad19b03291b962ec81390329182e2f9918f0f5517ee2bd8579076a1d4c99787aa89430a841528093258911c61cf90bd060911861c590aa881f16dc0c043738a1e3c2219bc0430a564ca218fc3d524910c7624984a10b4109d618f835906390966026900c83db010c77f41d982f205ec1f741cb80b6001209ec00f086d0366043808d04b2190c1b583790bf60c1c0ec40c7866e07b2046c087011a036405480c7027a49d463a413d81b2023413a8c790396316c09e8c7d18da02a40b781790b2a166c0bd841f095610fc78f8c69038200fc011806b18c215042888b82818f03640468275027a02a404380c708ea46ba063c08d01b2320463681cb18b602a40b7808702ea05ec1b980e118d209bc8f68829094a20fc0638231056d0dce01f80a884eb09d40e08373011a0364054817902f600fc0114275811a03640e58c5b027a31f40b7808718d2014c13a8c75081e320422288e90dca3222207c6f5010d09d613a80a886e7036404680a9010e003c20741cb811a036405480870396003c207808d01b2072c0348c75027a31f40338c6918da05bc0438c79087e3fc467e41cb811a03640e580a881b3021c238837301b200921b9c13d02de16542cd806300c2017402f854106e60df414f817713f6277450581391a3e346c1378cce827b04f4305806308c21c02305c60b027b023409e8087235e02a2305c13d0e024e8c238860b027a05bc043806100ba1bdc3a48d6719be47b41378829107e0adc32091af0462076c560474982de04f430593a30dee018402e85950b3e021c2c6859b0e92338c66b84411fe21b8c6794749827a182c9d186f706e601841be805d053e017c02381771bc60ffc0b78087088235ac6948641238246bc0dc91ed0a0232cc41392671a1d1bde02e8d8b1b1e336c22091c48c174e8c3058dd3011a32046cb813d02de0df41b98de90e02018402e86f718ae0a7c48986e88e034aac01246f780c201746b98f1f19d511c60078033004904f60468471027a02a2238c4710dee05bc043802500ba1de237bc08700660362305c6f3010d13a635b80c0811b021c379808c88b7019c8f944538952351a214c1130222271a1f7c1bf007a008a13ac641262d072e0bb91f2827f194c33e408d811a04f6043803f01b312948fb408d82de021c012800f008e114c046806700ca072c09f827501b2328c6b38d1b1af6009c328931100fe35ac3f291b31f164a546b740d982de009404680670396021c229813f04ea019409e80270052329c65780d91986325c1f7862d19561fd4663413d8ca600940328047001e05bc043807f0fca218c806813d04e2362c68f91d102ca349494a8d92827b00940328f65027a36fa13ac025008e365c65d8d731c1e009c22d413f804a003c214813f09d2374a09fc44904e9036665d8c9b1946332c22488a68157218c8d992cd1ff502362298025008e05bc04380ab011a374c6c58cdf195e023c13a927b0fca4b4409f80d904e6072c6ed413f9b16009400781cb027d09d622786f71b9504fe6578cdf010e376c5e38dcb0dee09cc043864302de49ec3f4883f027e0ada046c0870156114c0128047001e05bc13a84490ca2182c0358701004e01fc8e887e5068246cc45f8749199e3e2c673808d252a20ea046c04700d6333c44f8cf90ca2021c321816f0d821a2c04691df103a49e23a4c02500d6021c25584b5011a34a43728d30811b194402384270a1a021c44f8f8b011a1d243728e02811b37c46fb808d1b5d1d260079295010d1c06328844902de021c64a8c9b0e021f948d984251f1612ac65b929519651c063a48caa8c171124012804702de021c3058027194e) (ReplayFast.packedGroup 6 0x4eae04d8482a753007400c80e4a4c716fc93153a78d32099269dc5571a751c6e38d84e305b54cfe15f83c507364cfa707c3c11c1d4e8e1e5911ca5370ed494d53a1803a004c0604815a1ba23e440a539f8e5e16bc0898848a73b0e149c65397a02e2b229c9c2d506794e469b3885aa71b0ed41ef538990b64e1e47c92f8a70b1c443b94dd7879e375a999c6650c4d4cc600780e4a39f0f348e7429786ee0a5a239c29908e5045699993308217042c08a87d6a70707cc14f5381865a0a7a9bfc26326d300f44c04077850e01da9b3d0dd21994d4610a9048a697437447c88a906ee205299fc223223223f44088814a667203447b9102a66316dc5644cf78cce33da995c85d1bfd44661cb85b7100e438488c481587822052992c6150e81446620791190f394c8602292c0a627050c2ec831b26260652988c6390e814c16009801901014c06133826325e700f497752f18426084474752e7807a00ec1814cb3870e092236dc6db196523861f1874b11c2217a970c75520814b6e00781288193032493f52d5860e010418252d1830648c2966c5df078206522e0c3a30e7617043d152c7806649ba866c3c121994b1693f80370605383e1ef90df1c1d453665d832b063d44860bb83cb064e0a3c890914ca57310ac23a52b5845202cc91d52af818606323ccc2370f31439e38f92d4a1a70ebc86987550bb6439a954c6c101960a8a952c14d26754a8603582a2a537370c3d642978f620a5a949c1c303820a8276dd04b1f8e091476d5291874232dc0919230a4cb4d541e085df24c9116e152845b05414a1610a8e7ca4ff0c0c91581daa4f301748f952738f2a49ca14bc2970675499e14a9210a25b23e4896878d077205cc86e88f9219a0c4406592670ae549d647c9354a4cf086c1525259829a051c0115251a48e01ac14f524992f6423a188c3bb0bbe2074188819499e71e4c6795247854a0a7c336925ca2d716fc8b54473813211ca627c55d189d360e2e383a11b0548f695b92b103193df63ab8f7c912b225428c523989c61682636c38707c107860f08c6ca46b1c4c39f5231a4561fac18148a98bbe0f0486e88f9115148ae1818647060d48a6036815aa44f15cc166c2cd0c2532561678c948f5f176c3d75221872a42aa903cd0b070547b62e286b30f4547ae48188170dc947960a890eca3c70f640da4883876a0f820f3c1e703ca220a8eec03f242947662f481a0a3a743bc7c351d182223ee28e7c5e902a206828e2c66f0ee54616338877287cb0f944815017a1fe0f7a37ac5d90de93ed62d891849c574ac40198e2a9cdf39bc7e790171d0939be737820f042a3ed28d4c14d028e47c28cdc67f0e0946262d88389230b04440bf516983ee0aa28b0c05d00c20a7a8afc37705de098a8aec20f209139be72e82091cdd385e1cf81d31c2d455695b8035003204a289fc01703f544e610b820b204544b63609354a1e30e5c87851218b26068288fc25b197536fe1e085df1b7e4d52638c65d18e13db67cd8e8b02c23db2711c3c11c45403602e900ca1db0b3c19c4df7872e37da6d9c3970b6e36ca274c4e904c1439639f8304a17b1d5457a500d873e4adc958808103a60c0c1bb826098eb170c63a4ff78706167404f4fcb8ce2019c0ff4fbb8cc61dca7dcc39721e220349994f8f89ca16827c5c5d907821fa40a18dbe9f0b0efc97c4f7f85da0e0a7b2c39f03a6047c181486780ba219a78fc05f0341388e111829f223a032c3608e2321993c5e33382a09e2b07542384f0980be01740d0428d80be0a3277fc1f505413b46152829f0cda018492e4e2b802e0302711d0db26a9373e1e98dce9c43489c8a04e1b87a243ca62dc6b118b5385e05b82609c2704dc18d4cb78b8632da707c5df2355382e2d984890f39380e00781fa9bff0ebc1ef4df7a1e23e1c6f8c1051a2d37b609d875f04e908d62f583d50469377e16880f70605376e1c5879a9baf1db43d9458d90b60f8a06cc58d267e03626e9c39f18d20c0a36ec6dd2311373e36e86db1a45366e35b82648497092c1c388331b35233e1e986dd054219c465d4235919e08d465d4dcb8bb645726e1cc9f120936fe86d81949153207445481949b7707146924db7876a440240ad355102a43326d9c79d2236103a6d7c5852655367e3ca82270705347e05e8d1e9b3721741f04d97889241e26c9d0e10f39363e0bc82d121e535ee2db83971af605fa696c0df1a59362e37f82a29b0f1c9c2ae8e229b07047c9b24d7f80ce03926bdd11b1f0d35de2678fee9ae7074c8fc4d6f84d21bec1304d6b873e1ac40ea82688317062c05e92a49acf01ac0ff4d638e7e0c1a6afc119023e008a6a9c5dd2355064686f81909a9f0ecc64686e49a971c7c6a3c3a1240d351686f81969a7f0e7c1bb82ed04c12de609181b4919f2de44678067063d08d611a88cf00d6068269dc13b02d134de0f1900e9a670ddc1b4837d1a0534c61bb8369060934b606e80229a570c14183804103b534a623284a69a4b0b440114d23873e43cc88782d30c4d0a0e7eb83bd05051de603087789a3f171c0c64d1b83d20c2a68bc71f061532be3b58cae9a27003c01c843b08e934461508cf70549343e3ab90e49a1711f423f822e9a0f08a415440a58b1a167c05284a68ecb0f4c3c8876b0eca340e8878f15070533f642e90e108c133e61d7910108c1)) (q (ReplayFast.packedGroup 6 0x3e1a781d2cb1e0552de23e84a6a96b0c3c4318ffaa967095c04254b1809a082c03f51e98cbe47a2a57c7ab11fa52b640390f083ff01840ff52db80324b6aa53c1370772203aa52c5bd0319438e2dc856721c54e469c883e2a9370e2c3d09497993e22aaa29d1b71bb513ae2ac87270b66135c2e6934711462224275544da8a6513435985ab294a272ca5389db293616944e994530b82271c1c29497293d52ae44294a98ac617da9edd3db07bd529e3da9452a94b1f0ca2953dba7b62182a51c3d927e552863328432a93f17dca4ed19f2719525e2d585a513a651342af9496a93716ac2d289d3289a52664e884c1292f10144e65423a8464e32354c6a926191ae635c87370f4552561e092f8a9270e141ef47df81a61f7a479c5cd0aa217ca397c9ab0e5e23ca8c0c06723014de61df860a992f08ac64b4dcb877e372a1bec38f26f10dae1be808d0d320dac13344a1a5261282474c38d11d13efe0328fbe91e3016c47854918742357c6dd830aa91f10345968022a8ff0e24a3f548d842608148194b83875e2e0a78ac6391e294c262e893090be550ee0e0943aa9170c1497f8302a9130e543cd548787260602a42c3650679520e6db9342a9030e2c6c94ba790d22e9aa3fd0170301511631d9444a8fb201c3f8547b8c8a1072a3cc4ff060d51de2e885d313ed51d60358674a237446c9a146e587661b92a39c3770fe943663fa840f06ee4362a38d343143151be00b800f017d51b63398626a8d7142c39e803f0831333e2528ccea863096c29f5429842a081c819422d845a1a5a823d431208d33ae67584169ceb50a4754820d1ce951a62cb85890a15519e1d187a2a6134c2445054658ba24cd2a31c2b3145151862e883b52345517e8cf83e2a8bb03ec094545b857611c2a20c1bf288135ce1cf82631ae6099aa2cc5c90f4548d63229234a8af39bc1798d9918de083c6b05455876a2092a23d4471b1150e60339438a8a716a42d589d8a8a30ddc1678d10a89f004c168811d24fd32de1d08cb69583113c5604b2d89be2cb2a26c5ab0b4e273aa17c07d02d53fce1698ff28987512ca1784c2a8972a0c9b68a56992b05dc64a54498d6a1702a23cc73042e36e28aec7f5114544e689c915ca88b00fc20d544387120602a20c1c304c5501ea0389dc91070e2c44144c3951e130c541543f8ab629b29eec3a11abe36ec9ee543d8d320232a1dc6730d4950e699e8f21261550de2d385a5150d50d61e093609de708f411d8ef2a7c34f844ef5433a2c610548ca8645061150c67468217210150be261942da6da2962a15c6390c7a0c129f7d3ef14d150a61058217206d509e31d841aa84b16a42d28c2ea8471f8499a5421876a43f2628c55b0aa63142a0fd1270f35216642c8860a83b28a451f82af14e9506e2d585a70b4a2b8a675c04519d5457e1cf915ea833169c9b6541787f61f22a0ac3a326de1e8a305c5d10c152dae5c0936d16d544e689c9415041a39c2a0ad1391d1d504e4e08a0f23a22822a08c3a11b760c1c18281bf1abd503e0ba87c9240217242d04b2d85a22cb24bac61512e9503612d82a2a8171cf418254098b5216ac2d38ae6a80f277c15989e69fe71cd47f954058b52169c54654038c821afa673c39f19cd2bc62d485ab0b4a2bc2a00c46117c942b684c90ad08923a7a862c39f21894ffe3208414999f190466753fd87160f7a95dc0632575203e2e9880f032935161d98d44997f32bc3d942f385e632fa974c791059e4ba29fdc19902054fe69fc93fb0412085473853fb9cbe083c7db53f99fb6408c1038e8e9ccb4fe47328209042a39d2732ce65041e3ef29fccfff1d52081c81b53f78c8a1cfa675c39f007e010c6754dd3869a374a9f2d3e513cd4fd61bb836906154576807915d1cf9163686e858ca7e717b40da53f180ca019c87653ef94660abc50e53df8b52169c59953d5870e0e2c4bf4b47a7aa2d1a9e9c5a90b4e30925e6c4d7179934961d08175221e34941c14b47945e4f4c9ef8b46a7db187c30a873ea1cb06fc0e290e4a1fb0e2c87e53eb93c2279c15889dca1cb189430d90e4a7d311841c59100a7cf43849a153e593be0abc4f04ee19dc209147e653e3804e12629f0d34313e94b661db92d8a7bf0ab45004c418b52169c2d28c40a7bb0634011858702053e5618387111ac748ac6b14f699f2a3a0c0b08f68a7b722142fb53d5a7aa284c15989faa7b30e1c1c58a26a7af173428c53d1a7a229b2665c01719954f5615782b113f14f4e1568a18a7a30e546c353cf876a202c97c533182ee4cc40d053a789aa1522436c397100e4384207886d01424e9a9e6c4db12254f2e1c18321053d384e1dc8e12a793191c3a052af803a004c957533187060cc619893c8840701741014f3980224cc2792c011001e038a0eec1dd0032186416d47178e2e1682789cf251e26082479c53c981fa4f1e38c82daa6270ee4989500ba0161e1268fc3a51a3d4f168b080809053170c1d280b710514f0e1048ea0a78317a4922534b87964d2a9dfc38505c94ef61ec81b2a777010413053b987161e729dbc03f24054e169c2871126494ed627085a0a37b19bc8de454f8226153a709c813109a384a9d9c21d071a210a9d8c6b71935384e1658e128a5b187c29651eb878247ac97c51978022465a9d7c0b703190b7e419884305be09229d6c3a70705) (q (ReplayFast.packedGroup 6 0x515e6d0820b1af90f96042837f06da099c05080730976530c99081b10f1e1e4423a870522c619b433486d71936515c96b8ab916ee2d5c5be8b7f0b6e0e5c0c083e51b95515e2c985990a7e01cc25d84751bfa375470a850f14f9184632480450b161664308530784b2142a96bc07306fe0e041ba9447042e515a8b6c607260e45b496b932106da0dec15d84ff0a02536c18353078c0e15d48b6c6990976530c04280450b3a164c2c581bf29d2129c05a80bd260e03c428084ff21c645b4a76866929d553b6a7480850b3a162c34c84bb094e02d498380f122da13fc28090e3017a38a4a6194ed0cc61c12a76c0450b2606fca75d4ef26e945b6a619321086214c4596916ca60f0214a74859d0b161a6425d84a7016a38a4a6180450b2616640df846b08aa53ac98384bb0d321c12983c6690a924ddc98354eba9d215ac22a846b010a16742c586990976129c05e80b51c52530c02285930b3206fca7594ed0cd21524a77d377035953b62c983750cea14cc0d081aca9d7530c324879506fe1e4c2c983750b32477c33882a50a9201ac8b6814b03f553a68b185690575539e2b1949aa377083c32991baa9cb09c48ed54e38ef600c2a6cd1431af153562568ce0a99f323ca0bc77b0f02324c4db8c7ea6d3018c8a851db841601348ed94b0a63737d43bd87811bf226dc6f34ccd99da33741068cd8999333243bd8ccca42f0964656463d8c7a30ca8ffc0371165374602a84ab23e91d6670e81e9199118f633f86268a8f3fc470c44fd8f261e4433883290ee50fae3ac88da84b3010498d41b1887a458c21e80f103620fac020898106f6464c8a28d470c7a076c8ff8259087a0dfc1b6926b09fa1bc424e82670c12485a27ec54718ee37342268dd083630fac1b6858b0f1e1e441bd859903624da427e94cf0a160c1c3039416a99f47fc12c82fb09fe36b42a3c54718f610fc63f45478886111c6f341b1810a0dfc2ce836d0b161adc0d884a687d753548ff8259087a0db41bd8c831baa0214990916301e2111c2218c75299e37ac2a384ff0a020fac18354d584b247fc21e916325765354a6c8c77088a181463f54d9889211443028dd0a9ab09648ff92bb087a0db41bd94d918ee1114a6a8c7ea9b309648ff92bb087a0db41bd844908a23744a6ac085264203c42a38c7509fe14040da83f7060d4aee8e48c7b08923732420ce2922c5151e2a380848cf3112c21f8dd484b310f412c92bb0cf1096621e825922c651e44208e28a8f34f8c0df864924f635d40428d9904165362714c59d0b1615bca5984a69083192421e83f1108202141bf836d1c0f1c0c1334259889e114404294c328f21deca6a82591bea38a470354798b2606fc2c587950b3a0e0432491bd010a38246fc8e298e06151a4b8c7950b3a0e042c9858b037e192407891bd09fe230e716877b1c5119e69f18c830cf2164c0df858b0f2a16741c08649237a324c21e80f127c6320c46194e318f5230ea7294c30b2606fc2c587950b3a0e0432491bd192649ec635843d0c964f8c641879128f2230c431867b001607bc3aa8970a9cb06fc324927b18d606e4a61866b1916164c2c587950b3a0e048de8c930c9610f402293e31906539463d884128f2321c462868510e61c2464780d718e5539621e80f129c7112c63f84ff29c31dec6475479a98619ac6459163090a02141188841253a321aa36cf3f03e14f8e0df863d26654f266dc92959b8a1e046da527b8f2a1e4ca36520d81e21404a3c52098f261e448e5c6710ee126de3c98791136d47162c981bf0c92162c3ca859d070246f46c282590ef6360244fc649113e35b423283f10de232949f18d78913f09646c0862d0892013ca618045000a2bf46be88b9117e19a48d983411b0a227c03f8d1d0052340417c8501241138be3c9879123892db663d844b18fd26de337852f0ee1235632487950b3a0e042c9858b037e1d1c3168de11c0e46f43bf8e2e8e8f1d1c227867c8e8f1e542ce83810b26162c6e68df5237a472a307cd9112fa163c6f98dcd04f633922a3c04506fe0db494a42598f261e3c9e440f381e6194c5b68da50c921e4c3c782fb0e8e142427f8d0502ce3652079d4c30ca601340f7830f117222fc8d9834104b2368433586691b1a36a48fa92230c1e34846ca854719ba12ac93d8d9101e632a212cc9b719ba22e48d986490ca601340f7830f04b209b43ca859d0702164c2c581bf11aa3484911813b1b5248348de8d8ca9bf01a407251bb8cfa46eca5852998fca46cc94c91e8a9bb194c3c9878f0fca0d048d988bf23d219f43ab862d1c5e4f2617d93c8a9b70fec900529581e64a541334547a36647a42868546a9b3530c3358e11046201341008d98819f45fc06751d5a3aa47a2999c7950f264ccaa6bcd7102ce340264cc02700523262a6ac78f0ef6531c6e284ff27d9534e37d8dbca9a313fc39f54cf9bfa112463f4fbb8f261e447dd54cd8a821dd2a65c5030e7d532633586dea98f1dfc6da54c58c2a1dc2a61c7950f2606fc3248626a9831dfc6e44ce99ae236544be8ce8a97f03c426682baa97b083402d80c6a977014c106826f018d3b4e11e8ed2a9731914871424185da0902350c685048a1a82063c653018d4e061bb9380a9370ed42d4949aa5970ecc2e991a29b9f1e446e74cbf879632fa475c85d10c2201c870888511d6) (ReplayFast.packedGroup 6 0x210a2a3c2c125bd14a61cc82cf068a1fd2264d47d114511a6404888b09d9119e1cb880721c2382c20744658ac617ca229c71f020a35ea191c32311810fc632694bb12fa12b43068f02825f013c015812e87cb4c3c285438184264112127c68511b1050e337924281d7011404580e11c49022e075808b0286379ca6193211b620bec6fa87810efa37e43318dea8287093c990814305f64514684838108d202221c0c16718e5093e0a180eb26420bec6da4143810a03ac0a1864904b2162c2cc850b297e0aec68f849d09360dfc1b6824f04cd050e075814308ce4f220a1c36d0c9202141bf86f107e2381a075d32106da0dec07980eb08ca4832075c0f31b62022e07588010116530c0a186710cde03ac0228cac85d7531ca608e0883630e5c8808e26828706c404594c11b6a022e0a180eb0c92162c2cc808b260d07a66c68da90a1e36520a1c2bb0c9203ac8e08143010a07a435b8e0083d3192415d81b1028602143c9878f0e7e1e0435b8e1c836303ac0a18649010a162c2cc81b108de11b470681e90116096428586b7057507a607581b108de36e20d8c08901d7050c32480eb03d20964175838103624f8ca3c856f1c1906c6a61864b036237646ea8d0d0ade198433380291b1a3774a728d6887030bac32481e904b24c8417d80eb028612eca61864b010a08c40d887950f2606fc1c08dd91bc234342b7862d0052363410b91bb0e8e35a445e91df107e377415b939b02c209b46708d27064e4cf21c0c1e909760e044208e2908aa184415d4381837e192493d81e9238a530c335932105d606fc324927b0cee4b5c0f482fb01d6050c25d864b010a08c40d8804d0c7a01fc1a088bf11aa19f422a862d12e208046d242eba64207a417d80eb18ee323c9f19417190507a663980eb298607a43398dac83d30bac07581431b7a07a46d694c30c9606c433583811b123704a728d6485d7050ca6940eb828603ac2b78c871b7a050c2b784bb1c520aec42094c3008a035c3088e1d08d638341758e190cd2538a175c56f028612ec4208e29057618442358e0d0c92096468a804501ae0f9410781611af234bc1fb927681d7107c25d94c30c921e543c980eb0cce477c1758475010a12ec7f7916285d70baca6180eb0f2a1e4c32491df0cce03cca238dc1099212ec0d883e508a6451427f8c99199e1c12264c1431c1a38440f4815f19790f96027814302be0014316875885d7107c25d80eb2986199c0a19321010a0db43c7879106f6321c35b9163057611d42b684ff0a021f241fd830681e7181ca6d40eba98606c407982eb01d636646b086611b4212a46c48fe5232621ac682887d02ce13246ca84850a5103ae0d894c301e60bac0a180eb0cc219a47068d751c2a07a4105838111e103ae02794c30c9606c41f28d751afa12a42128d6510d6464c43e8d0101d6059c2428d710a5311ac8b143e58286530c0d8820b1fe2386470881e90cc60f94716802711e10bae1bf837518de31ac64186610542322c25482710cfe2f72079c1b101e60bac6378c6b191608347f842eb8cee107ca61867502864c840d88791009e4b5c175852900fe009c1f281e90a8e3672294c7e5296a4a621f2cca91fe23312175c1431af235f40f4815f194903ce33b814329864c8433482eb25ae03cc6bc8d611b0a07a41c085291ae2227c6b240f3a64219dc96b804f028606c431e83e51b124e3c07943e583620f94a58463d8c9200a41c081e91a2a09646de43e5a98619a40d887e510c646cc7fd91e90eae53746e443818c92009c90b8c9885d7530c3349321192631cc17d94e0828712eca61869907ca0e0463f814328ae31dc042869906fe0db41c0826703621924a6183e518fe050c641862b1652024c637864b083e0bac635863d041a52f4334826d1926229c8838c6285d731fc34c8381097619243ca879305d52ca66378c8309761e543c98c5d297631ac175d1df0e09050e63f8381298606c49b48cf50cda47fc0a18ce11baa36346b4862b2975050e67a838123fe530c334866d18fe192c0d881430956336467d8ced199a016c315867d114e22e4668886323660bac92d8ce88287530c67a86690cda0e049b48045036247fc8a0837506fe0a7c2c9879106f616640d0854906862ca42368c1714b63484374826f13da2a4c0a18d1c9a433364668831519f5305e1ba837b068636546b08da91a42143c18a8c1699eb1a641c08c7f09761c1263fc38107ca530c32581b127c6198433392bd0c79302625584a919e92ca661a8c3918123e2c594463d98ee31bc6458c6b0d0a12a4138928b1fc90e061f284bb298619240d887950f2606fc42094b31c520e0423793e30cc231dc62c8c8b091212a431e4381a64252cc25d8e29057632dc4208085058a0e042b681b487030e0425d8841008a11d432d84bb10820e0423a8e29057618440228c7f195b164c1ba879106f616648a08339299931fe1c094c30dde19d21c0c4bb1c520aec42083e50c921e542ce83810b26162c0df91bd08aa116463f86112982320a1f2c6990976530c32480850f2a16741c0859306ea162c3c8837b037e01cc8b683e505562104a598e29058a19fc15d84750c2249ec8de833b195a122452c8a85151e434c53443e58976530c1f293e328af19ac38243e5a98606c41f286610cce19fc53c8a0328ae12a46c6820b1ad1)))) (q (q (ReplayFast.packedGroup 6 0xaac1ba829f1bc63362097c213040a35d2055cb59000a01241558df906fe0dd40af806100c60174055829f025e09bc50982b9047a1ba46ec412f825e33b20afd25f000904be672844119c102ae6ba8d69088235b203fcd6d089603cc6b8404b8b3a164c2c5859904de4e52024c039055637e42cc859d0116164c2c58d4d009249f491b404981160124106926f1a6901260458003088235443158afd117246cc6e88cd500ba0124560809324de1d6c69a404980ba022c6a880030b3a162c95584a7194212245dc4005855637e45ac808b0092001402580ab0006353403f8c66815702ac6f58e0d190637543198211088604ba025c005055637e48d786e300960af46f58c83197a3754708821102bd0af602580aba576084c5a4404b811602aa002c08b000a46bc371804b0157000c6a68c671a8232846aa821702bd012e11d8cbd18b22abc65840058556022c15c860f000a35447068aaf1bb100163078ac1007e022c11e8d4d1a82113c10b862b15fa19440278499117200147f3802916a212ac67f8cd50126012c69a896f01560a4c68c404b8f2a1e44336829d0dbd01265ac808b0096012430782bd1a9a08f4706460f8116319c11e8c86857b0aac5ac804b00920ae4045844f057a3544317802b237653621a0c0f30a850af615582b9089e022c315823d228634d4a5d870504f6335215cce291bdd012620f82ab0116012415c800318f6084c015860f11310ae6155804b057209ec38242b98092022c1558df900fe319c109914318ba0aac1bf8375053e0ae4635407f889e085c5a440498d7e012c04587950f2235346f58e0d190618cc108802b2362207c41088c5107e0d0415e82b707b209b40248485253a53247084049807e0aac6fc84170092480c6764049811635340158211009209bc03f8d75089a23ec6fe856724011afe02582ab1bf216742c584a715821afc6f58e0d0f9a32f235fc04b1582162c2ce84a7055637e435f8b41042630d46438c5909122d2a61ac44f14352d060458d5118ce3284244844f17712b060458ac1186a3542560c23d0476330235fc41f0556022c0018c7b196a084c6ad860f9036218c3078d6d038249ec3228df48c1f0134307404b855637e404587950f261e3c32091af0d7e1b8ca1d8fbb1582000c65a8df31ada09c40254ac185560dfc1ba82a1158208345a04ac1811631ac69a8d7d158232925a0c08b0ca62d0470c8c671aaa32842278271004e476a70cc62f0476386462c4b4196922d04227827119153eee0458d4d190632f47088d751c3a08ec8e64df981160dfc1b68261235e37226facdf50ef637e26a4c0f31a913866227802b237537e66fc84fd1ad92d663ca879316b20704333863b0c4d30d611f8ca097bf2bec5bf8b5721b62dda5acd28f01e62d625cdc205042231aa5adc08b1ac234e41038c6e96b33eec8ff82ad8b32164c29f808b06fe0db41ba86e70de61bf437f82a104c62d341568d6d1ae236146be843f0952143c61a4b4d8b32164c29f8d9503d236446d0843f095230d2156cb4d055a2d441388b5716b210845ad4b518116355411e8e18855b022c10282ad1a92000c6ae850f087e2f7a5a6c08b169a08146a48d551aba143c1388b9a969b2d345a4842116a147fe045837f06da0dd46a08d690dce1bcc37f82a11bba098c6ec8d8d04e208f41028b409f77164c2cc8fbb23fe0cac0798540a3ff1e4c3c886630ee13786045879306da1e3c1bd86391bc24c428e3c18d0a1600fc3228495083147161e58223059e43d46c7817b06d64b9c01193f1270547061bb8369060546f6022808525be4b02025c2130476012a8c9ce891d1e11047454da78c86369a8c7c1d9004945b60099224a2630acc1f150db9b96436c7eb5123870a527a88dc3891bfd44563a99334a20f0b3c45451018bda1f2268ec3b50ba216a468e50ff8b561e84865d19f20b921e643c87a0a0bb0e249c64ffb87863fea82bc3c5057e447281bc55926d921f643e8efca04752ac47a4ffb868a4c2a7f8c72729113fbe2d494889f6f0ff41fd90489c1349a47048213040a408a7c5d18f268d3c0e2d494349dbb0e4c7da4e77848a08ec82e4323852a0c8a716c7db0f3938a60458003047a36426e4c37f1b91389625a8ce49c3b084410282131ced385604582609c173edc7e3820b1cbd382680782092091381e096818c9bc3532c181489f913e0df26e4c08b04c53706a36886e9a5f0e4c11f81809a4f022c1bf836d057e098a690c2bf0e8d34761c591a09a2b0e146ff4d0da1be4e2a682c5ed277934062d58389259533ee2d4838b259533d62a98139101d33a6232838b292d33361c281130e564d041ef4cad897e17d21c0c38120f1327e86588a2993321e41be4c8fa26221920b6c16d231a217c1ef48498e520e2c432884911ee0d6464f4283843a034c1414c578d6a315a4bec3b512f931fe1d4818c982f0e2c6a748d587322352594c72721f925f61c29389271925c63ab931291e33f447e1820b1cd9236687f817e91ab0b3c1a2830691830e2c6ff48bf859e0d141e18338917b21a444fc8790bed222e1da860a90fb463c2f7486b857e448a420c5e10a7d202688a84609003084c10290368fcb17842a04759a0ae3f241228edc8e8f0f148e346f184763bda33ed2e509d918f62f385a08c5b0c3c3b94611a23621a2306c1bb037a) (q (ReplayFast.packedGroup 6 0x2240e580c71ace19b40578791288e2dfc5ab914316ee1b2c0af8ddc818f07a4002867700020224a2380af0396164c1ba879106f6031c03381a117bd07a60f280ac815f00148a180af01121c0c95d40af83d2000400291430cee511c95d91c9009f37e405686030a960004045836d0f1e1e441bd80af0df20c14100804f16ca2d9c5a18b630056174424e888d16bd072e0008005015a450c2a5867701160dfc1b6837506f60794044944703d64aec30186ed0df202bc6fc9201054a0c1406581cb009e0806280857683971e3c3c88b43039600ac0d1849d018907ae0008005015a079433b808b0112511c0e0854b0f2a1e4c1b6878f0f220dec5be8b7f0c0e2dec2d485d126da17cc5b488a303ea4384313886516ba502c2bb41e980c2497a0f2c60707fa48020e6c5af0e5d072e5b28b6715ee3c0c5b1413f8072105a063cf21067a07ea056c0050002022c3c7836d06f60bac94a92ff0606484a03fc08b1a7a08246b24005800a1bfc00280010f261e3c04480ad262201fc37e86f31b12031c639813f24d6013a09fc08b06fe0db41318b5d16860ae4221813f047a4a3c6a0413fa51e3762063cc730116084469e407f800218ec3ca879300fd02b604587950f260db41bd83052856378403fc07f2666189c3338663055a36b203fc6210d05013e0458d3d1b8a0b84684402b81162b0469c8ca9048a3672005cb33072a2c12002cdb90003001400040098116084c1068d34800b0fec30492008003022c00281e9000218bc31581cd1a710006000800500122d64056807f03d203cc063800b061e022c027813f117622e48ad91b307f6072c0158d5c8397022c3c88e2f0eea14348f48d41005700ac25941b7a3720f72027c00900fe07a400080f3018e1e443aa8b7e80170c3c079808b1a6a35b46be8d61036e18bc0f2864d1062002c02788bb1ad238bc6c2875111b61a140f540f38116083c10a8d34818f00040f4807f16b2001400480ad011603cc6aa8d7d0ca6013406340f3800207a403f800501161934079804d03de072c4318d3911722f1c0e6c6fb1aa103ce0f4864d000201fc0048005011634d46b0862f005620c445d915b039e226416e823101e632940e681eb8df635e2079c00901e600020f2c08b1a6a00ac32688311176456c44c82310c5e073c16e8973194a03ce079885129ad072e32680c783de218c45c8830800302240f4807f16b2001400480ad01161e246378c7b18d6322c6338c5307f206e4329862f041220c40e588bb117231dc8ad88631192080462e8069056a028404980c70016000402b81cf1132318c1c688cb192607940f58277056e09b490281510872188401f8fbe856f1e243c88c0d18021e9c36283dd11b6216c387857283cb0e3400581b903ca0c4c16582b707d61b3215bc6890d0a13ea063c08b18ce082432988311176456c15a80691172218c31780c703de09b41878e2f240a324c911819918c50ad60458c6718b2073437d8c86840309f402980c683d32d640f48089190507a65ac8009011635346ba820700fe280a055c489048a287203fcb5900fe03cc6f58dfd015619e203fc07f011202bc95d94cf089e4c6a03fc08900fd02be3c9878f0c8a5342056c6ef1b323644056844b015d02b63778d99011634e46b082090f2602b46c6820123aa14343e780f303d108063778d990f261e4418791171b521dfc057c0f31b2902b60458d391ac2082432987930f2209ec3358cdd00a603cc4188d9511721dfc4318da90c5a07ba055c0ab1bd637f42268049190502ae024807f96da113c2288de68093018c89e4009800a2d6400486ef1b3203cc6ca877f09fa36a2004cb590012450c0248deb1c2237542548a7880932d64002804922860fe4004808b015a000c6e68df3015e085463d92c70156389403f40af8f222dfc5bb86cb096a2d5c1478ce4815b2d64002804922860fe400480ad015e08043ff8c0914f10806045807f0952057e6aa8aaf191502be045859d0b26162c3c8859918ee48dc6ee821516fe2ddc36584ad16ae0a3c67040ada58e01fc0558c0929aa3772055c061116a0a3c3fc407f81160dfc2ce836d0b161e3c3c88c39186e307437d8d6f177a0ed42538bbb07ba30cc025d3e710b90126004808b1b32364469c8da1009236342548b77042a31bc7fc80f31699012603788fb0b26166489487ed068100268a18f1d257637ac64184431ba900165ac82ab1bf2001401c80490d3246bc8d284850dc6012c937859d0b26162c2cc8009197a32d4055844b0dee26dc9208cc880130aac1bf83750542022c0af8009000635342258d48801304bc017823b00fe35d41388201056e0024056883c80ff1e3c03f8d5b103e20fc3f9881b10c6193411d802f04e2163c5ce81eb056a00241d781b1015d057e7088df3089611047028ddd136e490446140ab997a32d42208cb0809701243ca82ab1bf2190437191af000a00e45ac837f0f26164c1ba879124de0a84055815f00c6017c02e91ef0cea068415e804b0e962c445ca8be117ba2bd411d84ad19690fc62db947e809709cc0258cd8857b022c0018d4d1a6a0fc466a40ab811638446aa8cc51afa356c8b2884e8093001492f80ab16b2001402482ab1bf20dfc2c983750f220184031805f00ba068414f812f057a378c6788ce119a20fec11e88a727ca2bd45df42bd86fe) (ReplayFast.packedGroup 6 0x1c7c40390f1020a438c3f8838907be2174403885b11f21eec4d988b50bb64cd24b5c3b3076a0ebc4b389bf0c6a2672427c71f109d24e63a0812721c61b321dcc5b705560e240df83df118606c4a3f885d047e21b41dc47ff8f7624e2366c7ff0d9a35ea170c71f10ba0b841844453838a06fc18284530605252e1da83890b6e252a4abc3b5071207140df85b7118637c4175494b9186439c1754939920e251c259893891e3250c8348932914f216c86e88f9114d239e1048c6a91b70e2c651879a91b3449c47946438c860d649cf48c98ba646aa462c5a91bb5230e8e983de9177158c9b648b98aae1d5c3c1472f82ee1cba45ad1891379229e86692a926a918d61e681c1038a054431a48998db20a82431c5d30ac621462d485f2909f0414871483f84fa09cc809483da342173c4c748318ab60792410c78311ce0f8a40fc3a12949206e2d490fc8e5f1e441ea910e8d9b1b3439789908f13176c94d45098b9231fa012c3ed00490fd6394895e804b00941fa85090c3618943c78741037e1e2448b8d590392243a284c1bf07ea186c31280250f1e1d041dc8d591b4a07046c0820512d50fd6012836d0f1e07140df83fb060a0c0c28490e4825f1d544ce4009838206fc0048d991a7208246b04009838206fc004812f1a9900961fa81c3038a00941c147ff8e521c9c4c8475191e21d4480d82071d0d1fce7de820d1ffd1fb67ee904b04763ba23efce0b0f9f39f4103900e804b005400d801f02ea02fc01247cd838607141cd9441287a0e0a3c4c9430e52245a3a8c211040a39ea274c39b002a070c0df801f058a13a4a20472f821e255a387cdcb0fc223ba374c3b50c87190c4d546cd8222044c4a5468b871e4e5a321c8f70fc6524a31fc2c118ad16560ba878f0752443a262c4c507c50ee64bb872912fd0de66a283e285db0f2c154425f8796088c1528175074a0e0c16a82d7062602c405b802283d31b643d941d995561d5453040d983d20dac31f83c51b1e088c1cc837925ce128406c830706061b9c0ec916104be06fc8e2920b1b8e31c41768a0b0eae27fa176c5950b3614fc3038d5683d318fc1e28d8f04460e648878cf303d20bb486b81d5007a315425042ed83d20f1431f82231b1e1b8c01f84a084031afc92341e98c7e43d41e282230732443c06c8d8f25be098434c81d30402491c0658d2d0c860bb42a586070f7a1f0c35b81e913e62aac85e8a6083d307a42e9868b26c217cc1a883c10772228c6c98c1a8d17168c0c6940883d327dc4f281e913e9190e0e98643078a4b3c82b868b0cc2348a176c39904460984100915105d919764f684bf13d50c0652d84bf14b10bb631f8399044609840e990f525be190c17692c30df211d435b841885db4b7c371905684034b7c371919d00ce415a06cc2230c7e0e641e280d91a7e0dac1c140d98c7e0f146c782230076128437383c50446080486b83990c7e0bb41c181d904be05dc0c18da301b1097e034806f053d0366111820121ae0e641e2863f05da0e0c0ec925322c20c0406c9441238a075401d818308ea106c6ab87bf04be4e9463c8c7d0896320212fc3c5044645842ca817704be44e432e806b18c24bac58f425f84be2bea100c63f0d32023487a83c50306088c10086150d7648fc14f86bf24b909de13b8fb7250a3f1a13bd2f11fb6085c72f425f96fe2df499f8ab884030f1431f8699011a43cc16490f504460e64679910f0076363c250825f0d16060c6918dcf23be080433486610e8e382469682770d9a181c0d646cd878a15144ee8e2316e225c45c5463f87320dec3c7879301160c143748dc90c7e1cfc1cc837b01160c0c1e2837f0dd20984973811d0d991ba63e3839906f6022c18183050f2a0dfc3c983c50dd2057c152829f0c8a477a374c39906f6022c1818105060a1e4c3c786e9023e00d4092873f285618fca23872e8dd30e641bd808b0606041418287930f1e1ba400c8119023a1cfca15863f00561e3c04094470e1d1ba61e2839906f6022c182837f0f261e3c3a8873f196e06b43ad86e300561ba23adc2a5252634b23a8c3c507320dec045830506fe50ac31f802b278a511c4fc472f80561c3e5a98b4f1f722ad2374c08b0f2a1e4c8ef8c550dce38244b546cd81160dfc6e482610dc6128235fc017001e0302354cc8d03291a2635e8c9a8cf31e2c2d788708ca308ac354464d83ee0aac1514639a8be52a2316d0df1fad18ae15788ee8c3b18e4895460f8b9a0792301c4e30292150a2c7c01d0032504227ec7690ec6189a27dc5530e0113168cf85f289670ed497c87e120b911761c5932288730ea42e4812126c90fae97284ee86830aac1f1431384460a7c8868da704c10bae1c488d920b90b8608294ac857b0ed415cc3850b6e4e5a15bc80721c243c487b879a856b1f7c7eb42ad8712405c7da42938882131443d91f484ef024c01d829284d701a421a42018d1619ac31341e58b4a17ca063c38b19f102be2f0826a815b00fc667841d0c8a1e8a04bc68d012e120a03fc4370c3a120a027c04f1e9e12ac852404f895212b47a140058a0245ca000c0c700020014027808918e6113c6d8404f815a12ec00080af000a079403f804e83d716a42e8860b0be60d44a0f41e98b524db20e5c5a90ba238b20afc03b08b9031e00280af000201fc50140af83d2001433b80010116))) (q (ReplayFast.packedGroup 6 0x6d41d08c9480430fa400480208f9b0fa4004834c87d3005400d890f05da02043e74025870e226200fc1bf05da070c86b8015003e32dc20280c28013243c176802507360fa4a2086f300110fa617683e90f990a0e36582828043243c01082b3123d24460b181671ca5242e2f0843a90db250c39389328e5f3f04397903d040e3aca397c215041239e2316c62d22e11b36077802d00190fce3e4914d06990bb6436872f0d9a0fcc155801b003e24941c58947125e220c1da85db10b623e43d686c1122a2444071890b05da383c48d49158e5e24944368947125e176c155888310ba438442d88f9266a24fc68e877d1189229e37782a890db1b343dd82c3036a070c0e086cd07a6007c00d86ff0f220b0c00a81bf1a4a02041a793f9121d1cbe1f989428e0f17741bc4007800e247a366c6cd058a247c43687910d9a0fcc15588a702ea0e94397910f075a250c1c583e110b6437438348a78d9a0b141f988a690db251c36682c5123e0fcc1558943122a45c442d88f91b9624ba366c3fd10da0fcc1558943123e242c48a917110b64374366486d90da24961fe891e90db21b41f9893f12230694003486d87e6250c15583f327aa16a42f68911122a24bc1d885cf08ba234c8d1869f1266493443689288e0f1c1c48548d3871633f41f04707922a1b367eb892e8b2b136c2b3854287e71f041f983fd0b2a243c3c78707221e1b340d943f387e60ea43e081b48d9b0f4439783cd122a246c0f1891b128e18840e086250ee61d5481545958f821b342ca83f711a606ca366c3f70d9921b620289248f9f07040df8e0b10da1f3a4d1d2c32861267e3a992f90aae402a199c333065a0e0a006c051011e00324cec2d526ad0966324825893370b0488649998b521ca48db8864932f0ea4a2c49958026003c0ad4321864e0c8408142e185c20df24c8d32104c90e061c080028bf30e2442d885d21ba201c2fc816302fd263e7b781611d19262e73b8ede9313063c6824297879e0a5a125c2af049521b6155886c930f0e146a749858ba244524bfc1771c3525de1b7938092e7022c98c497181164b3a4b7c035228102be2b380ae8c0717a430141e987a607a22c7c0130b1d1ae62e286b88e3b0dc438e4097892e025a4b5c36d1b91259e0e0927a92c71aac6534961811634d24afc08b18cd255e0458d4c92a3022c69c42df871a0b7a0f3c1b903cd252e1e593ca831705d40c5493987424b42125c3b10495245e9ff8cea920f0dbca2848f186424482406c08b19a51ebe1df87ae8c6f18dc78a42f381160bca38ec37f1a6518d60c78f5c8c6313042fb43c985ae1c721dcc22327610bdea4b85f2804324440e181c5055600841cd94410d32023417b83ed0e8d0bde1cd82ab28820ee417b82ab0d3202341e481a9127e1a644a18917128e0e44274c56303950bde1dc82ab038606fc1cd8261017a007c31883fb05ed0f260e181c50f220f241c143b992860aac0e181bf0736098405094410d3236cc4834021877224440e181bf055613a4a20826521ae0e9c1d280a1004220344d1863512a1203601080a1101a0ec448383f11285203648389850c6b16dc207880d11ee2192274c3b91222247c31a83ad0d321ad435b894309d224a23a3c78f275918d634c86b50d6e24a4155808d0386071431a8383074a229a31ac7910c6a250c274c38b0b664df21dcc3b91222070c0df82ab0e8e05f447884e9134624e440688f71c4e1a6486b8115131524e62db81c3037e103c56480a121f6262a3a3c9110382070c00d81bf055624e41cd874704c247cc0d184e892730ee448881c10386006c00f82ab12a20e94a2086e305460a841e880e287730ee448848f1837e18fa1dcc1bf0c7e0ee40be83d9114f001c0da43b98382070c1558907074a51041dc86e305410ee615588f1120e0e94a2081c3037e098405e83b90d320f2c1e88939114e0e2c4df86e1133924e64b3896312c223042d9948110b923c6483859507960f4c1e8891b128e1b8448548b587a60e0a453c1c12716226442e89b1137e43842d993b89133229c9c5486d838206fc41ece0b040a084473847cd8f9a00923ffc2cb277d0ee60e081c3077118fe1d3863e8fe316aca3f41178b62045c17546cd83861e3c0d5834f069a0e8c64a4635876a0ec44c3445387960d0a176c1c103860bb21fac5a908b90086010898a87730f4c44c43418e5a1c8c30942f7838a06fc1cf830285eb16a467a42e1900e228c27d4021800e265c4cc89070b560e240108989075e0ee42b1883c804345ec4838007132e266401083cd07b218840e08625038a06fc19c833b02a21dc42b189950e5e1c041d588a3115621b43f183408043001c4cb8907133200841fa83b30b560e241dc8563243500862d58389118a23d447b88850fc623cc6ff899513120084431895e804318d482e899a800f181c3ff8907000e250c01081c1038a06fc4a5845305c20d9419d876d128d0b860df894b05c21eec4cf42e187120ebc6ff82e1118504be1e691e48043250c3ff89070c36005401086251271001e3ff89070c3600540108625000e1d0409390e30d9a0bd2003c12f000d0bd64b582ad137504be48387ff0fe222d41da905d055a2174870812f12ae0bd417b90e311e104be3a5812f137605449e047f1920e1ffc4a187f1076a22d63dd89468fe30e241ef88c310ba) (q (ReplayFast.packedGroup 6 0xffc400459392ba251c4ac425390b2094a234c62108d2249a279d0e1100e43c44278f8688d3159423484f3034a24243dd87c1129225141da89bb112224ea234c46909e724342b284f315721f042c94ab98ace1eec4a485e109b6244c3e0885b0ed625122cac5e10b292ad639d889c89e713cc49d4aaf807e22b24dfc0010b4122462db8890937b10cc21a8615001e10624ddc55511292466a498918937319bc18649b7882e105400792ec88d306942344593926a164c4a249b38c2e120a234c469121113ce2ec84f323321b9249fcc8522051886310893e928f0ed444a493f8f822512234c403126a16c40888469231123861a98f7c912b100c1ff85d70ea6225497c4891876a0e2c175884f11851886349838b0c4224343dd8949076a22440d289090b6e238449a85b9096624ec17588c309b643da470c6930aba164a448c6930a9615b42c989348d2724840d38692900324fc448851a8d272434310c7c1128a1a4c3108800919b048c87148018f8e1a4c49083b307161aa42fe81731002100420186790c0e04e43b5885b129224ec9e68934900321743b547f387661aa23b5c38b27151a4e34985dd12611a4e3df89210bc6181c1c583b31a9e4fa4354893b126a04c409b92450eda2472310c5dd0bbe26e22c9c4030e4e16bc8e1846089e7100c1ff81390a3513c62f492ea84ff0e648f3425389e215ec279424783064eec096422f90021fca0fcc3cd059e0e840ba8123196e06940d1822f048e094c5a38b2d1b3e02dc058801b0c42019c0fc81a10b2609fa310c3cd059e2d1c6cf83430c42480413fcc9504fe1cf439a801e8c430b3c27b8620848f06940d183a1059e048c65b84f7079a05d49399201192a43d413f873d0e6a007c31082470f9118863b587c887e7186c0d0428b996e048c1d0929104a20c0a13fc2cf06160944042424799761884466422f845e09fc1d082cf024632dc27b80a1034606941e6817514e2158c2d4828b1142228c45288f9106643843ee89b306fe251c53783f314ea091c185871f0e7a1cd4a44878314321d2c67386d51975091e10d80a1038e094450c8395048d0fce10d92f91f0a1d4c1a88a2f03d6088c38f8a1926b60c2a145c1a3045e09fc0d28a710b520e842b182cf024632dc27b817511e617cc53785d1128e4ba453a422f82ea0e840918cb7034a0b3c27b81a313660a2c1d08123196e069413f83e310ba20cc870838b059e13dc0d18095128e2a8c3f3855715560fcc185871f0e7a1cd4410879b0e9616cc65d8a8b0d26188405e822e87e7086c05081c704a2091c512428b82ea0e840918cb7034a09fc1f1885d10664384430888507160b3c27b80a103460f342d488c511e61c7c996830b038e0bcc10d8251128e091c511427f834a0e841678123196e13dc554828b11c20284507856307e628f415883e30c72216c42e885f11f220d441987dd136e09fc065831f239e2ab47c28aa4936f069455481231a3e26c654684bf152d09fe15883b1144e4f6410e824704fe071c104830b13171c7c3c343f387420b3c0918cb709ee238450781a515520a2c5968175152e0fcc30d80b70172289c54682b3097e18e21f9c3cd063e473c0d08aad154a164c3f390f50566289a145c3cd0332262c1938cb7136e18941678123074200f4185873d0e6a094c4d884f70346069417d828b07e50bee0e282a284a70b3c09183a1196e26dc312803d061602dc0ce84f7034606942e18175168e26cc10d8253045e233434a82fb116d26de65b83a1059e048c27b81a3034a05d404a89b3a5d21f224d8c1c50551262e65b82cf07424a4497380b10c4923861d082cf024632dc27b81a314e513de2e0873b1a350bee38f85c1196e02841d081a3034a048c16784db09ee48c416382fb1316158c83188e11f9a28645378a73048617342d4941f0be523863e4856311c232ea3f5c2cf0fd60c2a4c5ca3b14e2289455183b1055e4f649e7855707be2aac42e8cbb10661d2c1238821038e345a4a3ccb7012a048c2e1837f02ea17a48e784db0b421a544a384731bae1f224a3cd1f090506de1da878d043a0e1c0db43ef84460d9c16a826307de266a4a1c223073e0b04130808b1c2e05d462d8d8f21e633cc69f81c5294a1d6c0d9493f8802100c43849338af615e43a98518839b156c4d581cd11ea16044428830925f3bcc4c549298b52433c77e492588aa15221adc3b527f906061ad823904664b8c0c0491f8d6e21aa48dc2d5094124561fd80d8921f144c2878f9891330dbc888405b80b637047f244fd9f323e942878f9c800f001c27e425f800e097a0a1c007028521b60038cbe8f9f001c99947cd800e523a3a8c00729211c5e00394148db7001c9ee46a5800e1c5a313c0071abd189600392588c43001c36d461b800e34b21f4c007195d0bb60039338838b001c62a41c3800e4dda0e0c00726e106fe00386a481af001c9b74057800e44da011c0072485008600391a6803f001c313401b800e008a00ac0572275002602280d6800f070c3e081c307d2243c00481bf00420704176801500360204737834f0c42186c34186f30c4a071400383a10ea2060c185801f0e7d001e1f48009000d1d4600a801b121e02041f481bf03820bb4004834f0c36189465b873f10da1d420e1c3e9121e002401081c105da005400d8081069e2d6c3e681c30366) (ReplayFast.packedGroup 6 0x25240c7c7c7154503d655385df078203d40ba83a1031e2a8c2de870b154a1e3c3708a5f07960b3c87a92730706288c10d8229035229bc1f1838710b621749c8929b0d5223e441980cb0d8204c43d5874b222607d40f9871701ae189c34c830b038e32ca385c5df078206a453788830716383c42d885d14be437447c90e107960b3c96687ab0f5a04c43a586c1068607cc9f48a9b196e2cb42768a892686288c11182c1105212820c7c0f5154e063c2f681b3128a158c4a086e1101e297c2d282cf25222a6a2d8c4ad115d03d655389d512922a8c07a82cd8f822a9207ac5b114460b7449b80f50f8e29ba07ac17d0b6e0e4c2ef83c10f1a05cc636845d21fa216c34e869b0302437447c8573259a1eac3d680f506221c2c32a82cc9243158c407c3c126da203c305892114bd25260c78f8c928f29f42dac405153516c613685df078224dc1cf894514de0e241f0885b10ba437447c8807259a43343d685b10b6a2a8c366c7c10582446455245b582fa340486a84ad0d9916c62079443154a16d42d88a89156a2a6a4a2c2bf01b225061a286e114bd0b8e5268a6f141625042d982e31511250643288f70fc61eec9ce8aa685c70b8c49dc7bb154d0b8e52682e313e20af4474c1a513a90b8e171885d27390b8e39483911066211c8708f87235a275434c82e3020a4efc17393530592071c511939d017a0e9442d826906e222a2171c3b51a3e288c15981c907ba0b8c474885b05920284a528365115124d6526811513aa2174451939d10c629bc498c1a9154524ae40888fd103a4b34490c74b02623fea48ec5b70ba220c42f98a9b0abe24662028a7c90b3069c551469387860d14883440391aa2932200c66f1231079600389a482fb0794200817d0d251006490891d128a21640f285ab080610043c58171128e3d9a48ec7b9123a2522493c645082924862b18858923b21642e881e50b56100c200878d02e2158c7b349198876462c034831e92130d1406c48959976136c2f5831f1342150a444c76d03d119f63be879a8c9b0ecc9f441e583ca2162310d1c70b41168e2f481c30341164e1d4867d0f96188428444ed816602e400d44b7881a070a0f2c56303c911a621684f083cb24242d1885903ca16a43c6889512d211a2245c5c309b6254a234d49b12410ffe3e181b283cb164c49d81e50f8625120f2c9450b4621642e8890908d20414490848b07fe079449a89310982101449343ff87fe24342fb88ab0fc60ed448c43ff8bee0414451888909da0ed445587e32926264c2e888a111f21eb436088770b920ffc20089b5123a12dc6e580cb13061acc32887170c9a0f8a276c4030b4a13b248ec8ab0fc6228443b88f9076a17441ff8401136a524c25b8dcb1326032c4c192b50c4d19f602192ff2652265a245c3b5020a1744200867d123a169c2f788a310ea122c34c81ed132d24760f285f7135e22ac48687e32926263233ec3b5020a174433e81e5135e24344c6838529264a6c42d885f21ba23e48c6946502d21d2c09889ad095a130486689a912ca15a49e0467d8b4e19f2234c9090b4621644908469123a169c495491d8b46216433ec5d112b111a649085d108d225642d2893488d311a41d481b30bd2142405c80b3038647b468f89210f4a136c48687310e6e503c23e801f0cfa216c47c94651dfa1d2c2a484310036040c16a891c8cfb0ed41ef9493070e25e20f2c4030b4a19f40f2490d92b617048d78cb68c43333c4cb45a388d2168c4a04253870a1cac12983de8b47253c2d28935129e169c495894d09b624244a785a30c4225144ae83a90f1e05d421c86b91292179c2d0847f08fa001c48689a58bce136c1ea81c3197606849e089a18a9215a413d494f921218844a2894f12bb1ee44a4494f929e24824adc5c909b61cec09189538ad2142a4a7c94712b125362c9893a912f0ebc17b462190b2188442c85a912d224841c58897128f173c4984895880610040b985d31ecd20662718149023249c2310c5d30c411a4e23481b48c4305cc20084030f1616a443888a310a1164e42c8593026204ec310894f128e254c349895b0b52173420183ff0be62364450894d111e22547fd46938d261ee44ae469390321a4a4a3c62108d2478a310c8590b2618844a3892091b316a446c8864928f26842d48945128e1ed44a449a18b9a25662f988ab0fc6100c20089591ece0d741aa83de92b30d7c1ab83de921b11a40d948978806100417b835d06be3d9a310c13912d1164e42c85930c420ffc20185cd0a36449445285f30b52225c4ac83ff0806173428d9125114a17cc2d489a5121a0ea42e683ff0806146c89288a50be6169c44788dd034626844d391ed0e3e1d4c3c149a592b21ee4490489790b20ffc20185cd0a36449445285f30b52269442c85cd07fe100c28d9125114a17cc2fd89488b27143444b89530b2617341ff84030a36449445288510f6a256a44bc3ff0806173428d9125114a17cc40cc5a9157118861ff84030b9a146c44b881902e606541af86210b5226ea55cc7c312b526ee9668949134b1ed44a240ad875217240568509008607b420e8641132d25a60d1890c92b325a40d189a4912b1d2c9eb489383c609d242cc46912811a4e349835d11291a4e3c6840307fe10042eb8753112511a62348692909f4d5425690cc900311f400f46218806)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dc0e1494fa28609ec88e47f98ff204b23a2c2d506711c5600e84e31c3d0b6611183d10bd205d43c785c9128e191c3a3871505b200742718745136616824a6cefd1809233e05888ce8c8f0e940ba82230796090435a863f132e191c3a249498d6a266a4a3c6b5132d251611182c104c125062d285a7166124a64f1892913c924ee64789f4926f4b8477e4935a3e20e0a498c4bf1f16372a495c0690035248600c800f025924762b18c4e88a707d4229491983e6444a475c0fd053d094e2ae811304a523a62b190fe919f02dc00d48af822605a244bc5ab0b4e2b9218cc03f23f1079e0f3831890e7174c43948838b5217d489393429103201c86c48738b9e2cda12ac24d04aa0e0a436c08927f109063c9917882fb05d41d280bd1a3e0e0c1208268801b05f400641e782fa079a3ebc17d0fad21660be88728c2705f4309481b82fa22023eac17d0fa91f460be87d08eb71f846e5454787a205dc35b839f04460b0462d854719e625ac05d81c51b1e1d6a407c6b7017a36ba16fd0e10f164ee48da857f05bd0ee616083b890170b5430d477784460b041e881770f2217ac0f486d9119e0e0c88e8719066a1dda3edc3b721d50b461608223074a0f440bb8c5b19e6385c0e282a50eb604646c782d10b324fea385c0bd1b351236050848c8d9b173c2b188968d8f10142ba94688d13158c4cc4635a232228a07ac34501e9100e2b19360871f16a464f886285df158c2d486a885c712b48b742cd85da0fba0d8ce132355014602887bb0361014655380510bb62a4a0d8c0511546173c549405180a20b341c7405180a227c41668aa311d22a941668aa305c629bc49d81b114460b345518a93057a0bbc82e8a4d147221741cf86cc85df0e5c34441b1859a2a8c49d817d152616dc1da839702e21e2c49b82bd0d0a417442d88c303620bac94d87250e421a6c0c081070d8e489a171c05113e20b3442c40fd81fa100a166c2cd0c6a0ea41718a6f0f6a2a9c3ed86b515260bbc2d285a715362a2463a80bd149a266c1c28a390d131b2c94d42ef952618d4166805113e21ed455387db0d6a265c1718a6f02ee1c2c51c83d10c7e088c16087470d120bbc5448a4d195a467c9ce47db859a0b8c5378a23070e2a4c3ed85a50b4e2a6c5448563293e130448c47f1869e0cfa3edc2cd05c629bc51183b5070e0b341718a6f0e5b158c17b4723876a0e1c6e582af101518d6552863514de0e2c2d482cd0b6a2a6c232838b00a227c445188ab21c21f8c4328dff149a07e452f470b876a1b2c1a0882526122a242608a7d080a3e22354c7db10c918d617182cc8b6b42ac893883085c701440d189f0859b0b343da82e3154d16c607e82bf1a4225dc201c06b02b50b8e166944d13aa1f0c53790cb08c90b3620182cd14462a94a2689d50f7a29bc54982e3151232b425f88a30b62201c8708a39081e389c88180a10d32151c52642e388061ef45378aa5289a275417184030f7a29bc4ea8aa5289a16c42608a7d0b6a228c23245b5a1c241a42da440395262a9c1668a23154a51344ea8403151232b445088a311f2201c8708dcb081e389c51c80a10d3221ac8658a6e88072a9c4ea840315490b36552863515261ef453789d50c222a24a2682cd05c728e436c82e300a227c42f588a3115643843f18e2720d2446c34c8a9b14be325c208886c859b27543088a89072e5134166463595262a9c55289d50c222a24201c5ed0f92247445088a311f2201c870909321e23e1c8818a5f020a1c7c20145b1876227541cb944d292e17d21a0c4bf0d965152166c3b1055e45c48d188eb05990c461cc82cf068a4572171c5f510620b36260894680a30b3455187bb00a10b3631a87bd00a32a9c0288a3921b62a4a085c3c10f1a05cc86e88f9062215ca07ac399059e1fd44954051954e014408582e3059a03d415583a90d6a18fc4cb92f322190b3616682e394461f0c1a042cd8f1e03d40ba82ab044643d43448a5f0f8251245518a9b286e40da085caa700a22a940858a2305c603d41a08a4d03522a8c2d482cc85c70d043e38aa30b522482085caa5154e01442d88a4d072203d4155810b14de0b8c11183c1079620548fd410b821624c22d8c0f5074a05d415585df128a29bc34285b114bd1a161c58f550fc237fa2d8c223079643d47118cf312d607d417642e39c1e297a07ac0f514de0b8c2d88aa501ea29bc4ea83c1074e1a12171c2e314451a163e086b513362a8c05087f08b63275407a8a6f07120aac2d88a2304461a1488c836520ba205442d468587823fd22d8c0f5068329bc171c2b3141503d64ea80f5154a1f144a48aa281eb03d408a8a4c831f16dc40288ed1a5e389a07ac2ab031e25041cc933f1446184454483c5123a228445194731029014655380f500a20b8c5528341071f1f04551434180a218d2171c93704da2934537834115460f041c283e110b623e49938a5f069e0b8a1a0c17d0bbe0f041c283e110b623e43d687ab0caa4374866881b07ea33ec391872d0b6101463e18051126203d45528aa70b522934166c86521c224d2085c2c30b520f142ef82230772205454488a1195a2a4a028c0f5149a2a9c2ef83c1126e27541c7894915461aa453783e110b6437447c92cd219a1eac3d680510caa0b340be838f07c2217440385b721fa117420790f10d0a023c08583408d53) (ReplayFast.packedGroup 6 0xb4418f8f39069a0aec20e83090306264a0bec05d0a660c040c587630f6a17b40be93f705a20d74033831f074a0d343e585890e06516a2c4cf39122d062e40c835d00ce0f542f38791074a32ec3a486d50da20a9c0c1818b09c2007c0ea834d2382435a180c56300ba1ed4299874323ae1624180874b0eda14bc1a490730f061ec446f88e5212a438444289b5118a17dc2548a9686031ed43a1831f0bce07a465d87f90dda347c180834f01da0cfa180c349046a41f48148fa3212e0c5418045898f6a1d0c3b0876d0b121cda3b0c349210d162618f85e7074a07a42a285430c063ce421688cf12d114ce02e85ed0ac606cc1d2814912a6053c03385890e8e25bc3a4853d0a661c0c37f876102fa45ca3b0c47523291d263778cba8e8f099c132804123e11626033815112a605243da8d1f0e92162441187470ec21ebc2998cbb0dde0aec13247af8e8605441a491d7210d1d860e98dd28e930e944d3818c8e6f1514323ccbb04f60c7a245c69127550cc62f381750f22136c2e185a11052042404d8199134a13c43b48069091610da084c06707aa0e9418f85a312a60cc41128109197511de1d284db02ea25649d4809b033215249e38d9f090505f60d983d51a3e02f43c8835d1b060464492834d063e26342a287630ed205f21afc1530296006a0bec17502fa339c322899286bb0f542f38dd70eda473c0a882d981da1aea153c26704ca08940ea81d3003e070c8f885a309c20a9a084c6ef04cd019e35386b1000e1b8c65d405d80ce29d488082d900ba2a3c4a38563121a294c1c285a7021251dc4fb83b305ed04264868a530e3e136c27385c90f1e05d428685e90b4211dc54c83850b4e173c65682f7114622941ac835d06be0ebc42387dd05ca21c43c1878702121c3442a864f11ae1d8231fc2b107c50b6688080671542017454785a714ea1e3c0ba8a990b9e32b445088ab21ba1f8c16c89f707663f5ca498a3f14a643d43a48a6485b3019c02e8a990b9e2a3c2d38cad11561f8c451884714ea0b646668a5285b32a3c54c84bf14ea18e41688a3f05622842033c5632202019c48688290c8e01744a387370ba20b642d38a47150a27ac9ce83852246216c94d84ad26cd0b661da87a1261222ac3f182d90d961ebc977863e8e6f019c1d29101128e243432385d100ba24c42d38a47150a0e14891929b09821b2c53b8a330ad21cdc4a4493180ce4404486882909b6191c1da805d0f42222c45586b50fc6260c3aa82d912620d048e781510f5e037406f861b0582015c1f7810285b70b6c30f925c9307524c52340678ac6019a16cd39d1491019e2f681b300ba50dc3d088ab0fc6228447c910100ce0b644d64931a73a2902033c64700ba44043c78819286e222c3a583a502ea4db449891cf079a054487a8c950d763ce403391f09263174452c8a5d14b624c41688a2c8c8f0174880878f0b92191c2f689470e3e06cc26d8a690b4e17440ba85e90b42158c2f9936d114a29543ee91cf02a21e0c04d874b278215242b4806900fd191e4c18a6d00ba29a42d391010ab24db452a86471341260e2f681b300ba29a42d39101287e20643c78175128e1ccc39c936d14aa473c1e6815113064c2c35d82fd00ce233c2844a0b8ac227a24f8c041031927564fa8a3d21b62a5a4ddc9ef1356278a4daca6d14e626ac52149b38b9e2a62234c5c310322de465b895308d2233a4d7c5591541122e2f48069033220a42b48959248a03741f980571032484c24549ad93421ebc1da8dcb292629224d4c9ef13ce11844fa49a792a606ca4d0c5d114da29a45358931145d07365508a5302262ab455081cd14a526661bb8c64932707546988d6a8d770b3c1a140e991164de4517405d8bda0174880889d017a0e9460586bd017a171c20284cf094e11fc2048d1f017a0e940d980e90b4604641b882688d571aec355801e8a07140c00d47afa73a28aa178c5a90b4a2a7a02ec5ed00ba03a4880419f8ede1d9c8f7411f825a15a4278405d8196347c05e83a502ea17b40d98c751b0604642f4819f03320fcc4c691010f1e227413482f1228e1ccc39c82fd023e086c38586ff19ce017403382ab0dde4fe433a8a1113f6281c3a587ae931b347c08c898c84d31af444e914704d126366c18d1f017a0e940ba806923e225e435b8268866f0cdc253417d86ee1adc0be4983859e1dbc67344ef8e4e13ba48bc41d057618ec3208cd68f970e943e5891692f3022c7bf411f82ea047c2844747829e070c8f8809e823f047c4a391f105e21d1a4a9c0b112a511a626d846928d525a62c384e31c0d0fce1e883f29237044c0e64331874a05d40a4814f033606640e1833123e202c47fb4737816202dc0e185c90f1e17a41d2817509b64f0427887370e6225a40c5866f003e1dcc1e882230582246c6cf49698f1e17a426d93c109e21cc42d0866f0ee600848e7848129bd259603f85a08ff324849d487f892bb4dec4b14925829e06640e18503a3e248ea074cd1f017a171c0d985e90d7a2274281895d01d225942bb8d290b2e2492074d36b01d2008a4b2c60322e5257668f81b30a0605248b94503913a1e3c68f85c70bd205d426d88290a06168423f847d0386015c010843109e1256e26d85e909e215242a5874b0c1525662e184db074a05d403480e5013616843c9808b000247f421582ec92a7)) (q (ReplayFast.packedGroup 6 0xb141cd83c703f605448e782270ad213c49e0896f1e7210ac216876701ca47c41768ce2844f17b400385e9034607ec1fd91cf02a21f0c3de81ff289a158c4da833f0e964de45a18a3d0e5228aa0fdc00701821f0c3de85e9034607fca2683c709b60b141cd81cd0696061c113856903f6158c984860b04ce1d2c29f827308ae44e2139c463137507ee4b781991e7224d202ec5e9000e0f1c0d081a3289a0b14412826700ba07ec544426793f61b2c5034227800e0f1c0c382c5069603043e187bd0bd2068c0ff81cd0ba251340bb85ed0ac6000404485f31146438411384c322d6104c23f896f1262070c00d806912b5089e113805d86020172113c89f13f907fe5568a53022a276a0e6c3bb15ed061e99e89ac82a74db44f241298d962922060c0c1039a001c16285ed07f60fb46ab81ad02521bcc31b896b030e0b3c7b28153029604644ce41878182001c3e18b4104cd054e1cd82cf04fe367c8f8815304e504a62f680c1035a001c1fd81cd0f862d0409493ed030e29bc13381ff117d061e00387c302524fb42f68d5707da0fec06081cd16820b1459b8267227209dca23827f1ace075411341298bda03040d6800707da0fec3e18b41039a04a45378a7d00c243b413341298bda355c09480c1035a001c1fd81cd0b1e0fb43e18b41058a0e6c89c8277288e039c0ea81d304ce4cb4167827f030e367c8f8833304e7067c98542678ac60bc4a3b85f3114223e457a826726f2372c3aa8a5a84cf26bc4fb412996822cdc060c007078e17a40bb81cd0f860b141cd83fb0346504c3d386f30c6e25ac06093ed0c3a457c39f86831b3e0e0c27082250252117c2a481c302924b9c153412992d605dc1c182251b3e17a43018543054e4b9c0e140c1800e0b140e687c30346504c3d386f312d60fec31b86e70dfa0f1c2f4856305e22d041cd85ed04e611c40e9896f02520c1c46a837705a6099c060801f0cfe199c55d805c8183258c34b859701812aee2f485ed0d06130c3328663016a2aea3d3c00707f60f1c16287a7201a26ee2f481a1135a450401b8e088f4f44e44d69159287109ce7848a7c839b001c2b187c305e22d0416281cd0e8617448eb85f31686228445188f921c22d345a587a713764d845a8827307f6413a5a8ca3d146e246c51549bb937627d25a6c0070f860fec0d18b4896974c249aa83bf13c12d263a183310256475c7ba4b43a6f207ac51e4b418f7a001a59bc9fb140e284486d89dc963f22ec51f4b11956a000a57ec03908392bee4d0913c91034bd444049ada39e44fc4d64af7877e28b24d7ca65135e529a49ac17709e24f040348e2f278e24d257ac9e1145a1b8451f4ac1919e060c9ab4abb83864dd23b9c7730a8912e62e784b8956b523455a4ab99e223cc41048f22956b404c104905a954f0f0c12042cd83e60b348c78382954b02ec1e282230736355c2e581ad10160e0a551c3c5057e0e6c8ce8d21062607cc4c6425f857e34840f9825e94730fec0d191cf02a2162417689a783ea269a16dca3905b647e251cc0df12a60b6e00982da8b130afc111839b0b11259e1e2822307360e0c3c98d270d6246144b3854893e30f14111839b07061b8c69342d7853a0cfa0a2c69902890b3616b81f505991be60f98d2083f71be42f491cf0342053c51c81fb060118f63c8863c8667264c0a989f106652a6e5c4936d16dd2a4e21586630a892a2651c91410de600dc1c046bd8d7a22748a2826494fb4adc8a8830894df450471082cf1ec9297e2f38dd684c30dfc1304a4d966a529c6094a399ffa4a8c8a04a2389c20c724dacbaf1f964dd24d6d1cf1c06168a44fd359113e2aea4d3c76f067d1dce2708772934b00e404189a180be018c975499382a62632113c377044e0cf44c8c767003d0f2627083c88b9702ec2e5498da39e06b44c1c8cf030625c60a5899c8b9702d405e893087931d9c1e440c18b9603048fb92d28b1321ac2c48262845f08bc7e69015041241824b7c01d00264ea42d14969a6fe099a4acc00320f2082480f4953857e088c1cd92f710d525260bc914e926306b41f685a2924b3ddc74f81611f5108367408e73041a3a8238dc5990e360e0a48bc5a90b4e2f9a199c14b23e20cca46fcdcb14e91326264883091af00e423a48b5854625c43824889856228fa214c413085121561d783b11459157e2af8a828f972a3c25f8a988f5f19bc33184748ec7312c77e8c148ec30ebc1d88bd28e93044462145c58b8a1c5a2acc55915d51cde4e684c113a11b5652284c114911b462f388888b1300f48fc453387160e24579452581762642281c039234911de9e3810888d305e491c4007800e4fca214c503016a006a198c42913a6043c525418b8ba6173c4f6417d88ea18ec20e41098f22088c45a40678766524a02ece8b203e082c82240078bda06cc2f6805d000e05d43c885e709b6170c2d0882900ce31d465b8469016215a424186170831019e02e80070bda05f43b685e707aa019c3da81750f22136c2e185a11052042419885690316140468f43018e061bf489c418b90520e940ba84770916134c11182c101be0a84382897104c505f62f381750f22136c2e185a11052062c4d2809b0211001e2f681b300ba17b4180818b02fa15dc29285330bce05d42e3895d080e001a299c05d0602062c3b187b527ee0174299830106ba) (q (ReplayFast.packedGroup 6 0xec49f480c1187512e602e85cf280a4f6425c872c89870e2c1c48ae689730d441d883af17ce2f442da81cd17c9120651984810f950d061d883b517d10bce1798007097e10a402e8a35152e0d0450f4463870a0bda179c5a7000e12fc214805d146a0bcc50f856307620e1c8d085d10f6a1f2a214c2cd000d0fd62b1930886d7372c535434187620fd2003c0071eb908b6185869918d1047e2d585f71142228c47c8807023e309c9b68c02823f21a408f8efd176d047e5d38ad6800f0dac116811f0682001c5f48be7076a10a2003c3b1000e10a461e40078b9e001c23185f50b522f0c3918c4888c7228445588f90fc6372c2018bc48683047c1b5822d06822f9c48b8be30b9e17d445188ab21c21f8c4608bd1039a50021a0c11f06d608b400383b1068210a61c584708683118c5e1411f86d608b4003811f068210a45cb8bef17da174444144298b4e173c65688ab0fc610a41c58883271a2e7a214cbf3173a0ed41c384708683169c1a084290a7e17d4239c5d1153110a662684291791047e003822d06d611cc51a85a70b9e32b445088ab10ee1f8c08f84c3110612e2261cb9d17aa0e1c6ff4473800e08b41b58473098614fc2fb855b01822a4229fc8a321c24d0c50f44c388c62f22239d3d908e50fd6157869f07e912e64608b9088e70ec42d385cf292e32b2238c56327b50dae1b5822d000e11c45198473150a12063918a1c88e7118c5e2447188e228d4116836b08e228fc2d385cf195a22ac3f183b508e60e1c1ef4473800e284a238c5a7000e0dac116834108e217442fa88ab0fc6100c50f44719796118e15786388683169c2e78341195a22ac3f18403145110a61c382af28c10dae21493f2845b03941168c1f0ac630ac2fb88a321c24d0c0038bb4845b03949e985cf045a2f5c61285f51142228c47c90e11b96309c00380c117663fc4610422d8b9e03949e9836b195a228447c805d11be08b21b5c0e506d503060e680c086d74f4c2e785630be2228443b80c1023f17a46eb91cf0d820daa072c5ed27e6001c2e4878f0bd205dc23184db121a168406083cd02a2473c4b78f390136480c07284830a1201a4351811f25d64afc4cb4463a7e6001c06083cd239e3ce4901850908c625bc0964463879a0ea43c78c950132330c07286a327e20bf44cb4429875217a40bb805d0182375c0e691cf1e7211cc90192e90ff21422199c33315c1100e1c3862a86d7032c25c433395ae0cc62b185d110f9030602e80c10ac60b3442a833106d61ed43e58403097e0cca201ca5b28322a121b5d40527b20dac4d8433186620b321b5d1a108ba173c16d40c186d618e49f785a705e6173c65688a1115623e43f184030f6a50746e580c128c9100e20182af110628f2201ca271182285a1b5ca6914d6286452a85630b4e173c441936d14e61ed453a4333a1a62962116cbdb17b22e4c1168bd686634fbc25f82f3946a0abc50f42db950a1a7c50f42cd94d212fc535422d8b9e220a0ffc4810459077e31385088083077c020803d0a1107765d282f6828b088c166405d800e01742f681450772247c35b8d27154a001c02e82bf122a17b4003805d028a077415f82230d6e349c48f83b90f861ef41e281ff05b60bcc22d8301053a388c49442f389b605dc2f4926285b751342b1833126da475c5318d7b139107762e5891e828b001c3e187bd00ba0afc2f6814503ba0b6c199890905e50cce15f8145078a0e6c111824114710bce1e282bf28ee0ccc79282f31c4607cc8f9895285e750144f1865d12750b6e1e2839b0446090455141dd800e017415f8915000e01740ee80cb057e05143e187bd078a088c1cd871b05e617a406f81a30b121b8c82b882305b6259a179d40506020ccc49483c10805077615f8145078a088c1cd919d0dc627c4435826303ba0bcc06c41dd8446098c01e81dd248d0b5e5319119139109e62f38dd70eda0b5a0fdc569248907360a8876d11290516046814506d504be51f89f701a62a62060c7551459017600380c10f860e6c2f687bd03f6017407381cd0ad204bc1e18345059e355c0d68d9f196e351c4c689930e7a10b40cf8544825f158c09741cd80ba07ec00387bd01821f0c1cd85ed0ac600041fd812f07860b3c6ab81ad05160e0a097caf5060216a4139937902a61d5486d8a5a80bb07ec00383c707f609e4060805d0ad2001c1cd82c50f861ef40fd85e90346158c1fd8463289a136c0e693090c16099c3a587a708ae14fa02ec00703f60fec2f485ed00ba04bc0a889b5239d0176003839b058a03043e187bd03f6068c2b183fb08c651340e6930900ba066479c895b1cc601a48a980832272099a02ec0070bd203040d1944d0ac60e6c16287c30f7a07ec1fd8463039a0f1c4b781a1029e061c02e84290985118ea268aad13b62a642e785f311460a9e870888084f304bc0a89439239d07ee0fd80070f861ef419982790b52275213cc0070ac61f0c3de81fb06660a9ca3b85f31142228c47c90e116960fb41e0936108be436c13c83c102e61e341e187c307f622a41648573152e0e44524445f947a4d6451543ed93c60d2e9ac89f4866727dc183caad071e294a153c1fb000e1ef43e18af5060216a42b182a6860327d4169caad0dc2298a153d4770be609cc451937921c21d54520935914c509ce4fb8227a94e29920fdc0c1000e) (ReplayFast.packedGroup 6 0x33d20c7c75326f106061de8cf482170ed408f838b1b6e042c0c08e26823f216c0c78c6c80170e2c1da949b06b647ec42e88f921c219f4a32400780161ed42b1800b023e2204003805d0f962a3c13c838711862ea448688bf26d909e69c6885b11f23bf452c400b823e01744408637000e50143664007904a17a444087cb0016047c00391cf02a2242413c8a8f12620e1c2144931876a24d49c6847110b623e4a32874b150a50dc26081fb14ed2426003805d1102047c3688637151e501449a48c3870e0e145d148bf8b4a2f0225cc4b91bfd22561d98cda9103002c08f8a6890fb0e549ac90ab17ee07e461048258bda002c0d946cd94b21b3454247cb80164fca2fcc3890b56174c1d985f905ed1e9e2e7872c86630e1c1c48ac28623173c1d7848085333ed4543400b8532002c3de87ca85331f0c14c811f085250141984301939e2b24523400b8016068c14cc7c328121ef408f831080171ef408f8a8f0ba2047c3e180072952228486e800b0b524f7c8d587a71821002e7c6811f0ba252a445090dd00160c048d58a588017228c87088a1023e01743e1800705860a6400587a785862422005cb330016158ca44869f8e3e2202198c89515190c46188887c86030cc45904299914643844508bc3160a4d649a583451745047e08f8301097e001c3da87bd0da2209454b8a5b0d3e0b3213cc199075205dc52f827905324ba41a7471ba6862762180c11f000e1ed4368830100ba1c6c1c3856308e20ebc52d85cf0f451c6e02e93d91262285a180c7bd060208c43da902311790c063de8978823f0c043e5811f060220941c385a7126918e626a85828603047c02e85a7060218e45148a65070e24c231cc8c3070e24d2180c71b000e0c0408f87a700ba169c4c6893b117e18e4a318a1092770e1c1c28a148d3f1a7c5c147a780ba4f642d387a7117f1744a4e85f48e37528c08f44d382ee473c0a8833384fe0a5445f411f823e0c0438d82cc823f047c18081a314ea169c2698301023e068c1988a54823f0ccc02e84d30b4e1f0c08f488386622ada199c4d306651a864e18ac914290cce02e86a10b9e174419946a18b4e17d445188070d42220c4348add06622bca350c6a10b4e230e1988a1689a70c0449d81a312ce256c003830100ba26342d385f51146211c8e7815109a6262a284c48b1186120a269c3a90b920c040d1800701be037402e85ed247a0d3c2698a6d14862804089872b26a5134e02b85091eda480c20684d2931b0ea48e780df01ba05442f483d102ee206416786ad03be189c35d83f324e600f43b780d70615262e18081a312f3017450c49678b9e1744616495b8346440249dc5ed036a1f0c18085ed036a001c8e780df02a201741e881770d42169c2e885f51146201c49d888310d2276249dc05d1386201c02e85a7159228541cc82cf068a3fec8769273134e1fd43b38295066a007c48a8b53011600043408276866724ec5e5411f8666158c08f493b95de184462649358ba20ed43964931875e11c2180c301125317b43de81b2917b51c45394301917a17b40d98301114643843e1805d27c1247e586886516050c062f683010365245e1e591e6922b4adc9624301914243742e991ab0f86001c16188a321c2228402e83010d4624261fd934a917b51dc45e48df89022c32461c22b05411fae4c589968e2f022c0a246ad8f1e05d41d483cb059e0e0c11492730b9207d40f9871701ae077c31386ad0fd517e61c485f9271507060fa81c0917b169c232465f868a0362274c4690035062e4038edc800f062c51980070316197c2d59405139e1ee40d18a8f09d227aa44fc1a3166522062e8936d0b6a4d645908b3111022c6244ac3950ba2158c2da85f3285a2a1c45190e11fde4d6438f8a471103048c46a487d8f862a3243cc74b10ef05447fd43118ac62a3c4e785d1285a04542f98311148d20fe1ca85b48cbf001c0c5865f0f7a2a3a32fc18b0ac60efc98486cb150913a686d8a8485b71b2c1fa418b8316001c16d84bf0f7a2a6216dc83f0462062c25f865f152e0b6c1ca84e8907f062c412c4bf00ba287a3fcc1a327c1062e32f805d031628f450988830b9e28d23d3caad145226cc44147558bee228c40387548f47285c4468a628eab21a444689d886030c049a18a168d472ab49a18a288317197c00386a30ac6068c02e87bd0bee228c87088a111f243740c58fd71b962cfc9a18b0e8317062c50f888d152d1a8e00387bd0ac601742fb88a111f21d542fb88a3100e1a8a3aacdcb0d411cf62e785d1167509c63588cde84df09bc41f8f2f04e23c9a32ec65d090519b63368d668e3712fc2d381a300ba158c3e588790d4727444348a1e8d43276c514856311791a564ed80a71451197e3e180068cbb1a541c1426fa0be40d41378f4a8c6f0e1c1c58bc28c572b9ca738ae889ef0e8c27b45f98b5617e213bc3fb04ed0bfe17f89788c3b0e7c4cc460f8a9a183a02dc65f00b50a2e1bb828a84ff0f0c13f458f8912163a2f8c05d00a1036615f80d88b970e24461427787fa09da2c7c6330d410e9e1d386b50f4515a61d883b507662c5a29fc3b1076a28fa25cc7e11df912062d48ce88853017450e42f38ac60ecc060c5a9018103962ad85a508c503061c582f6800f3d7417980e5000e017421480c1090230f4a738c3e818310a425c8be3187a)))) (q (q (ReplayFast.packedGroup 6 0x1fa43a98f8503d62b64563871f0e4e0b3c1a288d515c60c1495292d5023a0bfc180c229003509d647988a50fba463445190e1100e228442588f90aa60c0462490f11f0e041438f88d5182604ec3ab816b04ea1e141078b6a8603438440387e925f20d440bf8105151a3e1c38f88d514b10bce47988a3100e0c0216cc03d000e311c6118007007a2b942e8856326da20ec2f98c0f17f2228c167834507321fd43e18c4483bb189c0c6418185820f341d2817704460fba05bc0b70162049e31283f2807b00f43da81810b4e001c09380510b9a154c2f988a3115643843f1934307c60acc507412788be0b640c0803d0b4e001c2b182f300a217342f988a1114622ac42587e303ba049c2148bb0824f21d42e685a7071623642da88c1175a2e845d58123074211e425f812683bb289c2d385cd0be6077445287dd0bd60e2c46c85b506aa1b640f4874b0f0a19dc1ab81f914410d5e2d385cd0be622ac3f183e30556228c87093b90d321c1425d852886ab2e3c0fc8b9883bb169c2e685f31142212c1d881dd09021cb44708bb083bb169c2e685f30762228c240872d03ba2f241ab835503f211e45e6887085e7169c17985cd0be6228445190dd10ea4384372891f11be2c3458383a106a216d423c84bf1612048c09342f3979e2c2c43982f288bf117c2d386370aa606042e685f311561f8c450884b05b20e9401e80070eee123427584f708522f5227bc007007a0b641d287770302173442a848089d7001c2d3803d03020b6431b845f091a0e943bb8a3d0302173416c838b0b6a13ac0fc8a3689d72364515448d8aa617342f988ab0fc60ec431f8481141d117e682818087db0e7c64a43e98762524a0efc011001e02dc0ef42e182761d5c3ed41af87f603620c0c181007a001c35080510aa61ed42d380510b9a06ba166c2cf024613dc65b425f827604e44f24169820a048408d816902620fca0d7c5f31146438445e4181807a001c0c081af0d420b640288a55073e1ed453982cd14d611e42d385530b9a17cc452918d114621d42758d3b14da041409341af8302169c00386a1035e0e9402885cd0aa617cc45188a510ea463452a8a43027622bc0b48a6d020a0b345358479024d06be02889cb05c2290a0c0c03d0f2217b412f82cf0302197c87a897f02ea06ba0c0c25f007a169c00386a105b20144517818113ce07e45368589059a13aa16cc6a127e5075687088071bed074e3c8839f192a08941e782cf02ee367c0ea81d307d2189465d82d9063d097e01e85a7000e117c24683a504be1ddc7ae425f8f22097c02880cb0b9a154c2f988a111464374870819303461ee41f646a18f7a00f222fc03d000e123422f8051148623642c4c7b514e5117e01e85a70346001c02885530b9a17cc45190e10f720fb40c0845e891b00f42d3800700a217342a985f31146201c3de89cb1592290a214c3af11c237fa0a2c229122d049e2e1848d031900f6214803d000e049c0a243538aa60bda0a2c5a70d42014453285cd0aa617cc17b88a106a6212c7be4127800e00f42148127028a169c02885cd0aa617cc45587e3145244c450841458b4e01442e685530be6228445590dd0fc61b940a289f7142218fc1688a3e828b01442d385cd0aa617cc45090dd0dca228c87086a313ee294c1c28589155a1ad40a245898b121e72351c0510b4e17342a985f311561f8c529853f29251a861d78a648cfb0e7c1118e1512fd17be1ec91008b631f4c40d45898d320512214c03d0b4e0d6e003805101d3154c3a9888a807b00f453a812701d2001c01e80511862169c2a985f31146438445e88a50fba21d43a987830e3e265c34c835b14d50fbe0a282410d620bb40e28efe854f252409641458582088c1e683a502ea266c131896b016205141c1829f01be0fba074c1270b4e001c01e805118621d4c13c89e70aa617cc07488a3114a0b4487087dd1486219453987830e3e251a093d3f3007b00f4093800700a2154c2e685a70be6228c87087c30d4509ce3e18aac824f169c003812700a21f0c55688d914a6068c13941278b4e001c4ed805109f6228c4038869024e28a2139c55313ee09cc0c0865f147d049e4ed84fb1146201c5648a531142212c16287c30736276c5569119054e28fc1a28a110852299201ec03d0f86049a294c5a70bde228c870888d10ca285216bc75f265d049e2d385d1000e01442a985f31146438413c87f9000e01442a985a704f201442d385d10be6228447c87e9024e068c4f241278b4e17442f981a31146438445088f907da3e1432f89e0807b1f0c01e86370aa617442d385f31146438409382d70e36270a16bc80708ce21a451341278c6e169c2e885530be6228447c87e9007a169c2f988a3100e1e8c3aa86a1138614a4513403d8f8600f431b85530ba2169c2f988a3097e274423389b0807b1f0c31b85d10aa6169c2f788a111f21fa445182c5073600f416b85d10aa6169c2f788a111f21fa47c28a2c807b0e6c7c68177000e19f41118aa7007a1ac417681c503ea415a01ec65f04460b141cd83c702ee21ac693858904c61afc9d08383233a252c01e92b10b62049c3768f6c8cfb18dc16285d10aa6169c2f788a3114223e4870839b0cfa0d1436682a71f0a2712366cf85147919f67c2845e8c6f001c028442982761d5c449435b8b4e12fc98e42798782) (q (ReplayFast.packedGroup 6 0xefc35086cb289a0fd2350c3bf0d4223cc2d48aec8d434e1c450469fa5ca12fa33ec1a313b5156e2ce920683ab22ec5d540a38016028c0ea85ab0ab60efc16d455b8f8629d20eac0ad0ab62ab453a85cf09922a841cb85ab0ac617cc45088a3111e201c87090f10f36041438f840511aa2a0c53283b703aa17c42108d0e83ab0e641cb878b02e228a410e8843059202140ea455b877e1b2c2d583f4814702b400580a30f8629aa051ca99090a028c2ad8561152211ee2028a7881470efc2e8878d0b5605c498493790be61b1436488a3100e438433e85f1125a2a5c50f83970396132420790f10f361a7405181070e12206c42c885308f63d9a33ec5ab031d062e0288c510e02228c0c58a9e83cb104c20881e4807b00f45fd466d8ac217ca1d1c5d109910d4e1d183528cbf228c166880721c2197a240c5a50e59074e2e885cf15dd04660a38b2c8017002c515800b03a61ed42f68a3f090207ac4748387138a284c63a805d0ae20462240ca3f0ba214fc1d181eb0e5a169451b83538e7647b20e9c00b147a120402e80510b9a539c51f838b0b520d4c47985b5145a228c51b81f903a62712240c00b147a284c1c585a90ac628d42e785b5059a12044288a3710aa228c0fc880721c2271432fcd2f06a9002e32f800b149219b43da8a528cdb07ac3918a150be22274262c71f0989197e0058a51071616a41d887a71491077e2d485ab15a5002e0ef800a84d317444d941df83be1ed41d182690b4a187439d91ed03d509a61d883d904d20abca0e82db143d18765488a210e462a82134c2cd0ba219b20efd4a300ba17b4a24857103d604662e483a70e721ccca2486b503be0e8c3c78177017a347c08c86bd0c3a09a437f870306e247c44078c0b19ce10bc23a88671e3d002ea51800b00ba01442e683b10902017402885cd03d631d417882cd0562283a005d3d90cfa0ec400582af0d3e287a005c5a9001605dc1f08b290cda21842f5888511e60144003865f15221a7e2e784808cfb4f641d88a970b9e07ac238872d09820bc42028a808cdb2a642e782cc8cbf136c65b84050002498a1a9c5cd075e0e2c2d483528a0f0b2c1c6885d0a0e211c9a445078f16216c42e857321c21e62277c4ef1f8e19dc9168507227118fe03e8e5e841f083c7874639a2ee1044400462b8c5639b4803820f1f850b7e16f885c8c6f0d9c95342918522447a315c62b0412085473d462ba07e081c75b460ba1163a4410790248bf73a8485684451d2d17e602184188bdf01b40ab45c1a10a3dcc0b38e928b4f3da44888f5702ca39222c4c557123914a601091ec86a30d4421b44f78aaa3eca262c557098913be82487ef1f8d13ae959834280830ea42e49345008113163a990411f09130e1648d16837b0f3c8ba930b0cda1eca0ddc1bb037a15ca25fc4d709dd12361da880925f1117e15893ce88b7177c0b9878d0c72244a15bc397056d0d5e1ab84328853467422d8f2512a50fbe1c3948286b70b3c1854283855e0a0a1abc26b06a319ac198d14305450b66098876d0b290b5e098859483d702b43da803d151a001c028803d05ae07ac52c85a911e622ac3f188c114d10b5e05687b506ae0b5c19882d903f23104003805111e6228c870803d151a118454342d985b20d421abc1eb007a29a21aac5a9277102de16a80b686a300f40038051151a2364523433183d63d720f0c3cf0f6607841a142d98f6a02b20e9c2cf03a60e7c0ea42d783d64fca166c563098907ae3de80ac81d3154c2e883bb0ebe0b5c2bd860a815b00f454780e905b202b407482cd034600f400381eb00a2154c19883510bf604ec52c43518af615e416b8c02866303a4166803d000e01440fc833112fa291a166c0e905b207ac003803d00a2154c1aa87c306a20d5c16691eb0bf604ec5904357a3d625f458c4355a3d625021a8d1eb16490d0633b86f30fd50b66003803d03d616a46228553188215ec07482d916660d041a88c2485af1fa409d82d686a325f42fd8bfb027607e4608434183d616a401e80e90af6227c16cc007007a31142a9813907821d4c37a41eb807a2a3c07481eb06b600f400382d9066300f40d18a6885b3014413c87c3164907ae2f781ea84eb1f8c9ce41eb807a07ac6138c49007a09d45fe80e90346001c01e8c4711e6228c87085530b9a2cd45268cf5059e0d141a885b50f36352c6214275800e00f446c8c4683d703a413a803d000e01442a988f304f2228445188f921c21fa40f581a3184a300c43e8f8517660b445eb41eb964a2ccc97c875306a21a7c0f54275800e00f4028827904ea2fdc0d18b1884eb00f4003805104f209d446c81a3184909d646c8b328493158c35440e9807a001c13a80e90b56225ca04941b15d20ed412494490662370c4c2424992fa2b42074c275007a001c1248ae501d22ba2124c007007a09d41a0878f071217e416c88f3114622ac40388330fc643545648dff020a23a459a8bfd0e92304c1d185c128921cec1678c950d322f14185821b038e09241598b80868318ac26185f905b2173447988a31156201c87087e328862b244748c49166a2ff49dc8dff18260b3c050872d07c60d04155823f0cfa2f1216cc8e9188d09d601e82750b5650243e18ade84eb00f47c682d904ea0bce3e18a6884eb0bcc53488f3114223e42a98177078e0e6413a8ae915ce) (ReplayFast.packedGroup 6 0x317a064c2dd0146016c2f681b507f61f0c3de8399000e151c1e885cd0a1a158c57885f3114643842f6857105ba028c06480d70d3e062c71387f50d320ddc4838f170e09035e25d84cf0dfa0442064c50d0ac617b42b886e701da11cc269405b8192001c2b182dd014617b40af86fb0dde1bfc38182c305564ad46c183a10a1a15c42a383d104da056c18f81a10f9236bc8f686510b26021406b843d033a0d34478830f2226050c3d780db03ee013c148824f00b60824850424fa05a3ca481c903b21d24e641274291970a1f9c5b941f79e8e42c484c9031096a016a0cec183127247048b48dba82b71bbc37f82c30a8e0f440ce8625069a056c3da81e9052233bc154912b06ee34aa0adc34d0f921dd48f686510e72035c0ed8ddf02b648a4a3a415f85ba028c003850d0bda025e95a8d830742151c1e881a3012e0c7c3e491ed0e721ccc0e282a505460ddc38e86ad03ee0d34313927e812f068c90092b51b06171c1d083d102ee0674312815f24e60e0424882a300d6189c00d818d01fe168404b8705116a3d8c18144918db21b5c37185c50f910e0695a8d830b8e0e8437682a300d6189c248801a819317b416e80a301920b0c0da40c985ba028c2a3800707a203240d085850b220e0428685cd0bda06d43e1856315e217cc45190e1100e1a7c23680a1094e1a64713818a87030b7405180c90bda06d41fd87c30f7a0e64003850d0ac615c42a384bb099e1bf43768fc505460ddc0888c5f03ea1dc496486191a5504460888089208d03262f681b50f860fec16e80a30a8e001c2e6850d0ac62bc42f988a321c217b40da839905ba028c1e88381059e032496a871f0d3e3e1c0c5c18b144d0e4e6c18d2482ff0e4c2d5817e8923063407f849087032654064815f86ee23aa003c051000e057c16e80a30702066459685598826186a1fac3f5152d11ae2f6863c8703001c0af82dd014617a41e88177080a00048b5847f0826168a0ead44d0d9a1fd4507415f85ba028c35e805d0346001c2b187c315e21ef439b873b02be0e040ea846b0982512a235c2dd01461af402e80070f86068c3de87370e76057c2b184d301be0b0c23585e903321bd492e83bd251e11ce042822e88d70b7405186bd00ba001c3e181a30f7a1cdc39d815f08d6134a236c40f290e289a0eac5630f862bc40ea84730be511ae236846b010a09da269c56315e2134c2e7869f1412132450744d383aa1e845c2438185ba028c35e800700ba1cdc39d815f0346158c3e187bd0bda04441c085770ab10e062ac846b05860fec042838082bf1f0c1cc82cf068a21dc0a884d3134e1d9c7ca858b0b3a06fc0af84a68e770b7405186bd00ba068c00385630f860b0c3de85ed0976133c37e857701120004269811107f6411a39bc2dd01461af402e83990346001c2b187c305861ef41e885ed23b2473c1fd814f248e0ddc06492d5122a4fb492e82a30dce44e420481110c7b498450141e589b605dc2df863d08fa079238dc3fd227104462fb88a3100e2bc408846f5952610ac23a88d7116515661fd9076877b1dcc2a041d59146201c45088f90ec60ef42d285591dba0752088c6cd0dea044454d46f58d9a05fc1c98b4511762d52366c88315791b2691781f08d8b0d3493f46bd85ba028c2f68051000e06d4350c3d11032360c30d92b50b45095e12b83088ab32b6c2ac936c8d3f27644e9883f1385028e05186a0877b312c5778edd1795028e1de80a287eb130454043bd80160e8c3de87c30d3e16a42b183bd0ba64d842f986bd07ea04ba35ec3bd26c2034ca538a5a8d43028c1d1800b0d411a8e4f794770b691a863e187bd13ea16a439e85630be6228447c89ed1b9627da34fca9721b62ab2349c0d3152d024e049801a8cfb034c535465fa39643b21d1ca2b00160e8c05143f58d2622821d1c5ed035a27841d18863114243741fa85f10f7a47ac097819287eb0e8c43188a321c222842e983f507860b3c1a288a90f7a16a45cf8395291216d438f8d4717e10fd61d185630b52529c51643a38f8628f20e9c5630b52197c42840a39eba002e05187bd0015028e051800b145602b43e18a3d03a601440d185a911e6228c8708807138a43c47c381050e3e23541fa41d38f860f1c0bb85e9034628f42d4805d0732074c1d18405000245ac685827f07eb2c7c51641d38b52074c55f8acd072a22ec2da8ac515960b3c2df84db0ab616842028000874728dc1d18a3e8017028c0058a2e8253187c99240a38252028c00587bd148504a6051867d14a651341df812907e919f6051800b05b7068c521418782761d5c28e40a381461ef4051800b05b6061c2a985cd0bda06d43da8a7303d616a468f8c750be6041434f8a6c85b7061c2a985cd0bda06d43da82db03f250942f988a321c229cc50c922114d90b6e5a382c7046a0b6a0c3c3d500a217c41ae8187058e2d1c16dc34d14aa34dc500418f8eae2992051c0a30016063c3e18a75031e07ac1a98a6d0b4a0efc16d8a6a831f19f435089cb031e017453985630b520efc98486cb0b5217442f988a111f22ed44a6839503f216d4614418f80a2158c074818f0b52169460381f9185d1a8653a867d8cfa068c0f586a100ba1a8a350c6a100a11a8e3518dcb11fa240c8708885295227644e18737072a42ac20289d28d47158c57685a911764de443c8ada8d43))) (q (ReplayFast.packedGroup 6 0x3440f540e58146002c18d80e5063e16a402e80ad04d2276c1be8807080a228c3368a82863f028c18f800a81cb028c0d180e4863f246c02e8aa0859b044c166431b81ca017413942f78346028a072c0e500ba02b4051800b14ea0fa4430888503ab10141ff415f879a0752072c05d0146002c134805d14ea2a841d880e48147028c17b805d162e057c58a830707450c4618885d10b5201744f180ad06fa132440389ef1146101450585f2862301744fb43078b52174412440a385ee01744fb80a313c60c1c2f889df13da372c39188fd13ce43843e1834a860f0bdc02e89f7077e154c0af89f50b5215c498442f782be0bdc1d1838f14790bde0af80a305ee436c54b838f14910bde02e830685a70e8c41d89c483d7292c550897d14d9074e02e8aee82a716a454b405d800e0174494800b02a6014436882d3063629241888a4082a70c6c16985a911e6228c87088c50e3e0d5434c88a5231a228444785cd071616d42a8850d05ee07ac02e8929001617ac0f4874b0f2217b45258a1502a6074c4e342f783d60174494800b0f7a0bda18dc05d0f6a294217bc5ed077206d217ac2f514a10b4e3de805d14850b362d2860f09ae15341f541e594e6246c536405d8f6a01720eac2c903a907862d2838510620bdc4518359108e4efa0b4c74b03c1054e2e3817502d21b1c2d084d509be147409883f306d602e4694857480bb017448d85a90ac6236434493590e9623d444285f30b9e054c0c5805103ca15641d88761039a2faa0f2c7bd14d5054e02e85a90ac64d6447a88850be6173c394838f0f7a2c9c2ac88db0762054c589405d85ba07ac2b1857d1252161402e818b0da21d2c53182cb075e345442d885f10961f7418d878302620c7c06e81e523ad017602e82d3152e173c5138a3d05e20abc16642d380ba073453182cb075e345442e8a97070a173c3968a2705a628f22bec05101a22a7c494857d0b22062c3a580510bd61e442c9928307ea10140f545938b9a158c0f585c702ea17b445088a5111e46343ee81690f061c7c36385a109aa137c28e813106d60fcc20485748b23161402880d1153e28f41c281eb076211c42c5c40507e916163de8a728afb1ef49f9412785aa049a214c223057e10a22bbc1bf099e129a2b9d21d116206322b8c6cb13d9157e3498a3c8ab7017c0ab454f8582447226cca2f0cfa279a245c48b0b410d9e1b3948481a3173441885a50e564b942a740cd8f62150a006c00d0962034406685830fae145438684d88ab3524c8779358830f155c0c344f78baa13da285c3cb26b912fe2d784be856b177415a43b7870a4d2212ac08b04a9028e16e80a283cf0edc0f34247848e04aa0bcc1790e2906de15781b689db24bc00144d388421d62248c4911dc208fc7694491a0021bc483144738d0e1b3c42288d087ff2a642af863115050e4e86e88f9109d0e0647686c124e90dae2df850b09be104c1f9435394b6130452b43338d2a2a3a180cfad216a144484f42d38afa15fc9d942918c3a29b2127c36b145d089e38e869683ef46dca4441d58b3e156a0d7c4ed03190676961925d0cce11d2032c065254105160bd8144831717ac0f441438dd60aa2003c0070bda06cc0a182dd035e028a0afc5ed07fd056e1e581f30d75054e2e7815b0da22c8a0a1c15f0ac6050c0c582dd0146054c0ce82cf068a4a4416183450b52174c2f988a126961ef445190e114521ef41ca90ab154106760c585a902a60b74051819d0f7a089a0cec5a9294e0b0c1e28a170b52174c2f988a111f220743a688a321c2529c3c583952912072c392869b0339054e0a18153059e0d1494881d5000e277a0eac7bd0316001c1ca86a282a71ef40a9800713ed054e0c585a9000e054a0cec8f921ba05cc1e08815259a4d5440e821b0266195430685b10ae5062e0c58143033a0d141679291031606742e987c305ba028c0ea8831153d07561a282c30f7a1f0c450934b155906763de87c305a5062e3e1800713e9057e2f680070365056e2e688728287001c7c64111859e245c045830481fb110c85040d78b0e4c7a064c2a3053e198438e40b38602491a003c00703d5025e11582a480b73ea428b9098800f0b7405185ed00b6025c161800703f206d2003c5ed00b60b740518097058602cc2f586ef0a8e001c286834d036a0f441d08d8325220a2ca27861b07e603f4154409780b6025c0fc85ed036a016c04b8119059e0b74051817707f64a9416e80a3080a000413f82290826006a059c3530f91025e02d80070a1a0b7405183d10bda03240d18cb7012e48041a680b301be0a2c1c940c98bda06d402d82dd0146151c003850d07321ef41fd944f0ab21dd47f983fb05ba028c2f680c9080a15d404481110ac6035a088c3990dce3f1415183770456199ca15801e81af411c235916e81931f0c1cc82dd014617b425d84cf0dfa1bb42b1857501123f142fb904706ee0754451405b85ba028c1e885ed00b6037406f80c905860a2490083930369032616e80a300b6037c06e80070a1a17b41e88177033203241d08d8303461b6c6dd920124e63494248829501ae1aec24e81110f921d94357863b0e0904463da86b323da49b438240d785ba028c02d80df01ba03246c181a3074236ec31385470d89032602d819905ba028c003850d02ee17b40da83fb01920b3c19992112412) (q (ReplayFast.packedGroup 6 0x1d4c0c74007800e002a006c85d2235002e093803d072e1e5c2d581710082174401080d1001609b402e8a15015a132452580c100a2101452285610be62284451880708da05fc0168105020e22ec0068a4108260c440db91ce8183034409380410ba200f42648a4b00ba02b40108a15072e1e5c2d5800b01820b0c286855309f6072c4518699100e29242368d2f01421014522835712aa134a01ec0c101a21f0c52840218182074c0dd81d500420344060800b0f86077c2f8803d04f203a435b8b1d035e2fd20eac1d301821f0c068805d03762ffa0e9c02101a2030400587c303be17c402e8ad5015a09e407486b715622b3c0d7cd27035d06ee2f8855303a9049e0688021138d010602080d18ac60342006c8f921ba1e341e090cd259a4d5440e81bb00190346068812703a5075600585f1057e0e6c31a8700824f04542d581d50ba2049a0eac05d1559074e0ea85a901a2074c2e886a883ab03440ea41d380420174579802105de173c0e941d5804227620d7c1770796088c1cd886b070602ec05a82d50c361be400d4127993217ca068c7c301834fcc010c05d015a049c06080d1076a002c1dc8021000e24ec0d78470824f030406883b50ba2002c02e80ad07720084003893b0902292a068c0d10042001c16d40d180ba008400385ed28ee278c0d9800700ba008452983c1001602b41dc8a15078a0e743e182c314a20bd42d4839500a203445258127114217d40d7c4050da9049e0d7912d1481034601080070016017405683b9142a1f0c41f8a5081830084003804180ba294a010c05d015a002c01080d104e609d409385d1076a4e7442d885d10c223e48708885266a1d2c02085a90182376c479854b0e3e01449e084db029e015c8c840418042049c9ce885b11f2002c02e80ad04e609d40688041070a174499a874b076a2614238805105220fd2093c05d024e09a4177412780ba010455640d18042010406885d1076a0f640f240d180ba093a020c00b00ba02b41dc8021070a0f6400385ed0082049c2e8939d2536216c43086c111f2221432893350e96034421c821b03aa0144202827307a209d42f485a30386054c06f93c126ea0d24041854b2286454c9fc846b0bed0756010897d024d054e1e8862503ea444c405834281a3158c0108127273a218444285f70976034402e80ad0016054c2e8885b11f24cd43a5883110be1f741c2929b0d821acc1ec800709720d0452e8705239e054414787f081a300841ec80d100a1054e09385d100424e7443088851062054c4f7412780ba02b401083d90bda075420281b3024e0ffa0eac05d015a0ea48f6871f02a600842b181e1024e017455082691061049e02e80ad03aa0ea48f6871f001600841c285c7114622ac42387e307be09241ac91cf277e037c082812683c3017459e9477022607820eac3a900ba02b48f6871f001600841ec85ed00a207ac21c86b90e620714328821b036609d4165805d03aa02b2165c00b07a20e1445188ab108e1f8c1ef83e304920d64155862503ea4efc15182a1020a186c1bb930283d70f640f542918bd212dc0fd427581ba4ad2139cd05004107962b181e4849f2a8448d8aac849337fc02e8a6484370ea429441539312008612480210f86054c0d189f482a700843e1800b00ba02b41dc8a27071a0b0c1e281530f1a05cc1e0824f14c60b2c46481371022204c6df8843109a1b0410d8ebd062d093e0a98021073a1f0c005805d015a0ee4513824f23d601440d788a10ac6162c2fb424f8f8617440038a9f022620c44518847141e475c9a94249860e054a0d7c8f921ba171c86692cd26aa207406581310d821d2c95a891900ae049e4b881ae8043017488082490752017405691ed00161ae439881c50ca2008438f843902a6158c49b8a55079607d47ae8a6b049e01443b791cf02a217a406e81270685093e2b187530f06237447288f9111e22143d488f30bee12a4499424980ba17b43e4805d015a0ea48f6871f00160ee40a985d1143229b408988311146211c9a98a0083d7001c02e82cd03d506de4b8861a82bf47ac4f3415382a6057c0d1805d0b5251dc124415f80ba29d20a9c05d04e629d2072c223079609040e282c104460f2c120854f03ea1c5c176826281471ad41d3822305824c02005c1530ba2002c07282d28017028c0d181530ba20394051800b02be0e141da939d10c22214418805d015a28d451b8471080a1304518415f81ca28ba0a9c05d147e039607280a30016054c3e1815f00ba02b42e8944d036e093c2f985f50ac211ec6e588fd100e0df4a4c424f9142228c47c88071b960df44e841b78ba20bc41be8805100e23e44518dcb10622a420afc2f702a7054c07280a3001651340af88fd120a201c3f1837d273a272a0afc3bf1b96093c34589d082a70a4407285d10146002c18d831f0be2057c23285a902a629cc3918a2682bf028c00580e505220c7c02885e90be20c6c02e80ad02ee1e3c1d491ed080a45ac38f85630bee057c6e584c1120a09d4533415f8146002c072831b0ba2158c2f9857f0bee01740568a6b143e24dc0db815f06a50c7e18d805d015a154c47985f70b52162c02e80ad075213148f6429181ca028c00585d100ba03442f8831b10620a4218dc8a1115623e43f18dcb273a29aa178c9d91236274a0f2c1e505e2118a068c2dd00ba) (ReplayFast.packedGroup 6 0x1ba40fa8a7a81cb077c53c81a503c6286c11987231462176c49182d3177a0ed43c689cd02e216dc08f88f90f5a1a1415e86550d86291450182b303ee1174a10885d01ca0bac34e87090472041c40d87d3108508ce1698a80843f143411941e385a6077c540838b03c60af432189cd14f608dc0fac3b52926216c47c85df130e207410f87f283c70b4c540838b04620f640f1828513d2177c44a8a5703ea28c486d8a78850b0b4c54083b503be0f6414289cd112211920f1c2d303c50c1e0da805085a71f040ef42b58826070a142c1a503bd08de0d289e88467077c1da838b07be216c9f485bd074205d400080510bc208cc59581230ace136c3104233844229ea0fac30f143629140fa8a668443177c1e090dd11f24b343d59495043f04c43a5859500a107de0fa83e10566286a0faca57000243d40ba89cd04460fb427a41e7860e2a0a0f1c0510ea6175ca11838b150107662358ec0836b175c18f41b188f20ad20d6c55d14d9025e2418691012d049620c94b9082d008e4568645004613e423e8418823b06c406c4119a1b6079206cc0d90359043626981e081b306d40fb80d90972045412440d98f7a04741cc83c702ee07dc08682c301b20b3c1a288d51ec24a94915927305b61f0c0a2802d23a209a408c87350036007c01b81f503d644e4331917481b307dc26381e109820abc7aa88fd21c2389c34c83970b6e1e6c38f906904d223fc3ee884d120a0eec08682c30f1a04741cc817702e20364261830b218a0144164837b043617a426d8857268608dc11c823304e6498c76540d981160364042410d83c20f1c14883bf09a623fc480884d106e04341a282af03b207ac0f1889325b237b4098836100a2476406581e50d960a12086c29103c2134c47f884d11fa43844038905077e1e341cc81f702e212e42db839721e21fd43cd810d020e0b2416787250e42215c15781d9043e08840f3411d89be1ef40f084c1020a0e641e3817703ee1f0c01682d321e235ec092811d100a1c7c47c8f55055e0b3c18282ff09a60a4411492a50035137e3de81e1098204140fb8345055e076426383bb295d03664bf82e901b1130e45c84c31ef9134e6e581e487b701a48c142578bbe1fca11ac27507160abc1d783db10ba438442d888f0366355c0da84c511a609a465b823504364d0c1398257099717ac3c8926284af136c202805103be04ec3ab84f703c908d613a82af075e234c1348b79036a32dc1c581b3098a02f41688273052208d42d990fd0e3e07ac1a682571a6d0ede1db90f91a29131e25c802d098e06d2262c27503c2076426244c784ea131c38f87b5055e0ebc0ec84c98f6a07842609335107224142ab855d0fc60144134890d29260922263c7b503c2172413a83a703b2086c1c384c5a84613062ed81e4813b02741c144bb8aae422225cc7c300590e6e312874500350e3e1bb9266871b0b0489a40fd871a0e3c07e839b1d3112de8a48436890f1864a6244818376340a23dc96112a2082c4af41b7836e3b6a239c2111d1104460f982cf060a3f8c0884471879613aa236cee51d8a059471a446b88d6059c0b18e3288d73afc0b28e3088cb273453d82ad14cd118e1f8841887ff196457f43f5939629b48e88a7287e3010c87143eb9cb2058c72743dd9fb23e0c0b28e5e878b41b47cc81651d110e8e1d293ae812b025400d404b870e012c1ef439f84ea0a4415881ea85bf0ec410e82df080508b61cf90fd08ba1c7c11642159f363a2c0b29076841f083c7238f2b040e3c6a107c20f1c7e082471e420f842a083a1cdc38f08823aa21cac00328524f0c739438f871a03f4225843f1d3503f6227844d01f90e362fd90ad08a2111c84d437da11a0824813436b8d761fc21adc39f06b50d6618582cf06990d562218d9686a7243c83a434ba0520824847434185760c2c166c64105990cc62ec8894863f1d4ca11412d89b6138c096431b8e520b5a129c3b304a50b5e1c5876b0fe60b5c42e43178aca50ba188c48710e10c1e8f58050860718949c9801a85ef00fc94342f58e4e16bca2942f183761682177ce551f3a059c7ac42db86f6022c18141b18f7a068c12782af049207842ef81d903610b5e2bc92fa85a700b41348fb903ed0b36021841c852711bc8df4007800e0a4a0ecc00703b10b2e00384ca857f001c49e42af800e2982148c007147509e600384c684eb001c5384273800e2a2a134c0071539093e00389f28493001c527421b800e28920fbc00713ad07ae0038a0c83cb001c54a41e1800e2aaa0efc00714fd06561e085df09e623f4408881d032a1d2c16b41d583aa077c0f082091f3e144483741e1a03a14447c841dfa102082481041d59fb221fc7ea40e5876a0fc2046c6990d62023407241d38a82238c2a141cb8ed21b720ddc7930f2a007a0dbc2ab0fda08f411f8ecc8123175c1da878d02e216dc08f861121ba23e496690cd103a4d543ae85150b0602442588472835f49240c7c71f113625ec848417f8b5e07da093c12702fe3adc2258ea482ff114422690b8824f3abc860844f216503a6186833081a3001c5388a25055e28ea066c5e7019903060608b870e522d82060c7270e562d92056c6f312d100f6003803d155100860038a4f00422aa202ec267142101061c883dd21fa15fc283403d91b62982016c007155100864d58a9c8017))))) (q (q (q (ReplayFast.packedGroup 6 0x47640bb826d00fa390403e8e8b055604c421e8485062e19ec08688031d1e38d441786eb262a023c10c8e931d12014c25482ca821b31cc2b28e8d0a4e128a07ec1a50041026604c834d007b069c01e40d189a2008205bc1a301b102661e891d924a2088c1b48377087a05240a780b306a200843dd81a50f820264051c085291502665a480af270a0fc2025c07d012100b623a80fd012100a60369182804300f413a80290042036405181e1076a012c0fc826901324fa4016409981b200a4010804b03f209a42ae83cd007a09d405181e1076a130416783a102ea1e3c64a80b70e3e044c41c80510e96473c0a8809926160d0c1918d7e816f012c01480d900420e843c78c950b920f3405181e1098200f413a82cf128e519c10d868f070e508c0da874b00a2473c0a883c9198607041a140a38052008406c804b03f20d742c487b501b200a401081f904d200f413a802d0716118417a88f70e961f8c0c58291073e23ba025c1b3007b12e406c803d00a2012c0f081a3049e0084014834507860b3c45488ed014602dc1458268816f03640518797004200a41a283c3059e0e840ba84e72442086c1628d9f1eca08941af930b0ede1d9c7ca801f030609c2051c797004200a41a282cf01b20e840ba827f154e022c16d83050306048c39f8d6b016e09a2025c0d9004200a41a283a102ea4ba43b68a5f0bce0a5c0de403d81b2068c12791eb03c2078c06c81a3049e47ac0f0803d04d21e442ab802100520d141e182cf074205d43cb804b110e23b425f8105265a3e549f691751ff6028c05bd2210435028e87a8d66809716bc3c584d7027217640b990dd111e160c0c9851b095e079201ec021005203640ba83a125d20d141454029807a00b41578021016e09d41d7838b07be216c42f888f231a1f740518235009601443ab813b0aae34ec0b587850052126429085810a3d012e05b803d005a00840688269046a03640d98275055e0ebc1c583df10ba4384025810d04e64d0c10d82d1073d043665b817509b6132a051c0b704ea0abc1d7803d005a0e2c06c802101a209a41ef885d21c2216c4478cb701424ee42bc857b0b6609cc63a821b04960a4401080d9030e028c0d940d1807a00b405b8275018e0aba05bc7bd0097078402080d90346093c37082ae8083010410d81e1007a00b413a838b09820abc1dd802101b208d40d980d12846012c3af827301471a84028404183c200f40168275071613041578895049e230401080d905a20a4442d88f9021900f63cb84c68043046406c82750492008401e82690392190c01684c70f6a06040f08291273a1f84269403d81b2008441483a5008200b40e4803d0b6609cc68f811b01461e441ea85eb016e0a44111861b2662062a05bc021008200b40e480a30bd60f543c880d9007a16cc1398d1f020a046413a80bd04921ca441483a5070a05d41d883e910b6217441a884721c21ffc17282e7236a0abc1b082c9038e1a640e6838304ca01448d482ab0aae05a441040a381b20084020802d007a16cc1398d1f0236046413a8579039220a4124838503c213140da929b00a207942f481510d960fcc148403d8082072406c85c3005a0924394811904ea376c47b87e301b200841d28175273a212401e83e903c2041414885eb031a02dc08440418f1e1e5c06c85c30042046413a87b5074e131c0f0871f076a044c02881e5008213243a581de8083036401083a50082028c14841df89b620a42e181750bd206041e68151239e15242d0896f023b026c49541138bae1d4c2ab88388043046413a8249070a0084028811d036a0782010c11904ea04740f08021049203641c2817503be1e5c3c785c90226136c0e484c10bd24a6ca1185a10d821d2c2638151239e15240fd80df01ba0c3403f843902a5044e1348249023209d40898385023a07841da83df10ba211c10d872b26a607aa0efc119023a1f220e4c1190365047608c81b30436046413a811d056607aa08ec1eb0bd6008410d824903921ed40f4802d0e961ca408c8275049220841db8557055e1b44028402184360464124829101a2079401081c9058e0d3c27740218082046413a840310b623e46e5802103c1010608c8275076209241c28c91049d008608c82750492100c42e90e107621ed40168021023a01440e682af0e52010208ec7b5005a092408c827505be1a6c34e840310be1f7442d884b106a0ec415f821d0e52155c17087870f06193c3a5874f0c2632ec79f86c10502486402981ee82331ef40f0811d052203640d18119049d047608e83c301b2068c12782490f7a1f0c0f0802d07221ca40ef821b077209cc2d9842907021e6a0efc23104921f0c01687290f7a078408e80d90586068c127839d03d607241fd934b11da00843cf85c304e610142b981de83c71ee401641df8122022431f41dd8742077208fc44f088641ba083c3c5042a10fc2218e8c812302440838a66821705448e784f113724f02083c7c703bd03960a29196812302443dd81de81232a0c0f18a1b076a024453c85db0f5624143f18c6d0566280a048c0e50e9608cc0f183b50f1a077c50d8a7913d2176c14181731462041c4e685b7023e024408590dd11f2014452b90cd259a1eb42f080cb096204c436091130b06450c9d34107846627a43d28107148a087c0f3410783c608cc1698bbd03be) (ReplayFast.packedGroup 6 0x437450f8d530bba285c3f98a5f02620332006c021034a073415e89c3001a285a1aed3d9144e288485588f70fc6031c321938b142e28541ae89de86fb065450c83b500420df44ef81e9144e4fa43b582b714410df6010837d0f82289a1bec19514320ed4010839100a20e2c9f483df14420af442e4283856e4e720cac02107020654510802103520a0a0cac021072201441be8021070a00840d4819513850e461c88a1900421efc514839723d6277a1cbc391007a28621c8c0210f7628a499b8903102e0e4437289de872300840d284b313850e163df8a2887031f14513437d834e277a1b9c1611d8d06c65028a07142227ec13381b086c327e405389c086b30374683434b89aa14620e0c34b1fc1027604e81c086ab222453a43538a7248ca0a5c34f069a052c00d81ff003e1d9c7f943518bf214ac182c615060a005c21b434586b20d3a1a1cde503ee37ea195c38b0e1d0c962c686e4863f0c7c7554323a31644bc19d431f843a428a18bd23322120f9c889430b8bc24b0c4d187e4813b02742d043058c2e1044241430388f62e6c5ad42a784460f2c87a82a686030d9495642f1895212ac79d42ef89f24fda173c3cb0446458216dc2db1e8d016e180805b0a26143c7d342e585ca0b9c28985171e850b9e1b98f0485cb3d147a885111e190b860c1811e85bf208c08f4201818a088c10042db9e82144478342cb8e321dc208ec5b909b64bac08e85a083db07b4740822520a107b610c82351cfd014e256865900a609f48684059800e39741648fcd02ce3d7c7e381ed00b23f4a0f6c2c91f9a001c72e81651f024a247e340598efa4b747e84007800e0b6c7e382cb08de3f3c1648fcd0f021dfc7e88fd303da0cac7af81631f01001e16d8fc7059611bc7e782c91f9a001c195877f1fa5001e165848508b23f242378fcf00720b4c0018f8100b2001c25588b31e210b6e9408fc68123018c958405580aa12ac127809085a7182401042cb85923f341658fc9043e3f3c10c86fd00050b462f0916a8597018c92f424f90f6093a164c60700410b160c192da8587003c20d42bf864a4a7a15ec1a509e6270a15bc22110b50abe27e82af20da145c84442af8a220d4a14bc2031da10a4e021811e852306a4010428b8f8e0082142c1ed023d0a0e8e889c285033a3c74581f50a023a320afc0210bc201442f18a750bca057a13fcaeb27d22bb213ccec91dda144477a42758b720f92139d067048a3b8a011c5e100464baa136c9c105622712134d055205e08147f4424f887a09e2125c43d084d092621e8424812310f4211407980f2024203dc07b012108e625e8090846f1594048407580ea024211ac44d012108ce2aa8090846311240484225888e024210fc445012108762218090843711040484219887e02420fcc451012107de227809083eb112c04840ad8dfe02b206cd14901b107be1e6839a83d70f34181408d85820232029c05307fd07a63e0802083cf18ec14941e58f6e00820f1c5b7056d026e04d850883c306ec35241df8c7617e2011c5e10b2a438c3378437001e008a0e5c55f13e9072668690cc838f00b42b585670829070e1188955036d070632e85a0837b1824016414b82962cb20d9c3c90ece1c4c9b1847f06bd068e7cf908102ca3a3a0cec0d71b5e129c2a1847d1321064e29b853b0639062e2dd8020830f16e401041818ce601bc485416b80063a2c108904482d30df47ef41438b36165c29c85370685049e9b58436823f0bbc4c7816302ca392a083c925020e058c0b38e56820f3ddc7ad81651c990366897924f053d02de210809080fb002c0284041851a22cc0d04033894a01f404884cf006602dc897804103460b0c08f80691a4251ba020c033016e44bc03e809107a201042f280d9020e06841ed854f08124852083c3d1020e01b44119183071903660d28041806602dc06c8040816f01f404880330286049c0b480b7008105a621585e902ee16ec2b58603007e0fcc20384950a6e0bc2093c0330bd205dc7178126828717a40bb879103d2049e29a84a2823f460c8cd843a81b317ac20081e8806700cc06c83d1004217940d2810723ba068206cc3b901b20b04111811f00fa024426783d10bca068406f91570582181c016819d0dce447208fc3d110464942019c03300fa024420480910cfe0f4408f8823029e05240e1925d016608a40a1411f812217a41f984e302261502019c07d012200cc2678113005900ce2f483d1006645048ab81a0822715ac01041079996265405f40c18eb20304767823d1ddd030611d823f1fd5028e51181be80fb008403e81a7069901f6051807d01be10f492f40a381a2044c03e81990042028c30381068147066406f843d07a2454c8a1894f06ae0c3425b91390c3e1854337837706d21f0430380a30e821654060812682271c0c08f843d00fa0c3433781130bd2072c16186fb008217a430386030c36066401f80d70a85047e161834d087a022408f41138e060b0c21e808900fa037c21a834d0225047e38181138dfe044a08cca111412283c2468a008227464c1aa811f20d501f601e807c813346f4132407d80fa014421e8089069a01f421e83d100421eec2f284d10eea002c0d0907f1d2a0f9c221907480fb026415582c3069a00843dd807d13fe281c086ca0121a6284203ec02109a20f4421e80890bd2)) (q (ReplayFast.packedGroup 6 0x34603c87811d5501e603c8167136e01e40b380f11cd218bc2988e5b0a5e00c429181a5190e19dc04384a31c76450c0178e790e5e0054413915b039e0b743bd8ebb24ae049a03cc2c309fe3aec90f94e280eb0b240fc807500f207dc85780d5034a380404380d104fa04947bc8011001e058403f80f922ce3eba13ec351232903460fc81f701a242ba06ac8fb2072194c1f389bd04d644247d7849d1e9a430c77b827d011e035201dc03b06190b0e21a84330c2a0b0a10fc21f04360b247bb437d86c242ec0fc8ea686c307d411a8eb886bb39fc74e823d1cc10d261a786bb06990a660fa823507d507b613a9287005904d60f682988267085410c83c481ab035409981350d9103560dc87d50fa220ac3fb81f1026e0352029c0031e32400c7de805320010c164e08a1109662802141c9e1145e28f43268a36837b06f416482d3011209d20dec6f30a0606f213ac2750506454a13ac13d137a000426d81a5030e03d42d08305083217e40078274827b461c20a813f082e185409e802c847308e40334347834a26921a1c233016e4262198c23300a10c86772877f1dd50c6e81e8f5304fa431a113c01f038a089a185c7d1104e07c2183c5450cc6069406683bc84eb061c13a80f5002225920bdc18b02f6442a063c0c713c90bce50083ef14210ac65a382b085c3069427c42d98cde4fb40d740218fca008213ac27500410b461688020823b0474010418183020082011c023004108861108020838f071c0104125824a008216ac46300410afe4668020854f13cc0104291903e0082057c0af0041091e871802083cb529401041a58bc200820b3c567004105662f280208243133401041098c02008207cc5ff004103de2fe802081d316f401040ada49e44bc15140a78cca03a204ac4a90cae0792035c841004100ee30a841a806b019c00683610566029c4e5401381ee0afc01d8094800b00842de8175034a088c1d28291006a004c002923d00d6529468f83a3119e02b41e582d50706166419080211a1231cc0b386071b6902b6010925d068e056430a82e1083215b420e406b80420014009803505220e940d28175241e0d3c164806b25860422035c021074a088c035800502ea00d419a82c905220d3c0d28013241e014489782ae80d7008414881a5074a05d41bd8375252e02b2002c02101f20a4401a81f3068e01ac037801900260e940d28175000a042602880b102120aba07cc021006a0184035829103e60d1c1d281a5294a181c0464013804200d414883a5034a16f400994a51a3e0e8c32d80f903e601ac1a3808d0ad6049207cc02101f2233c4c184e324ba0c2c30a86670c0a071a07cd2c300de260a009c021006a004c007806f00d6248409685670fc9004e00988cf05820e9411182d90242091a056c2230706022c4a24013806a0e940ba80130032138c07c811b01ee02b492e82a701162b044a240ad8042178433886730a91023694b811e806b00840468291069200d41d28223034a1eec16080ad04bf44e44ee8a110dc227fa12ec0210bc216f40ba87e504921682084d34d021100d61648021011a0a441d281a50b7a05d412f803500a20d1c982923d00c60abc23b8347016100d6010808d04be0e942de85e104ba00d40968541057b018c91e4263a2960a8a12ec2c100420e94a5281a50b7a49e468f85e1011a097c111817505460a7c12e836f06ea0f4c56085a100c6138488b854484bf00840d28e20816301440ac8775055d002e0ac87750016097c7d2408d80420e9411182bd294a02c4160808d2642098a175c95f11ce320a0dec1bd00410b6611192f7221906f630381bd00410b5e01085e10ace047215ec021052205d411183cb074a09040d292970a9e0714358899a857320f43ef42578716095a15bcf9b1f3e07d47ce42b1810a39ba0f6c1ed1d06087482942999d0241640fc81ed2942416a076c4a9095641340768f2c8507003c943425385620caa0fec1fd1cc6331c016424fa6421c2a124c069229507961278248839b190457e41a9837e0bb4320940303761a3429c41a78d021bcc37381ff03c106560fc81f51d01045e742905b046a418208ac70508e21b7a07ac0f5022a37a40fc8c78822b08d40fa8c8081eb0d0c63e40678042045453480670f7e2a3a033c1a713d6045c54680670dc22962033c067148e04545348291139e069c07a89ea822f0bcc08ac1cd022a273c0d389eb071200849c5885b10ba08844038298822b008408a8a8f022e1f045464117834e27ac1d9802127d21dac15b8a86822b019c5238021074216f40ba81a713d60ecc3c885e3032a296416783cf0f6e2a3460b93e900a22a1c26d809c80cf045453481a713d6008403389cf022e2a1c1418a8f032a29643db8a8d182e0c6c16c8050822f045453481a704a627aa033c1a713d6045453483b300420ae45468067150e045c3db8a8e80cf00840d389eb022a29a41d982b9151a019c42d822103ca2a3a08ac0210352273c08a87c51519069e0d381cd819a2a3a0d3c1e90042069c53481a5139e2a342db83b50712008417582ad0b960414543871f21c60c1a0cac1e5151a0e2c0ca833100a106560f28a8d075e00849f48a87026e0b5c18d871f119a291a066c7bb004100360ca8a1907220144010837d14521edc1ae84db0042159c3db93d9144e00344ef876b10b6) (q (ReplayFast.packedGroup 6 0x40e53a8a6d14e61c9c3a9817e81eb03cc075808b005e048420384a50e0a07145d782b081e70244075804d04ed03ae22b802e817751bc0c18189068902a617580f312ae081c6ba408b831600bc09080bb016a012422a840708ae125403a804d225e399403ec55700a101d60d292b9085a06ec274404d810a01f4128802f08ae0134990825901160a2c68f8075069901f6042802f080e0484047842b085e01f2047c18b003e1aaca5b407d805e115c02684090876460c6d58259010a347c99082e9081204840c5807d01ae350c00d83fb020606ac0cd82550e0901f635b8084809b4da4164804d011600bc090818b01d6101c2049321010a141489c8c8902aa093406b8d431b5e257400f866f085610bc0c581dd00a203340d583ed00fa12ea026d36901d61c6a022c01f12c6076a017d28f01521bbc16980a90092062c07a8001005e1924022932103b603c4644824d196e0b2431c84a70cde0ff402683e707fa06ac32383ed00fa012c15f404d811e180c0d5402fa286012407a93f907f20b24004c04922860e540008e6503ea08d475a8115009200248a183951cca08d40fa8e6727f2127c017804d0cde0c341078167895a0342026ce65034a0df4922854301ae2abc3be862a805f0694319823503ea012429b84a31c720914017858f118e1f6402681d081eb0b2402491430ade0e5434c816f1cca07d411a8c830326059c91980f482cf08d402481f51906064c8d78493031614e40b3419383260f9a0b3c23503ea320c0c581f900a2069419b8298815301248a1830301521a6424d84930c8205bc0b3804503b603c435582c905a219bc10f8117032a0f9c02881f90415059e8a180491cde387416481950096399a054c0a905a61c1208ad23307ce03d60fc80508153450c0249139060619ac884882d04f601b405486170822192424f8e6f05a60a2c066834d069e1b7c08a90f50a5e003410f82b3035902a6416800f003244240d2914300920c0c20d808f22d6059c3fd80f5262e02a2105d033041608320cac117043e07d410b820c822f065408b421f9cea065483041e78376101c000410181fe040419e41b5836a397c02c82171fb506d60da8e8f042639f20dac21126a106560ca8e8303ee416209fc18b037610ec00f801908fa3e3a085c2d320b103be82a85111f2d03461458a6b01a20a2c0f480cd01de014407e8a99036a12cc1c58aec81df01440778c2d23d62c9a077c0ef189a305c59d40efa3d606d41c58b3881a303340f4828b01de04fc06882c901fa042410f84db027e03340f4810b04fe2a5c1da838b07be079c42e427f989a14cc5778c1903c64caa10fc13f019a07a410f80fd04fe313462591d115dd09fe0f480fd076a09fc1568a90843f03340f4828b01df2a6407789ec827f0a2c53540d183d22a5c0668a9907160ed41ef885d01a203f409f81e7854e274209fc3b527d22a42068c1e9051603bc1da93e907160f7c42e81e9051627bc1538ab3080a0342099c489059a3e82041c083027e0b4c08f8215026608d41408665251904fe041811f05a6085411a81f50086509c747408385a6012419880210b2e161c01c82c3265204fc11981e701060adc2538163058a3dac10f8f7083cf079c161805085eb077c0f242e1941e280450885b32841089e270822685bb0e34152937306d2030c0f24247848e484c05742d5850603541ef413f827e0b0e0b3834684eb09d401642bf846e3ac213ec4ad1e6509e625484b51e6908c615d8557037108960e584d9182e0bd44f742218b6616b454f412ba53e04aa10ec27904123b6476b85111d85086e0ac81aa843306fc11341d988d607641b98e36837309940dc41f9846a0d840fa85131cb1074e17b802c839f06940e941b9892200320d8c1b113b9031e4f789f5018e279a0b0c64503d244aa093d3ab0e2504963ba86690ee21c6419c40f987a2088c16092df1ae61afc8e7924681df0f045358a9707164fa49c58a9101ab088442d40d1964e2cbc59c83b5071616cc9f483df13de217487088651bb62c6c38f82be818305640d0408f88fa11fc00f8431003501ee03d808f20d607dc837408f8462087483c408789264ffa03fc04b060901ee7458e8904363a3a03ac3ed0355013616e834e804f009c1698009009a427411290ae809b009c0048235063d005600a82d3004e087411282c9215d005600482d3004e427411a801480630994060800c804f00241698e9d1d46086400ac2c9063d002603f807501aa03448a1928f207a06e40268015041601ec397860b20ca03c400482592966091c7bd8ef908660f9c13591092466192c7d88f53063600c418a80ef011e0c2a00ad143207a021c07c924b243e3ec40188015104e456c09281a50a46059c0b084a301e23dec77c90050c46009c3148615039e10dc16e8920824b03e49258fb1058614040b08f7a81f3062c04390bf046a42dc24780f9006204941f380510a263ec2092c087034a168429b8fb102c21df47bd92ff219101fe03a80d5010e26f40d2827d024a0044007843700fe185420a84f905a90356706863b0f9d034603a928f1d6501e611d800c80eb021c03a8c8700f23aac0fa8ea301a23aec97f8e51024e062c24780f9006203540d285a10a6e058c72d41278c8a249c20c8011001e26f403f82e081f3062c247835281ab01441f385131cb5) (ReplayFast.packedGroup 6 0x45f40d580e705a6012c069812f1e6a3d1c7a5834d069e0c3c1d0923d008e0184031805f1e4e3d0416d8f070cb2092c0b1886f1e023cfc17c81f1000609bc10486ff1e91034e0f4828b019a034416980e700463d2c3658a2f147a27841c581c88047072c02d856904a60e2c011405b81a6279a025c2c903d20a2c06680e701a20b4c025805b21b61b2c9f58f4b03960cac4f3405b81ce04bc7218f4702ca016c53a404b819a28fc16481e90516039c169804b1c863d1c0b28a2f147a095c4f0404b83d20a2c06681cb145e0e2c2b4802385aa2782009c0d105a60224009823901fe012c11b82c91d3d004e07f80070c3e029407680ff000e138430f861900020b240d280130112033414587fd05a600b421b80a30946003c03687050012038420d8023058e4c8412683d705fd03fe0668b3681db0a2c0f48089019a0b4c02882c901fe00b4076843281ff0a2c02881e9019a4a34076c61f000e03fa009c0ed019a14b4044828b03560b4c16486ef0dce00b408b866b168e02f41278271002503b606882d3047203b402882c922120d0a076c089019a0b4c08086df0c2e1a0c07641018c2a198433581c681a7034c51740d58bba0de41f1812f01aa034c141400b869a002a07fc0ff27d62be43f38b0081ff47ac5c68c1716e903ee4f789f513ee12344f340f5869e1d0c8eb904e81e732dc1a7808501df06dc00640ed859209d2049c03f012503860c58d43094e0d7c0ce876f26c502fe1e5843b226603641bb8452816f0db413040b1a25e06042a140af81a202bc835827920f502be178827d20e1029600386190d05025629c9132811f0f3432f8c5e8117014405b80d080b7016c1c58aac80b727dc9c583b3032101360da86e701a205ac0268fd51d120844821404d857203b42548fdf04223a4a017cd83074205d43c9818b02b605140ee8751092e1c4a00ac007005e0b240168409002900be73781ab0e16003415982c91cca10140d640158316060489792c301c206ca009c0bd011d001e14582c9000e004c16980d1005a00bc02286ff0cce198433186f3009e04d4026805b0826022c63a80850029022e1a789810571016e00982c905a6001c016802f008a198c379804f009a1bfc09a866101a2509c0788d830a4a0052027c0af00d6511406b404d859200bc009800701a2014405b804d04663a62026c28b005e0144066807e808b0b4c946802c805f001c164801305a600b431d867f081206fc045801f005e03f4373896303fe02fa017c0070592004c169802d0cfe18ec0458495043206ec00f81bf08121014068828b0316121402681a503d211a437386ff27ee01140ff804f00360d3c02382b902d646047f682f108e600ba026c2c900260334145804d00ab0d34058404d8592001c00982d3005a19fc31d808b092a1024202804d03d24fdc027c01f037e062c37380f70d2e011445b93f503065172026c2c9019a001c00982d3005a19fc3b8863b0116125400f81bf080a0a2c0c5834f0dce03dc34b88b706e204042724015802a012c006823d06ba000c2548e6a805f410c82280952099001e02a800710ce056402681a1079a331c1b2836f007a4c1404480fd005e03440f492bd069a10148f08d632642382478989590dde12b40b4404d81f60222003c2c9000e0144982855b00aa219c06680d1005e004c026925500b60b9425580a50aae429a026c0070112004c01792bd11ae196c982855b00aa219c068828b00a2013c04282c7168e036c1178b1101de0824026404f83d2001c04492bd0516004c01788d70cb6101c02a886701a2258c00f86750e9601442028557009e08947a340a58ea604ba010c2af00a1001e95e800702260222003c089051600bc02a801311ae029400382c722821adc06b8020800f0294009802f11ae450401080d70d6e004c01788d70cb60154433850d090a021400340a5802600bc46b850d00aa12148ab92970356196c68f8085058e001e5a3800680ab00bc009818b014a022402a80f3034a044c1fe80f5035605d4204865b010245044d080210b2e166437f86fb094e52cc94b81e905de070418491d681eb02240d280f481e70224079815901eb0f4407a81a101f710248a040f58112102445940f38592029437f8013014a0154982855b005e022446b865b058202140ea805080ab02949828089005e004c16483f700aa1bec37f81e90dde235c1a6834f080a101c042865b116602048a083cb22261cfc154822b27ea067c0a0805101b603f494b801301a203ae10e83910aae091402790ae80ab0b040524007800e2c4455c805504d2082480840a58072022432d88b30123101c17d404da02212a480c402f82420222009c02f08ae004c0178407011610ac339804c8117062c00f847d0aed0136017828b009201349fc834f069a127c2028407002607a439f84090242062c0458daf1a8604fc337842f0ea206ac1e686250691022e017828b009201349fc834d069e0b3c054849f080a101c00981e90e7e102424981bf0cde10bc045801d09ca0c740ac85ef0692114c1b880e7013d022e9fc834f0152127c00d87510116086c18e408b869a03fc07d86370689004e048802f01e603ac045804d024203d41638405080e125425281c5043202943378673085e07a49fc80a90e7e0d341a783cb0692004c1a293f50742477415441158566)))) (q (q (ReplayFast.packedGroup 6 0x340dc81ad070e1e242ae8aa0800f03f40018009000e022410180270812196c048400780060ee4004801b034a03a40ba82d3000e044c00a92b9081200b421681e7080e028c3828025038a05ec25181b303ba0d340e1800c802b006c0038113000619fc34086f30dce06ec012845708120052012c597044d005600d81a501fa05d4169817b0946150488280e10031001e164800307720024003801b01fa0b4c00a86f30dce029c0228663009d005600180cd05a6045c01694072286003450080251421001e00d81a500060ee400480fd01d205d400386190c3e021401380150d0606d41a6834f1b060b240d94015800e1e4c0d284e102f6000c1698113002a1b9c22b854100d64414a0640278036012404481130f260694270817b01fa1504204835f1c41006e00183b903d203f40288027000e187c00d80a5004e101401780cd01f600342ab8325020500be066800d0aae045200dc2d300060ee407e81e90012014401380850036005416483570059006e0288003077207a407e801b004f009c4ee83251401009ea038a01182e283a00dc0fd260a156c101805100060ee400480d105a6001c30c861f06c6036c00d94070426081409c800d1f3e3e4c7d58f0b056608f41a6834f065244bc255815f005e42a200dc0fd0406022406882d30592344c22c865b00b22ad455c84ab2022082482a400981ee0b24004401985a60d340574009800600f495a81e901d20b4c37d86ef0032035c00481dd069e02bc00d874323ae425483e81671e79006e2028057086e04a48c840098006006437786ff007a011c036806f113200242028cb7069e4cec025400980da00f4377800300de1bec16980490772021407484a70dfe07a400d8051085a4d8c01380090e9608dc029800d1412283c1218d868037000c0378049077202140f4801b0aae399202dc0cd27f20462023c00307720b4c37d8019010a035c37786ff007a00b402f854100a2036c01e8003001e0b4c016865b0112101402f81e907720344075801b819a046200cc2d30dde1bfc074803d03d2000c1dc8175010a125400d8019005a0224202923505a602ec057401980361bfc24a80030dde00f4074817500da01bc44c8019137e000402583cb02860c5a00cc01b0dfe006424a8003077202140748175080a10b4203842f03ce08642518713269e02ec0d7401b85a603f437f80b9092a000c1dc808501d2062494b803d256a07a400d92b1005a011c202840700ea10ec89993ed068a06ba023c0e902ea26fc2718434807b03f407482d304061bec16486ff005a092403491f3094d00ee7ec8ee50156420a011c34d079a0d22001c003007a0b2401d80230006033407e81e9008e272c53a8a2f14e60efc1fa85b70f1a05c407e815905a6061c57d8051080a155c2eb92f900ce38ac47e84671de243840f18e2709aa0c42023c00301fa03340ac81e9007614fc02389db138a270413689d911a60e2c4e9845f15f60142023c003019a14fc07e802302b207a401d807302ee0e241ef885d10be201c8c68047030e2bec0288557096632ac0b68a1106aa2ab4098813b020a043c2e5840f080a078c5328a530e3e0ccc03384dd079a0d6c233808f101a042a023c389019a14fc1ef885b11f20ab402d403b8006033407e82c903d2017429f803b138228444fd8a0f055a011c504405d83d2272c53a8a2f14e60fd4023c3bf05a6061c02380510aae175c4cf92f90ea619dc47e88ff005a078c892841f0695011e15388fd008d00ee00180fd019a07a401d89db138a09b44ec832b01a100ee066853f055a0e241ef885b11f200ec02dcaa1008e28da01dc0cd0a7e0e241ef885b11f221740f4803b00a20a9c5568a3d008f372c068403b8006033429f802307120f7c42e880705a603f416481e902ee155c2598355155a24fc2db840f21e2101452980a106660414033822d08ce416483b810725fa2032011c0cd00020b240118089000603f401d804700a2022c119807f29423a62023c003008e473c1a68012808f000c8c0805b008e4a3c1834047808e0cfa02dc34d069e0f3435d80478ede4a3201dc0230112000c0ac817705a600b4023804b0076473a025c08905a60d340d18215010607dc746403b9e724ea408e803a808f0b4c044802d01fa0144119807f1d3e0344884826b1d5a12b472240238112000c07e82c900460144045823300fe0f9c74c402380060224169814f02a20d340cc801300f620b4001815901120b240a8834d05a604240bb8199002601ec29b89bf119607f40a481e90046010c03381bd22c61c1443682ab031e0b82021c15902f60ad2011c2d3011201ec0f4800301fa2d248f080f1010e50cc2e0800900b9004e16986e7251e02ba001c0d1051603340f4800314222ab451f89f714ea0d54316400380c20a2c0f480cd01a2000c097802300b6072c2ed826707164a6a001c28b0356000c00980e705a6011c05e86b71a3e0b2420380431e8e012c070807c80970b4c1a68f34800703340018a110006033403081b08007012c00180618516034403089e721b628ba030c28b01a201849f589e10eb60f8a030d0db0726216c3b581e91479012e066828b01a20d540f489f701aa29d2023cb47058e3cba001c28b019a039c06882d303d2000c36086ef008e008c09740479e5e4fac932835480070b241458013019a) (q (ReplayFast.packedGroup 6 0x1c4420286ff03d20014066808507560c248aa804d0231002e37386ff000e000c1e88159000219fc06682a103320e3c1de87750041002637986ff000a0314077400780060f4406080071ec6004a003c6e71b16000a000c005000606ac1e880010c764a3430f86670dfe032400182c9000200140d583d1000e066406f800900a2198c3338023055d002631d86f3039e15143318024800f4c548a980690181000616482d3000a06ac00183d1011200b48a18001061a0664337836b0095000600281ab00060f441698089059200b40038275000207a406091cf029e14dc021834d05b210da003c3e704d60302002c00901a2001c002823901120b4c1d483a100160b2413a9153068604f40ef824700a1002e00380050112002a004c007000a0224004800b8592003c16981ec80130014044800705a60b2413a915303a60bd2002c005002a00241a783a100060d341e58175059e49cc00380cd002d0016004834d069e0b3c1d08003000a0b0400a800701fa03a4005843b2266114c00c85ee80170054004834f0742000c00282c1000e03f421586ff0df61bbc042800b252e00fc1a2947b0c8a052a005c003000a0054004834f0742002c07e834d055603a406881e5196e077407282290b3a027c065828f015227743838a00801703a415e4009802a012400280fd002a002400586ef0226000c1e5801b003a0dac908853506f6097444c401d81fa0054004800b000e044c00d811f030a000c00282c105a602141ee82850526023410a86fb034a05d41438111025a11b42a180ab1b7a0cd200dc0fd002a00240058113000a1bfc377842b085a069400183cb01d205d429b853d00ee006c196801d0482120432281ae803b0014001817501d203f400480150016069421682d30dde14dc29e807700360a3c37f811301a206142e082e31e6d006e1e5833b05520dec8a585a08017000c1e5912f0016033c01488990645002e8978003079603341b592110cde0b2a004c01525860014005800901fa03a4001820300c648f41b488a6801700540748365057a002600a92c3000600141608007019a07a437f808527f2019c00682f3141d001600a800701fa03a40ba80d100060b4c00d802703d20014961800b034a044c004836506ea0eb491e806708f2007415180cb1e4a45fc8f9914b10460b5c0f285a1042a11b406384d5026605cc2ee8197026e204452e867914c5007607e80cd0dce097a004c0e9000a002c00a842b022606949618003004e006c00380fd02ea007491e800906ee0dfc114822b013a038c0bc8537052602ca004c00701fa034400180cd248e34448bf91f30d821b8c0f2874701e60aec004401d81fa000c1b48301030a0a5c16f4005800603a400a80270036001c07e817501a203341e5802f034a044c0028537003a0da41b683a1074a06242d08249012e0a9400886c10dc6075c0798008803b00f4002832d0006005400d8027005e14dc00e80e90856044c0d283cb03d2001c0ba809d0f2606ec340840b27ee06ba002c01d0006005400d8027005e044c0d283cb01d207a407e836703f64c2c91e8005011a15cc23680f500f20f7200ec03d002a000c00d8027005e10ac0748113034a0f2c0038175231614d43b3832f008a007404e8095030a025c08f80110cb5007607e80e900060db41bf923d054a023437183130039011608981a501fa03a40ba800305a6038c8a5825d053a069c0dd86410e0900f600180150036009c0178113079603f401e918b0a6a48441bb837b04ba0a7a01ec003002a006c013802f034a0f2c00380e902ea0cec1b5850b06f614dc2458976805f44bc89991830a15009e00d801500060334036842f00de10b4056800b079604941b5401b802a001c0ba8003019a0d341a783cb07420b3c939801b002f005c036842f085a056c241802680370d341a782cf0742000c1e5800701d2006c0ee8943052232dc0a282fd06820076015800c8037000c07e8007002a0d341a783a10036044c1e591f3003a08a40a2829f0b320c9c19480b0803b03f400a8003000e0d341a783a10036260c01f80c280370f2c05f80e9019e45b40ab920f064e0a7c00e818d0446030a00cd20f255d002e02880fd019a002a00ac01500a2001c07e800305a60064164802f005a0f2c37f86f30dce00f4022817d003607cc03893a3276e03ca022c03f081a08c200dc00301fa001c00a82c9005e0f2c1698019005a1bfc373803d0de605f402282dd023e45fc049801a808b000c02b8123023608a400284a101e500f6067916d00ca483c16e4019859203f4101801501d2000c01783cb00321bfc37382a50ef20da491e401981fa005401793050ab6080c0038003019a0b4c46b865b0102005c00c86d30dae1bbc2418471004f03dc013402f819a0152013c0e902ea121c0f0401981fa4c142ad8203000e000c06687790032444c44c82c10796121c19c815d15fa006e65b834e802b0b4c089801b002a00b200dc113034a03f4074817500061bfc33f86810de61b9c0dd80250b421504035806504b6098a00ac2d301fa044c0f481a5000e034400180cd040625b457d803915fa0aec0e68081228218542a283bd0e960f2c00a8705071a0aac006806708f2006c1f193d114e5006e11081a510b6217487089a92686116c55640158006001c06880cd0d821bbc173815d0013) (ReplayFast.packedGroup 4 0x272007d30502b2000c01c83f280130424164800307a205dc0f480070002001416992b9005a10b40428009018a002c8e7815101ba00341a787cd001e008c29a801305121bec00a829b072a1cbc2448066802b07640958c59193a059465c4013800e0b4c0b0800b059e0014062802d00060f440ac8177013602541b680a906820a6c01586f70aba2d3a007c00105a6001c016842d02a2000c8e780dd069e1f3400280c5051e0ca430191e103b200d42d3400da39e03740a882d3005a05dc1428293079207ac0f7828f053a06a4382400b800a031400382d3010a00b41a692c327f20a6c773846d23160c82004c00705a60b240428001005a4ae40ac81770006101c0f384090146009425180e1069a4b0c9fc80ef05560344066810d13fd001e0008457000a06ac00086810cfe06ec00280d100060b4c0bb80070dfe1b9c3798009069a0d3c87a808523ba003401884ed0952002c0078efb047a3b52007c23f04764022005c27300b100261648005000e000c06f800f0026002c37986ff02ee25cc132800880274e84049400f8006001c005829519ee1bcc37386ff07a205640bb80010d0219fc0c5930d0332007c120836703c2003c24a8098801f0004340867f0de61b9c001800700160a54986801f19ee06640bb83d104820d9c3b3805105a6))) (q (ReplayFast.packedGroup 3 0x5640f480070002001406682d30012014400780c500260d343ba800b008200dc68989750aae00ec8b74013801e002408482c900060f440008015033205340a38017231644bc8c1843b06b2004c30f8153081a139200ac00307a20062007c0090592000c1e881e9001e005400cc0c101be005c897913306d5005616480010006053400b912f0029005e00382d3227a00b200ac14d07a2462c8c1843b06b210240a9400f8002101c028800705a60d34007828d132a00b40ed92c3080a016a007c003000203343ba834d00a20f4400380c1055e493c20282d88013002400780392281004e1e8815902ee0aa444c836906fe) (q (ReplayFast.packedGroup 2 0x2e001800904460b0408482c907a207a40038001000a0b4c005802d01b24524216800f01f202641a78319001a0802007c00304460b041e8815902ee1b8c17686a7054a344409383c88017000c11182c107a205640bb80051c56458400b9151010203648a48265016e00449af93b505d90026164800307a2) (ReplayFast.packedGroup 1 0x28b000a06ac0ac8177000e000400182c900120b040058d770d6e02642a385250dae25ac01980b50c4a101c25180250029)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37754 : (runProg 6 (evenMask 217) (s37754,get4 s37754 0) p37754).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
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
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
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
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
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
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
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
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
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
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h28 h60 h64 h72 h76 h80 h84 h98 h103 h120 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s37754 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3434,Z7547,(R u1 Z3 1)⟩,⟨(R Z986 u84 84),(R (R (R Z4788 u8 8) u72 72) u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5653,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6636,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3699,(R Z7712 u28 28),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1170,(R (R Z4866 u8 8) u72 72),Z1170,Z1170⟩,⟨(R u109 Z1917 109),Z6006,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2666 120),Z6821,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u65 Z452 65),Z3884,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1353,(R Z5207 u84 84),Z1353,Z1353⟩,⟨(R u98 Z2177 98),Z6184,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u120 Z2885 120),Z7045,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4391 u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1498 93),(R Z5389 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2302 45),Z6440,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u60 Z3066 60),Z7308,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3495,(R Z7581 u28 28),(R u65 Z31 65)⟩,⟨(R u29 Z1057 29),(R (R Z4806 u8 8) u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1770,Z5718,Z1770,Z1770⟩,⟨(R u113 Z2514 113),Z6682,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z247,Z3758,Z7776,Z247⟩,⟨Z1196,(R (R Z4888 u8 8) u72 72),Z1196,Z1196⟩,⟨(R u98 Z1967 98),Z6048,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R Z2757 u56 56),Z6857,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z503,(R (R Z4007 u8 8) u72 72),Z503,Z503⟩,⟨Z1388,Z5249,Z1388,Z1388⟩,⟨Z2214,Z6248,Z2214,Z2214⟩,⟨(R u60 Z2947 60),Z7093,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z776,Z4519,Z776,Z776⟩,⟨(R u93 Z1532 93),Z5431,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2328 109),Z6480,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 Z3195 128),(R Z7348 u28 28),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3550,Z7625,(R u65 Z69 65)⟩,⟨Z1112,(R (R Z4826 u8 8) u72 72),Z1112,Z1112⟩,⟨Z1824,Z5800,Z1824,Z1824⟩,⟨(R u113 (R u98 Z2554 98) 113),(R Z6737 u28 28),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3800,Z7820,(R Z295 u72 72)⟩,⟨(R u120 Z1231 120),Z5089,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2035,Z6084,Z2035,Z2035⟩,⟨Z2787,Z6910,Z2787,Z2787⟩⟩,⟨⟨Z528,(R (R Z4031 u8 8) u72 72),Z528,Z528⟩,⟨Z1411,(R Z5313 u84 84),Z1411,Z1411⟩,⟨Z2237,Z6368,Z2237,Z2237⟩,⟨(R Z2994 u124 124),Z7137,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4752 u8 8) u72 72) u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1569 29),Z5474,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2361 109),(R Z6520 u28 28),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u128 (R u120 Z3304 120) 128),Z7496,(R u128 (R u120 Z3304 120) 128),(R u128 (R u120 Z3304 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3618,Z7667,(R u65 Z117 65)⟩,⟨Z1142,(R (R Z4844 u8 8) u72 72),Z1142,Z1142⟩,⟨Z1853,Z5966,Z1853,Z1853⟩,⟨(R u113 Z2602 113),Z6797,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3860,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1327,Z5147,Z1327,Z1327⟩,⟨(R u109 Z2121 109),Z6136,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2867 120),Z6975,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u12 Z567 12),Z4206,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1477 29),(R Z5345 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u12 Z2260 12),Z6404,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3025,Z7206,Z3025,Z3025⟩⟩,⟨⟨Z936,(R (R Z4770 u8 8) u72 72),Z936,Z936⟩,⟨(R (R Z1630 u16 16) u64 64),Z5550,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2409 109),Z6592,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3337,(R Z7519 u28 28),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3454,Z7557,(R u1 Z8 1)⟩,⟨Z993,(R (R (R Z4792 u8 8) u72 72) u84 84),Z993,Z993⟩,⟨(R u98 Z1751 98),(R Z5664 u103 103),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6648,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3708,(R Z7716 u28 28),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1177,(R (R Z4870 u8 8) u72 72),Z1177,Z1177⟩,⟨Z1940,Z6014,Z1940,Z1940⟩,⟨(R u49 Z2694 49),(R Z6830 u28 28),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u12 Z462 12),(R (R Z3979 u8 8) u72 72),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1357,Z5215,Z1357,Z1357⟩,⟨(R u98 Z2182 98),(R Z6192 u28 28),(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R u49 Z2895 49),Z7061,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z711 80),Z4422,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1503 29),(R Z5402 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2315 109),(R Z6452 u28 28),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3105,Z7314,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3501,(R Z7585 u28 28),(R u1 Z37 1)⟩,⟨(R u93 Z1082 93),(R (R Z4812 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1791,(R Z5725 u103 103),Z1791,Z1791⟩,⟨Z2522,Z6692,Z2522,Z2522⟩⟩,⟨⟨(R Z268 u8 8),Z3763,Z7782,(R Z268 u8 8)⟩,⟨Z1200,(R (R Z4896 u8 8) u72 72),Z1200,Z1200⟩,⟨Z1983,Z6056,Z1983,Z1983⟩,⟨Z2768,Z6863,Z2768,Z2768⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4014 u8 8) u72 72),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1395,(R Z5269 u103 103),Z1395,Z1395⟩,⟨Z2220,Z6262,Z2220,Z2220⟩,⟨(R u60 Z2959 60),Z7100,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u80 Z819 80),Z4555,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1536 93),Z5445,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2332 45),Z6488,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3232 u64 64),Z7370,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3566,(R Z7637 u28 28),(R u1 Z89 1)⟩,⟨Z1117,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1117,Z1117⟩,⟨Z1828,Z5816,Z1828,Z1828⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6752,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3818,Z7834,(R Z299 u72 72)⟩,⟨Z1254,(R Z5107 u103 103),Z1254,Z1254⟩,⟨(R (R Z2053 u8 8) u56 56),Z6092,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z2805,Z6926,Z2805,Z2805⟩⟩,⟨⟨Z551,(R (R Z4047 u8 8) u72 72),Z551,Z551⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5317 u84 84),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2241,Z6376,Z2241,Z2241⟩,⟨(R Z2998 u124 124),Z7146,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z894,(R (R Z4756 u8 8) u72 72),Z894,Z894⟩,⟨(R u93 Z1583 93),(R Z5486 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2365 109),(R Z6528 u28 28),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u128 (R Z3313 u124 124) 128),Z7503,(R u128 (R Z3313 u124 124) 128),(R u128 (R Z3313 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3644,Z7680,(R u65 Z127 65)⟩,⟨Z1146,(R (R Z4850 u8 8) u72 72),Z1146,Z1146⟩,⟨(R u98 Z1857 98),Z5978,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u113 Z2612 113),Z6801,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3866,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1335,Z5164,Z1335,Z1335⟩,⟨Z2152,Z6144,Z2152,Z2152⟩,⟨(R u120 Z2872 120),(R Z6987 u28 28),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4247,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1486 93),(R Z5353 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2270,Z6416,Z2270,Z2270⟩,⟨Z3042,Z7231,Z3042,Z3042⟩⟩,⟨⟨Z957,(R (R Z4774 u8 8) u72 72),Z957,Z957⟩,⟨(R u128 Z1639 128),Z5558,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u109 Z2421 109),Z6606,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3353,Z7533,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3462,Z7569,(R u65 Z20 65)⟩,⟨Z1001,(R (R (R Z4798 u8 8) u72 72) u84 84),Z1001,Z1001⟩,⟨(R u98 Z1755 98),Z5678,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u49 Z2497 49),Z6660,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3718,(R Z7721 u28 28),(R u1 Z207 1)⟩,⟨Z1181,(R (R (R Z4876 u8 8) u72 72) u103 103),Z1181,Z1181⟩,⟨Z1954,Z6022,Z1954,Z1954⟩,⟨(R u113 Z2719 113),(R Z6834 u28 28),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z3990 u8 8) u72 72),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1376,Z5225,Z1376,Z1376⟩,⟨Z2198,Z6210,Z2198,Z2198⟩,⟨(R u113 Z2921 113),Z7083,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z745 u16 16),Z4442,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1507 29),Z5419,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2319 109),Z6464,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7321 u28 28),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3527,Z7605,(R u1 Z43 1)⟩,⟨Z1095,(R (R Z4816 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1811,Z5742,Z1811,Z1811⟩,⟨(R u49 Z2527 49),Z6714,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z281,Z3769,Z7799,Z281⟩,⟨Z1206,Z5060,Z1206,Z1206⟩,⟨Z1993,Z6068,Z1993,Z1993⟩,⟨(R u120 Z2773 120),Z6867,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z512,(R (R (R Z4019 u8 8) u72 72) u103 103),Z512,Z512⟩,⟨Z1402,Z5278,Z1402,Z1402⟩,⟨Z2224,Z6278,Z2224,Z2224⟩,⟨Z2978,Z7112,Z2978,Z2978⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4618,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1555 29),Z5452,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2336 45),(R Z6504 u28 28),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u128 Z3242 128),Z7383,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3589,Z7652,(R u1 Z99 1)⟩,⟨Z1127,(R (R Z4836 u8 8) u72 72),Z1127,Z1127⟩,⟨Z1838,Z5841,Z1838,Z1838⟩,⟨(R u49 Z2578 49),Z6759,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z318,Z3824,Z318,Z318⟩,⟨(R u93 Z1286 93),Z5118,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u120 Z2070 120),Z6108,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2815 120),Z6951,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z557,Z4146,Z557,Z557⟩,⟨(R u29 Z1468 29),(R Z5321 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2248 60),Z6384,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3003 60),Z7156,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z908,(R (R (R Z4760 u8 8) u72 72) u103 103),Z908,Z908⟩,⟨(R u93 Z1593 93),Z5523,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2385 45),Z6576,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3320,Z7509,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z139,Z3665,(R Z7701 u28 28),Z139⟩,⟨Z1155,(R (R Z4854 u8 8) u72 72),Z1155,Z1155⟩,⟨Z1862,(R Z5986 u28 28),Z1862,Z1862⟩,⟨(R u113 Z2616 113),(R Z6807 u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3875,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1343,Z5176,Z1343,Z1343⟩,⟨(R Z2160 u34 34),Z6152,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R u120 Z2876 120),Z7009,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4311 u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1490 93),(R Z5362 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6424,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R Z3046 u124 124),(R Z7242 u28 28),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z962,(R (R Z4778 u8 8) u72 72),Z962,Z962⟩,⟨(R u80 Z1644 80),Z5571,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2457 u16 16),Z6614,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3373,Z7537,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3467,Z7574,(R u65 Z25 65)⟩,⟨(R Z1014 u28 28),(R (R Z4802 u8 8) u72 72),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z5686 u103 103),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u113 Z2508 113),Z6676,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3733,Z7769,(R u65 Z232 65)⟩,⟨Z1190,(R (R (R Z4882 u8 8) u72 72) u103 103),Z1190,Z1190⟩,⟨(R u98 Z1961 98),Z6036,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨Z2734,Z6849,Z2734,Z2734⟩⟩,⟨⟨Z491,(R (R Z3999 u8 8) u72 72),Z491,Z491⟩,⟨(R Z1382 u28 28),Z5238,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2210,Z6240,Z2210,Z2210⟩,⟨(R u113 Z2934 113),Z7088,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z755 80),Z4462,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1527 93),Z5424,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2323 109),Z6472,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3180 u64 64),(R Z7344 u28 28),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3542,Z7613,(R u98 (R u65 Z65 65) 98)⟩,⟨Z1105,(R (R Z4820 u8 8) u72 72),Z1105,Z1105⟩,⟨(R Z1815 u97 97),(R Z5767 u103 103),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2550 113),Z6725,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z291,Z3793,Z7805,Z291⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5078 u84 84),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2001,Z6076,Z2001,Z2001⟩,⟨Z2777,Z6872,Z2777,Z2777⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4026 u8 8) u72 72),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1407,(R Z5290 u103 103),Z1407,Z1407⟩,⟨Z2232,Z6356,Z2232,Z2232⟩,⟨Z2990,(R Z7122 u28 28),Z2990,Z2990⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4647 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1565 29),Z5464,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2356 109),(R Z6512 u28 28),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u128 Z3294 128),Z7492,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3613,Z7660,(R u1 Z103 1)⟩,⟨Z1134,(R (R Z4840 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u98 Z1848 98),Z5956,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u49 Z2588 49),Z6773,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z323 u8 8),Z3854,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1299 93),Z5129,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2107,Z6120,Z2107,Z2107⟩,⟨(R u120 Z2822 120),Z6964,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R Z561 u76 76),Z4167,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1473 29),(R (R Z5332 u84 84) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2254 60),Z6392,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3012,(R Z7177 u28 28),Z3012,Z3012⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4766 u8 8) u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1606,(R Z5534 u103 103),Z1606,Z1606⟩,⟨(R u45 Z2395 45),Z6584,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3328,(R Z7515 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3684,(R Z7706 u28 28),(R u12 Z156 12)⟩,⟨Z1164,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1164,Z1164⟩,⟨(R u45 Z1873 45),Z5998,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u60 Z2642 60),Z6813,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R u65 Z440 65),Z3880,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1347,(R Z5197 u84 84),Z1347,Z1347⟩,⟨(R u98 Z2170 98),Z6162,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R u128 (R u120 Z2880 120) 128),Z7022,(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4319,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1494 93),(R Z5376 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2297 45),Z6432,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3050 u124 124),Z7273,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z982,(R (R (R Z4784 u8 8) u72 72) u84 84),Z982,Z982⟩,⟨(R u128 Z1650 128),Z5619,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6624,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3385,Z7542,Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3436,Z7548,(R u1 Z4 1)⟩,⟨Z988,(R (R (R Z4789 u8 8) u72 72) u84 84),Z988,Z988⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5654,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u128 Z2478 128),Z6638,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3703,(R Z7713 u28 28),(R (R Z189 u72 72) u76 76)⟩,⟨Z1172,(R (R Z4867 u8 8) u72 72),Z1172,Z1172⟩,⟨(R (R Z1920 u97 97) u103 103),Z6008,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6822,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z455,Z3885,Z455,Z455⟩,⟨Z1354,Z5209,Z1354,Z1354⟩,⟨Z2178,Z6186,Z2178,Z2178⟩,⟨(R u128 (R u120 Z2886 120) 128),Z7054,(R u128 (R u120 Z2886 120) 128),(R u128 (R u120 Z2886 120) 128)⟩⟩,⟨⟨(R u80 Z708 80),Z4395,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1499 93),(R (R Z5391 u84 84) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2312 45),Z6442,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),(R Z7309 u28 28),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3496,(R Z7582 u28 28),(R (R u65 Z34 65) u97 97)⟩,⟨(R u93 Z1070 93),(R (R Z4807 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1787,Z5719,Z1787,Z1787⟩,⟨(R u113 Z2515 113),Z6683,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z255,Z3759,Z7777,Z255⟩,⟨Z1197,(R (R Z4889 u8 8) u72 72),Z1197,Z1197⟩,⟨(R u98 Z1968 98),Z6050,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u120 Z2762 120),Z6858,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z504,(R (R Z4009 u8 8) u72 72),Z504,Z504⟩,⟨Z1391,(R Z5250 u103 103),Z1391,Z1391⟩,⟨Z2217,(R Z6250 u28 28),Z2217,Z2217⟩,⟨Z2953,Z7095,Z2953,Z2953⟩⟩,⟨⟨(R u80 Z806 80),Z4546,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1533 93),Z5434,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2329,Z6482,Z2329,Z2329⟩,⟨Z3209,(R Z7350 u28 28),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3559,(R Z7634 u28 28),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1113,(R (R Z4827 u8 8) u72 72),Z1113,Z1113⟩,⟨Z1825,Z5801,Z1825,Z1825⟩,⟨(R u113 Z2555 113),Z6740,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3810,Z7823,(R Z296 u72 72)⟩,⟨(R u120 Z1236 120),Z5093,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2041,Z6086,Z2041,Z2041⟩,⟨Z2801,Z6919,Z2801,Z2801⟩⟩,⟨⟨Z531,(R (R Z4042 u8 8) u72 72),Z531,Z531⟩,⟨Z1412,(R Z5314 u84 84),Z1412,Z1412⟩,⟨Z2238,Z6370,Z2238,Z2238⟩,⟨(R Z2995 u124 124),Z7138,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4753 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1580 93),Z5479,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2362 109),(R Z6522 u28 28),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u128 (R u120 Z3305 120) 128),Z7498,(R u128 (R u120 Z3305 120) 128),(R u128 (R u120 Z3305 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3619,Z7668,(R u65 Z118 65)⟩,⟨Z1143,(R (R Z4847 u8 8) u72 72),Z1143,Z1143⟩,⟨Z1854,Z5968,Z1854,Z1854⟩,⟨(R u113 Z2603 113),Z6798,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3861,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1329 u28 28),Z5158,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u109 Z2122 109),Z6138,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u128 (R u120 Z2868 120) 128),Z6978,(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨(R u12 Z569 12),Z4218,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1483 29),(R Z5347 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u60 (R u12 Z2261 12) 60),(R Z6406 u28 28),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z3037,Z7207,Z3037,Z3037⟩⟩,⟨⟨Z941,(R (R Z4771 u8 8) u72 72),Z941,Z941⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5551 u103 103),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2411 109),Z6594,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3339,(R Z7520 u28 28),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3456,Z7559,(R u1 Z11 1)⟩,⟨Z995,(R (R (R Z4793 u8 8) u72 72) u84 84),Z995,Z995⟩,⟨(R u98 Z1752 98),Z5666,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u49 Z2490 49),Z6654,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3710,(R Z7718 u28 28),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1178,(R (R Z4871 u8 8) u72 72),Z1178,Z1178⟩,⟨(R Z1945 u34 34),Z6016,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u113 Z2708 113),(R Z6831 u28 28),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z465,(R (R Z3982 u8 8) u72 72),Z465,Z465⟩,⟨Z1358,Z5216,Z1358,Z1358⟩,⟨Z2185,Z6198,Z2185,Z2185⟩,⟨(R u49 Z2902 49),Z7062,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u80 Z712 80),Z4426,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1504 29),(R Z5407 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2316 109),Z6458,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7316,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3505,(R Z7586 u28 28),(R u1 Z38 1)⟩,⟨(R u93 Z1083 93),(R (R Z4813 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1799,(R Z5730 u103 103),Z1799,Z1799⟩,⟨(R u49 Z2523 49),Z6694,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3764,Z7789,(R Z269 u8 8)⟩,⟨Z1201,(R (R Z4897 u8 8) u72 72),Z1201,Z1201⟩,⟨Z1984,(R Z6058 u28 28),Z1984,Z1984⟩,⟨Z2770,Z6864,Z2770,Z2770⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4015 u8 8) u72 72),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1396,Z5270,Z1396,Z1396⟩,⟨Z2221,Z6270,Z2221,Z2221⟩,⟨(R u60 Z2962 60),Z7101,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R Z4590 u103 103),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨Z1552,(R Z5446 u103 103),Z1552,Z1552⟩,⟨(R u45 Z2333 45),(R Z6498 u28 28),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3234 u64 64),Z7371,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3572,(R Z7638 u28 28),(R u1 Z90 1)⟩,⟨Z1119,(R (R Z4831 u8 8) u72 72),Z1119,Z1119⟩,⟨Z1835,(R Z5822 u103 103),Z1835,Z1835⟩,⟨Z2575,(R Z6753 u28 28),Z2575,Z2575⟩⟩,⟨⟨Z300,Z3820,Z7835,Z300⟩,⟨(R u29 Z1255 29),Z5108,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2054 u8 8) u56 56),Z6094,(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨Z2807,Z6947,Z2807,Z2807⟩⟩,⟨⟨Z554,Z4138,Z554,Z554⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5318 u84 84),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨Z2242,Z6378,Z2242,Z2242⟩,⟨Z2999,Z7148,Z2999,Z2999⟩⟩,⟨⟨Z904,(R (R Z4757 u8 8) u72 72),Z904,Z904⟩,⟨(R u93 Z1590 93),(R Z5487 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2381,Z6570,Z2381,Z2381⟩,⟨Z3317,Z7504,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3645,(R Z7697 u28 28),(R u65 Z128 65)⟩,⟨Z1147,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1147,Z1147⟩,⟨(R u98 Z1858 98),Z5980,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u113 Z2613 113),Z6802,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3868,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1336,(R Z5165 u103 103),Z1336,Z1336⟩,⟨(R Z2157 u34 34),Z6146,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u120 Z2873 120),(R Z6990 u28 28),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z4254 u84 84),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1487 93),(R Z5354 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2273,Z6418,Z2273,Z2273⟩,⟨Z3043,(R Z7239 u28 28),Z3043,Z3043⟩⟩,⟨⟨Z958,(R (R Z4775 u8 8) u72 72),Z958,Z958⟩,⟨(R u80 Z1640 80),(R Z5559 u103 103),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u109 Z2424 109),Z6608,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3357,Z7534,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3463,Z7570,(R u65 Z21 65)⟩,⟨Z1002,(R (R Z4799 u8 8) u72 72),Z1002,Z1002⟩,⟨(R u98 Z1756 98),Z5679,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u49 Z2505 49),Z6662,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3719,(R Z7725 u28 28),(R u65 Z221 65)⟩,⟨Z1184,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1184,Z1184⟩,⟨(R u98 Z1956 98),Z6024,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u113 Z2720 113),(R Z6835 u28 28),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z3991 u8 8) u72 72),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1378,(R Z5227 u103 103),Z1378,Z1378⟩,⟨Z2199,Z6214,Z2199,Z2199⟩,⟨(R u113 Z2927 113),(R Z7084 u28 28),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z746 u16 16),Z4443,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1508 29),Z5420,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2320 109),Z6466,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7326,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3528,Z7606,(R u65 Z62 65)⟩,⟨Z1099,(R (R Z4817 u8 8) u72 72),Z1099,Z1099⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z5753 u103 103),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u49 Z2529 49),Z6715,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z282,Z3771,Z7800,Z282⟩,⟨Z1212,(R Z5065 u103 103),Z1212,Z1212⟩,⟨Z1995,Z6070,Z1995,Z1995⟩,⟨(R u120 Z2774 120),Z6869,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4022 u8 8) u72 72),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1403,Z5283,Z1403,Z1403⟩,⟨Z2225,Z6350,Z2225,Z2225⟩,⟨Z2979,(R Z7119 u28 28),Z2979,Z2979⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4622 u103 103),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1556 29),Z5455,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2337 45),(R Z6506 u28 28),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3263,Z7390,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3591,Z7653,(R u1 Z100 1)⟩,⟨Z1131,(R (R Z4837 u8 8) u72 72),Z1131,Z1131⟩,⟨(R u98 Z1845 98),Z5874,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u49 Z2579 49),Z6767,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z320,Z3825,Z320,Z320⟩,⟨(R u93 Z1287 93),Z5125,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6114,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u120 Z2817 120),Z6952,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z558,Z4147,Z558,Z558⟩,⟨(R u29 Z1469 29),(R Z5325 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u12 Z2249 12),Z6386,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u60 Z3005 60),Z7158,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z926,(R (R Z4761 u8 8) u72 72),Z926,Z926⟩,⟨(R u93 Z1594 93),(R Z5524 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2386 45),Z6578,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3321,Z7510,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z141,Z3668,(R Z7702 u28 28),Z141⟩,⟨Z1158,(R (R Z4857 u8 8) u72 72),Z1158,Z1158⟩,⟨Z1864,(R Z5988 u28 28),Z1864,Z1864⟩,⟨(R u113 Z2617 113),Z6810,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3876,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1344,Z5192,Z1344,Z1344⟩,⟨(R Z2162 u34 34),Z6154,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u128 (R u120 Z2877 120) 128),Z7011,(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4313,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1491 93),(R (R Z5365 u84 84) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6426,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R Z3047 u124 124),(R Z7244 u28 28),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z979,(R (R Z4779 u8 8) u72 72),Z979,Z979⟩,⟨(R u80 Z1646 80),Z5586,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6616,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3375,Z7539,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3488,Z7575,(R u65 Z26 65)⟩,⟨Z1042,(R (R Z4803 u8 8) u72 72),Z1042,Z1042⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5707,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u113 Z2510 113),Z6678,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3735,Z7770,(R u65 Z233 65)⟩,⟨Z1192,(R (R Z4883 u8 8) u72 72),Z1192,Z1192⟩,⟨(R u98 Z1962 98),Z6038,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2743,Z6850,Z2743,Z2743⟩⟩,⟨⟨Z492,(R (R Z4002 u8 8) u72 72),Z492,Z492⟩,⟨(R Z1383 u28 28),(R Z5239 u103 103),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2211,Z6242,Z2211,Z2211⟩,⟨(R u113 Z2939 113),Z7089,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 Z756 80),Z4466,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1528 93),Z5425,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2324 109),Z6474,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3181 u64 64),(R Z7345 u28 28),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3545,Z7614,(R u65 Z66 65)⟩,⟨Z1107,(R (R Z4821 u8 8) u72 72),Z1107,Z1107⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z5789 u103 103),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6726,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨Z292,Z3794,Z7806,Z292⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5086 u84 84),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2030,Z6078,Z2030,Z2030⟩,⟨Z2779,Z6875,Z2779,Z2779⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4027 u8 8) u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1408,(R Z5291 u103 103),Z1408,Z1408⟩,⟨Z2233,(R Z6358 u28 28),Z2233,Z2233⟩,⟨Z2991,(R Z7124 u28 28),Z2991,Z2991⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4666,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1566 29),(R Z5465 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2357 109),(R Z6514 u28 28),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u128 (R u120 Z3298 120) 128),Z7493,(R u128 (R u120 Z3298 120) 128),(R u128 (R u120 Z3298 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3614,Z7661,(R u1 Z104 1)⟩,⟨Z1135,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1135,Z1135⟩,⟨Z1849,Z5958,Z1849,Z1849⟩,⟨(R u49 Z2589 49),Z6774,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z325 u8 8),Z3856,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1304,(R Z5130 u103 103),Z1304,Z1304⟩,⟨(R u109 Z2110 109),Z6122,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2828,(R Z6971 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R Z562 u76 76),Z4183,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1474 29),(R Z5334 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u12 Z2255 12),Z6394,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3015,Z7180,Z3015,Z3015⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4767 u8 8) u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5540,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u45 Z2396 45),Z6586,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3331,(R Z7516 u28 28),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z157,Z3689,(R Z7708 u28 28),Z157⟩,⟨Z1165,(R (R Z4861 u8 8) u72 72),Z1165,Z1165⟩,⟨Z1894,Z6000,Z1894,Z1894⟩,⟨(R u60 Z2648 60),Z6815,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u65 Z441 65),Z3881,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1348,(R Z5198 u84 84),Z1348,Z1348⟩,⟨(R u98 Z2171 98),Z6164,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u128 (R u120 Z2881 120) 128),Z7027,(R u128 (R u120 Z2881 120) 128),(R u128 (R u120 Z2881 120) 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4334,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1495 93),(R Z5377 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2298 45),Z6434,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3054 60),Z7278,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z983 u84 84),(R (R (R Z4785 u8 8) u72 72) u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5623,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u80 Z2468 80),Z6630,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3388,Z7543,Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3451,Z7552,(R u1 Z6 1)⟩,⟨Z990,(R (R (R Z4790 u8 8) u72 72) u84 84),Z990,Z990⟩,⟨(R u98 Z1749 98),(R Z5655 u103 103),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u80 Z2479 80),Z6640,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3706,(R Z7714 u28 28),(R (R Z190 u72 72) u84 84)⟩,⟨Z1174,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1174,Z1174⟩,⟨Z1924,Z6010,Z1924,Z1924⟩,⟨(R u49 Z2682 49),Z6823,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z459,Z3886,Z459,Z459⟩,⟨Z1355,Z5213,Z1355,Z1355⟩,⟨(R u98 Z2179 98),Z6188,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u120 Z2889 120),Z7059,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u80 Z709 80),Z4414,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1501 29),(R (R Z5396 u84 84) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2313 109),Z6444,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),Z7311,(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3498,(R Z7583 u28 28),Z35⟩,⟨(R u93 Z1076 93),(R (R Z4808 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1788,Z5723,Z1788,Z1788⟩,⟨(R u113 Z2519 113),Z6684,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z256,Z3760,Z7778,Z256⟩,⟨Z1198,(R (R Z4892 u8 8) u72 72),Z1198,Z1198⟩,⟨(R u98 Z1969 98),Z6052,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u120 Z2763 120),Z6860,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z505,(R (R Z4010 u8 8) u72 72),Z505,Z505⟩,⟨Z1392,Z5259,Z1392,Z1392⟩,⟨Z2218,Z6258,Z2218,Z2218⟩,⟨(R u60 Z2957 60),(R Z7096 u28 28),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u80 Z807 80),Z4547,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1534 93),Z5441,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2330 45),Z6484,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3211,(R Z7351 u28 28),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3561,(R Z7635 u28 28),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1114,(R (R Z4828 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1826,Z5805,Z1826,Z1826⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6741,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3813,Z7825,(R Z297 u72 72)⟩,⟨(R u120 Z1242 120),Z5103,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R Z2051 u56 56),Z6088,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨Z2802,(R Z6921 u28 28),Z2802,Z2802⟩⟩,⟨⟨Z538,(R (R Z4043 u8 8) u72 72),Z538,Z538⟩,⟨Z1440,(R Z5315 u84 84),Z1440,Z1440⟩,⟨Z2239,Z6372,Z2239,Z2239⟩,⟨(R Z2996 u124 124),Z7143,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4754 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1581 93),Z5480,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2363 109),(R Z6524 u28 28),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u128 Z3306 128),Z7499,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3620,Z7673,(R u65 Z125 65)⟩,⟨Z1144,(R (R Z4848 u8 8) u72 72),Z1144,Z1144⟩,⟨(R u98 Z1855 98),Z5974,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u113 Z2604 113),Z6799,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3863,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1330 u28 28),Z5159,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R Z2133 u97 97),Z6140,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u120 Z2869 120),(R Z6985 u28 28),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u12 Z574 12),Z4219,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1484 93),(R Z5350 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 (R u12 Z2262 12) 60),(R Z6408 u28 28),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨Z3038,Z7211,Z3038,Z3038⟩⟩,⟨⟨Z953,(R (R Z4772 u8 8) u72 72),Z953,Z953⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5552,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2412 109),Z6602,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3351,Z7531,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3458,Z7561,(R u1 Z18 1)⟩,⟨Z996,(R (R (R Z4794 u8 8) u72 72) u84 84),Z996,Z996⟩,⟨(R u98 Z1753 98),Z5671,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u49 Z2491 49),Z6656,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z194,Z3713,(R Z7719 u28 28),Z194⟩,⟨Z1179,(R (R Z4874 u8 8) u72 72),Z1179,Z1179⟩,⟨(R Z1946 u34 34),Z6018,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u113 Z2713 113),(R Z6832 u28 28),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u12 Z470 12),(R (R Z3983 u8 8) u72 72),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1359,Z5220,Z1359,Z1359⟩,⟨Z2189,Z6200,Z2189,Z2189⟩,⟨(R u49 Z2907 49),Z7066,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z722,Z4435,Z722,Z722⟩,⟨(R u29 Z1505 29),(R Z5417 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2317 109),Z6460,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7317,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3506,Z7598,(R u1 Z40 1)⟩,⟨(R u93 Z1088 93),(R (R Z4814 u8 8) u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1800,(R Z5731 u103 103),Z1800,Z1800⟩,⟨(R u49 Z2524 49),Z6696,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3765,Z7797,(R Z270 u8 8)⟩,⟨Z1202,(R (R Z4903 u8 8) u72 72),Z1202,Z1202⟩,⟨Z1987,(R Z6060 u28 28),Z1987,Z1987⟩,⟨(R u120 Z2771 120),Z6865,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z509 u76 76),(R (R (R Z4017 u8 8) u72 72) u103 103),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1400,Z5271,Z1400,Z1400⟩,⟨Z2222,Z6274,Z2222,Z2222⟩,⟨Z2964,(R Z7107 u28 28),Z2964,Z2964⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z4591 u103 103),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨Z1553,Z5447,Z1553,Z1553⟩,⟨(R u45 Z2334 45),(R Z6500 u28 28),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3235 u64 64),Z7375,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3575,(R Z7639 u28 28),(R u1 Z91 1)⟩,⟨Z1122,(R (R Z4832 u8 8) u72 72),Z1122,Z1122⟩,⟨Z1836,(R Z5837 u103 103),Z1836,Z1836⟩,⟨(R u49 Z2576 49),Z6756,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z315,Z3821,Z7844,Z315⟩,⟨Z1278,Z5114,Z1278,Z1278⟩,⟨Z2067,Z6096,Z2067,Z2067⟩,⟨(R Z2809 u56 56),(R Z6948 u28 28),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z555,Z4139,Z555,Z555⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R Z5319 u84 84) u103 103),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨Z2243,Z6380,Z2243,Z2243⟩,⟨(R u60 Z3000 60),Z7153,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨Z906,(R (R Z4758 u8 8) u72 72),Z906,Z906⟩,⟨(R u93 Z1591 93),Z5492,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2383 45),Z6572,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3318,Z7505,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3649,(R Z7698 u28 28),(R u65 Z129 65)⟩,⟨Z1148,(R (R Z4852 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u98 Z1859 98),Z5982,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2614 113),Z6803,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z406,Z3873,Z406,Z406⟩,⟨Z1341,(R Z5170 u103 103),Z1341,Z1341⟩,⟨(R Z2158 u34 34),Z6148,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u128 (R u120 Z2874 120) 128),Z7003,(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R Z4265 u84 84),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1488 93),(R (R Z5355 u84 84) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2279,Z6420,Z2279,Z2279⟩,⟨Z3044,(R Z7240 u28 28),Z3044,Z3044⟩⟩,⟨⟨Z959,(R (R (R Z4776 u8 8) u72 72) u103 103),Z959,Z959⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5564 u103 103),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨Z2435,Z6610,Z2435,Z2435⟩,⟨Z3359,Z7535,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3464,Z7571,(R u65 Z22 65)⟩,⟨Z1005,(R (R Z4800 u8 8) u72 72),Z1005,Z1005⟩,⟨(R u98 (R Z1759 u97 97) 98),(R Z5680 u103 103),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u113 Z2506 113),Z6668,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3722,(R Z7727 u28 28),(R u65 Z226 65)⟩,⟨Z1186,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1186,Z1186⟩,⟨(R u98 Z1957 98),Z6030,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u113 Z2726 113),(R Z6837 u28 28),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z476,(R (R Z3994 u8 8) u72 72),Z476,Z476⟩,⟨Z1380,Z5233,Z1380,Z1380⟩,⟨Z2205,Z6216,Z2205,Z2205⟩,⟨(R u113 Z2928 113),Z7086,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z747 u16 16),Z4446,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1509 29),Z5421,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2321 109),Z6468,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7336,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3536,Z7608,(R u65 Z63 65)⟩,⟨Z1101,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1101,Z1101⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z5762 u103 103),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u49 Z2531 49),(R Z6720 u28 28),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z283,Z3773,Z7801,Z283⟩,⟨(R Z1223 u56 56),(R Z5073 u84 84),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z1996,Z6072,Z1996,Z1996⟩,⟨(R u120 Z2775 120),Z6870,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u12 Z515 12),(R (R Z4023 u8 8) u72 72),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1404,Z5284,Z1404,Z1404⟩,⟨Z2229,Z6352,Z2229,Z2229⟩,⟨Z2982,(R Z7120 u28 28),Z2982,Z2982⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4623 u103 103),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1557 29),(R Z5456 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2338 45),(R Z6508 u28 28),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u128 (R u120 Z3292 120) 128),Z7489,(R u128 (R u120 Z3292 120) 128),(R u128 (R u120 Z3292 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3594,Z7654,(R u1 Z101 1)⟩,⟨Z1132,(R (R Z4838 u8 8) u72 72),Z1132,Z1132⟩,⟨(R u98 Z1846 98),Z5935,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u49 Z2586 49),(R Z6768 u28 28),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3830,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1292 93),Z5126,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2083,Z6116,Z2083,Z2083⟩,⟨(R u120 Z2818 120),Z6955,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4158 u103 103),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1471 29),(R Z5326 u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u60 Z2250 60),Z6388,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3006 60),Z7165,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z927,(R (R Z4762 u8 8) u72 72),Z927,Z927⟩,⟨(R u93 Z1595 93),Z5530,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2393 45),Z6580,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3325,(R Z7513 u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3672,(R Z7703 u28 28),(R u12 Z150 12)⟩,⟨Z1160,(R (R Z4858 u8 8) u72 72),Z1160,Z1160⟩,⟨Z1869,Z5994,Z1869,Z1869⟩,⟨Z2626,Z6811,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z420 1),Z3878,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1345,(R Z5193 u84 84),Z1345,Z1345⟩,⟨(R u98 Z2164 98),Z6156,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u120 Z2878 120),Z7016,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4314,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1492 93),(R Z5372 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6428,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z3048 u124 124),(R Z7245 u28 28),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z980,(R (R Z4782 u8 8) u72 72),Z980,Z980⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5596,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6620,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3382,Z7540,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3489,(R Z7579 u28 28),(R u65 Z28 65)⟩,⟨(R u29 Z1044 29),(R (R Z4804 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u98 (R Z1763 u97 97) 98),(R Z5709 u103 103),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u113 Z2511 113),Z6680,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3737,Z7771,(R u65 Z239 65)⟩,⟨Z1193,(R (R Z4884 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u98 Z1963 98),Z6040,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2752,Z6851,Z2752,Z2752⟩⟩,⟨⟨Z495,(R (R Z4003 u8 8) u72 72),Z495,Z495⟩,⟨(R Z1384 u28 28),Z5245,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2212,Z6244,Z2212,Z2212⟩,⟨Z2942,Z7091,Z2942,Z2942⟩⟩,⟨⟨(R u80 Z757 80),Z4506,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1529 93),Z5429,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2325 109),Z6476,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3182 u64 64),(R Z7346 u28 28),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3546,Z7618,(R u65 Z67 65)⟩,⟨Z1108,(R (R Z4824 u8 8) u72 72),Z1108,Z1108⟩,⟨Z1818,(R Z5794 u103 103),Z1818,Z1818⟩,⟨(R u113 Z2552 113),Z6734,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z293,Z3795,Z7810,Z293⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5087 u84 84),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2031,Z6080,Z2031,Z2031⟩,⟨Z2780,Z6876,Z2780,Z2780⟩⟩,⟨⟨Z524,(R (R Z4029 u8 8) u72 72),Z524,Z524⟩,⟨Z1409,Z5297,Z1409,Z1409⟩,⟨Z2235,(R Z6360 u28 28),Z2235,Z2235⟩,⟨Z2992,(R Z7125 u28 28),Z2992,Z2992⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4670,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1567 29),Z5471,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2359 109),(R Z6516 u28 28),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u128 (R u120 Z3299 120) 128),Z7494,(R u128 (R u120 Z3299 120) 128),(R u128 (R u120 Z3299 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,Z7662,(R u65 Z115 65)⟩,⟨Z1138,(R (R Z4842 u8 8) u72 72),Z1138,Z1138⟩,⟨Z1850,Z5960,Z1850,Z1850⟩,⟨(R u49 Z2590 49),Z6794,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z340,Z3858,Z340,Z340⟩,⟨Z1307,Z5136,Z1307,Z1307⟩,⟨(R u109 Z2115 109),Z6124,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2831,Z6973,Z2831,Z2831⟩⟩,⟨⟨(R Z563 u76 76),Z4187,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1475 29),(R Z5342 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6396,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z3016,Z7202,Z3016,Z3016⟩⟩,⟨⟨(R Z933 u84 84),(R (R (R Z4768 u8 8) u72 72) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5543 u103 103),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u45 Z2397 45),Z6588,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3333,(R Z7517 u28 28),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3691,(R Z7709 u28 28),(R u12 Z161 12)⟩,⟨Z1167,(R (R Z4862 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u109 Z1905 109),Z6002,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2651 u56 56),(R Z6818 u28 28),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u65 Z446 65),Z3882,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1349,(R Z5199 u84 84),Z1349,Z1349⟩,⟨(R u98 Z2173 98),Z6170,(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨(R u128 (R u120 Z2883 120) 128),Z7029,(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨Z671,(R Z4338 u103 103),Z671,Z671⟩,⟨(R u93 Z1496 93),(R Z5380 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2300 45),Z6436,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u60 Z3055 60),Z7285,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z984 u84 84),(R (R (R Z4786 u8 8) u72 72) u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u128 (R u80 Z1652 80) 128),Z5624,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6632,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3390,Z7544,Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3452,Z7554,(R u1 Z7 1)⟩,⟨Z992,(R (R (R (R Z4791 u8 8) u72 72) u84 84) u103 103),Z992,Z992⟩,⟨(R u98 Z1750 98),Z5661,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6644,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3707,(R Z7715 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨Z1175,(R (R Z4869 u8 8) u72 72),Z1175,Z1175⟩,⟨Z1934,Z6012,Z1934,Z1934⟩,⟨(R u49 Z2693 49),Z6826,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z3978 u8 8) u72 72),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1356,(R Z5214 u103 103),Z1356,Z1356⟩,⟨(R u98 Z2180 98),(R Z6190 u28 28),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z2893,Z7060,Z2893,Z2893⟩⟩,⟨⟨(R u80 Z710 80),Z4418,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1502 29),(R Z5401 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2314 109),(R Z6450 u28 28),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),Z7312,(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3500,(R Z7584 u28 28),(R u1 Z36 1)⟩,⟨(R u93 Z1077 93),(R (R Z4811 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1789,Z5724,Z1789,Z1789⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6690,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨Z267,Z3762,Z7780,Z267⟩,⟨Z1199,(R (R Z4893 u8 8) u72 72),Z1199,Z1199⟩,⟨Z1974,Z6054,Z1974,Z1974⟩,⟨(R u120 Z2764 120),Z6861,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4011 u8 8) u72 72),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1394,(R Z5260 u103 103),Z1394,Z1394⟩,⟨Z2219,Z6260,Z2219,Z2219⟩,⟨(R u60 Z2958 60),Z7099,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u80 Z813 80),Z4551,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1535 93),Z5443,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2331 45),Z6486,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3229,Z7362,Z3229,Z3229⟩⟩⟩,⟨⟨⟨Z88,Z3564,(R Z7636 u28 28),Z88⟩,⟨Z1116,(R (R Z4829 u8 8) u72 72),Z1116,Z1116⟩,⟨Z1827,Z5806,Z1827,Z1827⟩,⟨(R u113 Z2557 113),Z6742,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z298,Z3817,Z7833,Z298⟩,⟨(R (R Z1248 u72 72) u84 84),Z5106,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R Z2052 u8 8),Z6090,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2804,Z6925,Z2804,Z2804⟩⟩,⟨⟨Z550,(R (R Z4046 u8 8) u72 72),Z550,Z550⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5316 u84 84),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2240,Z6374,Z2240,Z2240⟩,⟨Z2997,Z7145,Z2997,Z2997⟩⟩,⟨⟨Z883,(R (R Z4755 u8 8) u72 72),Z883,Z883⟩,⟨(R u93 Z1582 93),(R Z5482 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2364 109),(R Z6526 u28 28),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u128 (R u120 Z3310 120) 128),(R Z7501 u28 28),(R u128 (R u120 Z3310 120) 128),(R u128 (R u120 Z3310 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3642,Z7678,(R u65 Z126 65)⟩,⟨Z1145,(R (R Z4849 u8 8) u72 72),Z1145,Z1145⟩,⟨(R u98 Z1856 98),Z5976,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u113 Z2605 113),Z6800,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3864,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1333 u28 28),Z5163,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2136,Z6142,Z2136,Z2136⟩,⟨(R u128 (R u120 Z2871 120) 128),(R Z6986 u28 28),(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨(R u12 Z580 12),Z4246,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1485 93),(R Z5351 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2269,Z6414,Z2269,Z2269⟩,⟨Z3041,Z7213,Z3041,Z3041⟩⟩,⟨⟨Z954,(R (R Z4773 u8 8) u72 72),Z954,Z954⟩,⟨Z1637,Z5557,Z1637,Z1637⟩,⟨(R u109 Z2420 109),Z6604,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3352,Z7532,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3460,(R Z7567 u28 28),(R u65 Z19 65)⟩,⟨Z999,(R (R (R Z4797 u8 8) u72 72) u84 84),Z999,Z999⟩,⟨(R u98 Z1754 98),Z5674,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u49 Z2493 49),Z6658,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3716,(R Z7720 u28 28),(R u1 Z195 1)⟩,⟨Z1180,(R (R Z4875 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u98 Z1951 98),Z6020,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u113 Z2714 113),(R Z6833 u28 28),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u12 Z471 12),(R (R (R Z3986 u8 8) u72 72) u84 84),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1360,Z5221,Z1360,Z1360⟩,⟨Z2197,Z6202,Z2197,Z2197⟩,⟨(R u49 Z2908 49),Z7082,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z724,(R Z4438 u103 103),Z724,Z724⟩,⟨(R u29 Z1506 29),Z5418,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2318 109),Z6462,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7318,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3512,Z7599,(R u1 Z41 1)⟩,⟨Z1091,(R (R Z4815 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1801,Z5736,Z1801,Z1801⟩,⟨(R u49 Z2526 49),Z6704,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z272,Z3767,Z7798,Z272⟩,⟨Z1203,(R Z5057 u84 84),Z1203,Z1203⟩,⟨Z1990,Z6066,Z1990,Z1990⟩,⟨(R u120 Z2772 120),Z6866,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z511 u76 76),(R (R (R Z4018 u8 8) u72 72) u103 103),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1401,(R Z5277 u103 103),Z1401,Z1401⟩,⟨Z2223,Z6276,Z2223,Z2223⟩,⟨Z2965,Z7110,Z2965,Z2965⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4595,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1554 29),Z5448,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2335 45),(R Z6502 u28 28),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3237,Z7378,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3578,(R Z7640 u28 28),(R u1 Z92 1)⟩,⟨Z1124,(R (R Z4833 u8 8) u72 72),Z1124,Z1124⟩,⟨Z1837,Z5838,Z1837,Z1837⟩,⟨(R u49 Z2577 49),Z6758,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z316,Z3823,Z7846,Z316⟩,⟨(R u93 Z1281 93),Z5115,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u120 Z2068 120),Z6106,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R Z2810 u56 56),Z6950,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z556,Z4143,Z556,Z556⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z5320 u84 84),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u60 Z2245 60),Z6382,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3002 60),Z7154,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z907,(R (R Z4759 u8 8) u72 72),Z907,Z907⟩,⟨(R u93 Z1592 93),Z5497,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2384 45),Z6574,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3319,Z7506,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3651,(R Z7699 u28 28),(R u65 Z130 65)⟩,⟨Z1154,(R (R Z4853 u8 8) u72 72),Z1154,Z1154⟩,⟨(R u98 Z1860 98),Z5984,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u113 Z2615 113),Z6806,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3874,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1342,(R Z5171 u103 103),Z1342,Z1342⟩,⟨Z2159,Z6150,Z2159,Z2159⟩,⟨(R u128 (R u120 Z2875 120) 128),Z7004,(R u128 (R u120 Z2875 120) 128),(R u128 (R u120 Z2875 120) 128)⟩⟩,⟨⟨Z618,(R Z4274 u84 84),Z618,Z618⟩,⟨(R u93 Z1489 93),(R Z5356 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2290 u76 76),Z6422,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3045,(R Z7241 u28 28),Z3045,Z3045⟩⟩,⟨⟨Z960,(R (R Z4777 u8 8) u72 72),Z960,Z960⟩,⟨Z1643,(R Z5565 u103 103),Z1643,Z1643⟩,⟨(R Z2456 u64 64),Z6612,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3372,Z7536,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3465,Z7572,(R u65 Z24 65)⟩,⟨Z1008,(R (R Z4801 u8 8) u72 72),Z1008,Z1008⟩,⟨(R u98 (R Z1760 u97 97) 98),(R Z5681 u103 103),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u113 Z2507 113),Z6674,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3724,(R Z7730 u28 28),(R u65 Z227 65)⟩,⟨Z1187,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1187,Z1187⟩,⟨Z1960,Z6034,Z1960,Z1960⟩,⟨Z2731,Z6848,Z2731,Z2731⟩⟩,⟨⟨Z478,(R (R Z3998 u8 8) u72 72),Z478,Z478⟩,⟨(R Z1381 u28 28),Z5234,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2209,Z6238,Z2209,Z2209⟩,⟨(R u113 Z2933 113),Z7087,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z748 u16 16),Z4450,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1510 29),(R Z5423 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2322 109),Z6470,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3158,Z7337,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3540,Z7612,(R u65 Z64 65)⟩,⟨Z1102,(R (R Z4819 u8 8) u72 72),Z1102,Z1102⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z5766 u103 103),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2549 113),Z6724,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z290,Z3774,Z7803,Z290⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5076 u84 84),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z1999,Z6074,Z1999,Z1999⟩,⟨(R u120 Z2776 120),Z6871,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4025 u8 8) u72 72),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1406,(R Z5286 u103 103),Z1406,Z1406⟩,⟨Z2230,Z6354,Z2230,Z2230⟩,⟨Z2989,(R Z7121 u28 28),Z2989,Z2989⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4625 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1564 29),Z5463,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2339 45),(R Z6510 u28 28),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u128 Z3293 128),(R Z7490 u28 28),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3596,Z7655,(R u1 Z102 1)⟩,⟨Z1133,(R (R Z4839 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u98 Z1847 98),Z5954,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u49 Z2587 49),Z6771,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z322 u8 8),Z3852,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u93 Z1293 93),Z5127,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2084 45),Z6118,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2820 120),Z6962,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z560 u76 76),Z4162,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1472 29),(R Z5330 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6390,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R u60 Z3009 60),Z7176,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4763 u8 8) u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1604,Z5533,Z1604,Z1604⟩,⟨(R u45 Z2394 45),Z6582,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3327,(R Z7514 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3680,(R Z7705 u28 28),(R u12 Z155 12)⟩,⟨Z1161,(R (R Z4859 u8 8) u72 72),Z1161,Z1161⟩,⟨Z1871,Z5996,Z1871,Z1871⟩,⟨Z2628,Z6812,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z434 65),Z3879,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1346,(R Z5195 u84 84),Z1346,Z1346⟩,⟨Z2165,Z6158,Z2165,Z2165⟩,⟨(R u120 Z2879 120),Z7017,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4318,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1493 93),(R (R Z5374 u84 84) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6430,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R Z3049 u124 124),Z7265,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z981,(R (R Z4783 u8 8) u72 72),Z981,Z981⟩,⟨(R u80 Z1649 80),Z5599,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6622,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3384,Z7541,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3491,(R Z7580 u28 28),(R u65 Z29 65)⟩,⟨(R u29 Z1056 29),(R (R (R Z4805 u8 8) u72 72) u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1765,(R Z5717 u103 103),Z1765,Z1765⟩,⟨(R u113 Z2512 113),Z6681,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z244,Z3756,Z7774,Z244⟩,⟨Z1195,(R (R Z4887 u8 8) u72 72),Z1195,Z1195⟩,⟨Z1966,Z6046,Z1966,Z1966⟩,⟨Z2754,Z6856,Z2754,Z2754⟩⟩,⟨⟨Z502,(R (R Z4006 u8 8) u72 72),Z502,Z502⟩,⟨(R Z1385 u28 28),Z5248,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2213,Z6246,Z2213,Z2213⟩,⟨Z2946,Z7092,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z758 80),Z4510,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1531 93),Z5430,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2326 109),Z6478,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3183,(R Z7347 u28 28),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3547,Z7620,(R u98 (R u65 Z68 65) 98)⟩,⟨Z1111,(R (R Z4825 u8 8) u72 72),Z1111,Z1111⟩,⟨Z1823,(R Z5795 u103 103),Z1823,Z1823⟩,⟨(R u113 Z2553 113),Z6735,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3799,Z7818,(R Z294 u72 72)⟩,⟨Z1229,Z5088,Z1229,Z1229⟩,⟨Z2032,Z6082,Z2032,Z2032⟩,⟨Z2785,Z6901,Z2785,Z2785⟩⟩,⟨⟨Z525,(R (R Z4030 u8 8) u72 72),Z525,Z525⟩,⟨Z1410,Z5312,Z1410,Z1410⟩,⟨Z2236,Z6366,Z2236,Z2236⟩,⟨(R Z2993 u124 124),(R Z7126 u28 28),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4730,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1568 29),Z5472,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2360 109),(R Z6518 u28 28),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u128 Z3300 128),Z7495,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3616,Z7663,(R u65 Z116 65)⟩,⟨Z1140,(R (R Z4843 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1852,Z5962,Z1852,Z1852⟩,⟨(R u49 Z2591 49),(R Z6795 u28 28),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z343,Z3859,Z343,Z343⟩,⟨Z1316,Z5139,Z1316,Z1316⟩,⟨(R u109 Z2116 109),Z6134,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2839 u103 103),Z6974,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z564,Z4202,Z564,Z564⟩,⟨(R u29 Z1476 29),(R Z5343 u84 84),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u60 Z2259 60),Z6402,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3018,Z7203,Z3018,Z3018⟩⟩,⟨⟨Z934,(R (R Z4769 u8 8) u72 72),Z934,Z934⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5545,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u45 Z2398 45),Z6590,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3335,(R Z7518 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3696,(R Z7710 u28 28),(R Z164 u8 8)⟩,⟨Z1169,(R (R Z4863 u8 8) u72 72),Z1169,Z1169⟩,⟨(R u109 Z1906 109),Z6004,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2660 120),Z6820,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u65 Z447 65),Z3883,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1350,(R (R Z5200 u84 84) u103 103),Z1350,Z1350⟩,⟨(R u98 Z2176 98),Z6180,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R u128 (R u120 Z2884 120) 128),Z7039,(R u128 (R u120 Z2884 120) 128),(R u128 (R u120 Z2884 120) 128)⟩⟩,⟨⟨(R Z694 u16 16),Z4362,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1497 93),(R Z5381 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2301 45),Z6438,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u60 Z3060 60),Z7307,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z985 u84 84),(R (R (R Z4787 u8 8) u72 72) u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5652,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u80 Z2476 80),Z6634,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3422,Z7546,Z3422,Z3422⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37754 ok37754)
