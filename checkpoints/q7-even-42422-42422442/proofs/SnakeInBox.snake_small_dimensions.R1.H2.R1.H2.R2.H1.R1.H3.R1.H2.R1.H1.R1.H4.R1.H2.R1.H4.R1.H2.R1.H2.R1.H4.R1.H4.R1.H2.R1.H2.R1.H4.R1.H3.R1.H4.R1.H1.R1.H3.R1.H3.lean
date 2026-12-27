import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s31850 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490079) (lf 8707755023276515573828) (lf 90117)) (node (lf 127005875364007) (lf 864776894657298448) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581121) (lf 9298113888429124780108) (lf 1581121) (lf 1581121)) (node (lf 14967038111) (lf 6124958618387998687240) (lf 14967038111) (lf 14967038111))) (node (node (lf 73735) (lf 3391835) (lf 73735) (lf 73735)) (node (lf 26941189316623) (lf 7896017197248293535772) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027399365) (lf 1130512367516958732) (lf 14027399365) (lf 14027399365)) (node (lf 6912794663) (lf 8781587002582412951560) (lf 6912794663) (lf 6912794663))) (node (node (lf 44531361882121) (lf 1335312) (lf 44531361882121) (lf 44531361882121)) (node (lf 93091568025198314593222676) (lf 138549069316126) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1071978770662473870) (lf 1107970730551590934) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16443662515) (lf 9002749779680795328532) (lf 16443662515) (lf 16443662515))) (node (node (lf 237595) (lf 954862087988478004) (lf 237595) (lf 237595)) (node (lf 499763) (lf 7822320306140008218676) (lf 499763) (lf 499763)) (node (lf 1843415) (lf 1130531062167699512) (lf 1843415) (lf 1843415)) (node (lf 139104664527069) (lf 7231916400593078714404) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1204363) (lf 3424565) (lf 8707908146763358076998) (lf 1204363)) (node (lf 3825606693) (lf 918829986595848208) (lf 3825606693) (lf 3825606693)) (node (lf 46734412161093) (lf 139654889193596) (lf 46734412161093) (lf 46734412161093)) (node (lf 942183) (lf 9002677715489687502856) (lf 942183) (lf 942183))) (node (node (lf 13624270987) (lf 3309929) (lf 13624270987) (lf 13624270987)) (node (lf 96218744414351) (lf 112160655638556) (lf 96218744414351) (lf 96218744414351)) (node (lf 1925323) (lf 882790748645785614) (lf 1925323) (lf 1925323)) (node (lf 15638257865) (lf 6125057699778824273932) (lf 15638257865) (lf 15638257865))) (node (node (lf 1220629) (lf 1134996726765027356) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 7527172396562072010796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5704933395) (lf 1071946881670430756) (lf 5704933395) (lf 5704933395)) (node (lf 16980549845) (lf 8560181044298291658772) (lf 16980549845) (lf 16980549845))) (node (node (lf 14832345229) (lf 1135007172595253302) (lf 14832345229) (lf 14832345229)) (node (lf 1466539) (lf 7379562420672666271798) (lf 1466539) (lf 1466539)) (node (lf 1810643) (lf 1130533261996294212) (lf 1810643) (lf 1810643)) (node (lf 9408965512754617893054) (lf 9002893903664964468772) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10000343173) (lf 3522881) (lf 10000343173) (lf 10000343173)) (node (lf 15772016811) (lf 954873077803057168) (lf 15772016811) (lf 15772016811)) (node (lf 12027736542807803314182) (lf 1130500272620437512) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990851) (lf 8707601867903835865096) (lf 1990851) (lf 1990851))) (node (node (lf 112710479093893) (lf 3195253) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362477613) (lf 95668115193886) (lf 4362477613) (lf 4362477613)) (node (lf 112713566560397) (lf 747682760227078164) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429788191944845393964) (lf 8707908114877520871436) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 954862087049461892) (lf 1144003926154002462) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93696104730988573316399126) (lf 7896017207143898185774) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16443416787) (lf 1130533259983028262) (lf 16443416787) (lf 16443416787)) (node (lf 16577880247) (lf 6789149499130388987926) (lf 16577880247) (lf 16577880247))) (node (node (lf 15101075615) (lf 954875276826345507) (lf 15101075615) (lf 15101075615)) (node (lf 8389107741) (lf 9298167919530025418806) (lf 8389107741) (lf 8389107741)) (node (lf 6510321741) (lf 1044949473161969744) (lf 6510321741) (lf 6510321741)) (node (lf 3449251) (lf 7674638259462424887334) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617368583) (lf 3457357) (lf 2617368583) (lf 2617368583)) (node (lf 130304007577771) (lf 6715326497336932417564) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729259986953) (lf 1130537656016338952) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443613413) (lf 8707691939896383438856) (lf 16443613413) (lf 16443613413))) (node (node (lf 9961448981879765196806) (lf 3359103) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 16308936883) (lf 7822320294045380313118) (lf 16308936883) (lf 16308936883)) (node (lf 14966988999) (lf 1130537656821645332) (lf 14966988999) (lf 14966988999)) (node (lf 13503584176538450182190) (lf 6789149494732342476814) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 118209782145159) (lf 819750800632234030) (lf 118209782145159) (lf 118209782145159)) (node (lf 1515577) (lf 9371900848231422787630) (lf 1515577) (lf 1515577)) (node (lf 65426780905495) (lf 1130517867491098672) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023609) (lf 7674737329858134196246) (lf 2023609) (lf 2023609))) (node (node (lf 1351717) (lf 1135024764781297750) (lf 1351717) (lf 1351717)) (node (lf 4228309039) (lf 9298167925027583557696) (lf 4228309039) (lf 4228309039)) (node (lf 16980353229) (lf 1108015261108060268) (lf 16980353229) (lf 16980353229)) (node (lf 3375385) (lf 8560172052492199690288) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 155659) (lf 3326245) (lf 8707800059272789360708) (lf 155659)) (node (lf 1035927981061849222) (lf 10469212176) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12953575601) (lf 138552156323916) (lf 12953575601) (lf 12953575601)) (node (lf 1843297) (lf 8559928836122088685576) (lf 1843297) (lf 1843297))) (node (node (lf 4899086345) (lf 3408225) (lf 4899086345) (lf 4899086345)) (node (lf 91276186993368266130636814) (lf 7084369465202851627036) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13490495625) (lf 1130531059214909452) (lf 13490495625) (lf 13490495625)) (node (lf 15638257831) (lf 9003056017858387312648) (lf 15638257831) (lf 15638257831))) (node (node (lf 10035389073414974177288) (lf 734173611149213724) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 99517816152213) (lf 8264925065921484406828) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750395921) (lf 792723704772952100) (lf 53331750395921) (lf 53331750395921)) (node (lf 9224480056519836713138) (lf 6789194534027151147028) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269907) (lf 12080930868) (lf 1269907) (lf 1269907)) (node (lf 516139) (lf 7822338320538517733428) (lf 516139) (lf 516139)) (node (lf 1843401) (lf 1130534360702631992) (lf 1843401) (lf 1843401)) (node (lf 1139548161054572732) (lf 8707655926492527198244) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1597587) (lf 3408183) (lf 8707908152260916215888) (lf 1597587)) (node (lf 7046897701) (lf 954862082686615568) (lf 7046897701) (lf 7046897701)) (node (lf 97926681115941660810297348) (lf 1130480481410842632) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 7305586267904576503816) (lf 1892581) (lf 1892581))) (node (node (lf 24740957921293) (lf 3260781) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403384938639) (lf 116558702215196) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551710789) (lf 1130517865209397262) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742795) (lf 7305649320498383061004) (lf 7315742795) (lf 7315742795))) (node (node (lf 5704491029) (lf 783715955963707422) (lf 5704491029) (lf 5704491029)) (node (lf 1499191) (lf 7896125292435443646508) (lf 1499191) (lf 1499191)) (node (lf 16309215443) (lf 1130500274633703462) (lf 16309215443) (lf 16309215443)) (node (lf 139104664461493) (lf 9076861015148939018260) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10551816850382935736334) (lf 1008911880586788928) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 2056363) (lf 105565330604086) (lf 2056363) (lf 2056363)) (node (lf 1827027) (lf 1130537660042870852) (lf 1827027) (lf 1827027)) (node (lf 8389402689) (lf 9076689887159191650340) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 11074117765) (lf 3227973) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 1135017065582231568) (lf 24741897609229) (lf 24741897609229)) (node (lf 15503794375) (lf 1130511267736879112) (lf 15503794375) (lf 15503794375)) (node (lf 7315726437) (lf 7674593206973476683784) (lf 7315726437) (lf 7315726437))) (node (node (lf 918820095354028164) (lf 3162487) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 11215908654132681342992) (lf 9297969747952281223198) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 121510062301325) (lf 1130504671472320532) (lf 121510062301325) (lf 121510062301325)) (node (lf 130307900154029) (lf 6493929531958414721038) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 2080563219) (lf 819749701120606252) (lf 2080563219) (lf 2080563219)) (node (lf 135802102669479) (lf 8264961095818015064110) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832804037) (lf 1130537658029604902) (lf 14832804037) (lf 14832804037)) (node (lf 16577781975) (lf 9076545764274534137878) (lf 16577781975) (lf 16577781975))) (node (node (lf 123158188507292) (lf 13691543628) (lf 123158188507292) (lf 123158188507292)) (node (lf 16980123837) (lf 9372080996614564446262) (lf 16980123837) (lf 16980123837)) (node (lf 8389369941) (lf 1130534362313244752) (lf 8389369941) (lf 8389369941)) (node (lf 3178765) (lf 7674674288259443916838) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9597689991) (lf 3375445) (lf 9597689991) (lf 9597689991)) (node (lf 130304007577765) (lf 6715389547731715719196) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729796874249) (lf 698139315498287116) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547813) (lf 7674728314962298044424) (lf 16443547813) (lf 16443547813))) (node (node (lf 96217938911367) (lf 94568939094032) (lf 96217938911367) (lf 96217938911367)) (node (lf 8929043885775664726162) (lf 7822338308443889827870) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16040730767) (lf 747682760361295894) (lf 16040730767) (lf 16040730767)) (node (lf 17114718443) (lf 8560081961807954444302) (lf 17114718443) (lf 17114718443))) (node (node (lf 963870385950048390) (lf 954858789453594670) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362543159) (lf 138550143057966) (lf 4362543159) (lf 4362543159)) (node (lf 14430134423) (lf 1130533260654116912) (lf 14430134423) (lf 14430134423)) (node (lf 1908921) (lf 8707908120375079010326) (lf 1908921) (lf 1908921))) (node (node (lf 125906229502117) (lf 15033983072) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341871) (lf 112163608428616) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 1130538762775740532) (lf 1826911) (lf 1826911)) (node (lf 3490073) (lf 9076861030542101807152) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 8707908145663846449220) (lf 1138821)) (node (lf 2617548809) (lf 10603446288) (lf 2617548809) (lf 2617548809)) (node (lf 869299194305118384) (lf 138552693194836) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1843421) (lf 6051198663690790535176) (lf 1843421) (lf 1843421))) (node (node (lf 109960357789828) (lf 3539297) (lf 109960357789828) (lf 109960357789828)) (node (lf 91277957943850287122137102) (lf 9371765730346996776988) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128107132035209) (lf 1130538755796418572) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781959) (lf 6124958620587021942796) (lf 16577781959) (lf 16577781959))) (node (node (lf 1204243) (lf 810737553593761820) (lf 1204243) (lf 1204243)) (node (lf 103916265447573) (lf 7822230229749414133804) (lf 103916265447573) (lf 103916265447573)) (node (lf 1513262256791060496) (lf 882795697320525860) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 13724936101522781798452) (lf 7305739396888977145876) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10478164980977407000588) (lf 864791194952532022) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1548467) (lf 116560312827956) (lf 1548467) (lf 1548467)) (node (lf 761931) (lf 1130538758749208632) (lf 761931) (lf 761931)) (node (lf 8523800687) (lf 8560118002699601379364) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 4630585349) (lf 3359035) (lf 9076861061328427384936) (lf 4630585349)) (node (lf 7046832137) (lf 900819985864507408) (lf 7046832137) (lf 7046832137)) (node (lf 125908377247941) (lf 1130484879457419272) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876131) (lf 8781325793804024987656) (lf 1876131) (lf 1876131))) (node (node (lf 80999653353768227677749252) (lf 3211631) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8781505959233624260750) (lf 138548935098396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162573) (lf 1130533258372415502) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 6789149493632830849036) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516339626131) (lf 918823944785068062) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424767508503) (lf 116559775957036) (lf 65424767508503) (lf 65424767508503)) (node (lf 1744981) (lf 1130511269750145062) (lf 1744981) (lf 1744981)) (node (lf 69826975260759) (lf 6789140491931134230550) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10671546511) (lf 1135012670153392192) (lf 10671546511) (lf 10671546511)) (node (lf 4362575917) (lf 7896125297933001785398) (lf 4362575917) (lf 4362575917)) (node (lf 1728715) (lf 1044943975603830854) (lf 1728715) (lf 1728715)) (node (lf 3162371) (lf 9002947946860493013028) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221798021) (lf 3211591) (lf 13221798021) (lf 13221798021)) (node (lf 59926403915789) (lf 1135019264605519888) (lf 59926403915789) (lf 59926403915789)) (node (lf 15503777927) (lf 1130517864806744072) (lf 15503777927) (lf 15503777927)) (node (lf 7315693637) (lf 7231916385199915925512) (lf 7315693637) (lf 7315693637))) (node (node (lf 918828892453707908) (lf 3277175) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11879694508) (lf 7896026205547059920926) (lf 11879694508) (lf 11879694508)) (node (lf 130305886822541) (lf 936833944576983060) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127393965) (lf 6789140487533087719438) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 47832447049751) (lf 954857689941966892) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015642742935) (lf 7527172397661583638574) (lf 105015642742935) (lf 105015642742935)) (node (lf 14295802005) (lf 828759098861748272) (lf 14295802005) (lf 14295802005)) (node (lf 140204310323383) (lf 7305739397988488773654) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 303139) (lf 963886879429279828) (lf 303139) (lf 303139)) (node (lf 12684992669) (lf 112163071557696) (lf 12684992669) (lf 12684992669)) (node (lf 8389369885) (lf 1130533264412213352) (lf 8389369885) (lf 8389369885)) (node (lf 3244303) (lf 9076861025044543668262) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10134610055) (lf 3490133) (lf 10134610055) (lf 10134610055)) (node (lf 130303739076749) (lf 7895981168451274506268) (lf 130303739076749) (lf 130303739076749)) (node (lf 13490512069) (lf 1130494775330652172) (lf 13490512069) (lf 13490512069)) (node (lf 7449944167) (lf 9076680864566774104072) (lf 7449944167) (lf 7449944167))) (node (node (lf 783713206178758790) (lf 100066497314832) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339638464533) (lf 9371864810638310735902) (lf 31339638464533) (lf 31339638464533)) (node (lf 14966907023) (lf 891797948437413910) (lf 14966907023) (lf 14966907023)) (node (lf 140203773452463) (lf 7674521155976508391444) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3825393673) (lf 11678277678) (lf 3825393673) (lf 3825393673)) (node (lf 4362543157) (lf 100067638165556) (lf 4362543157) (lf 4362543157)) (node (lf 14430036119) (lf 1130538758212337712) (lf 14430036119) (lf 14430036119)) (node (lf 1040507) (lf 6494001601647080685604) (lf 1040507) (lf 1040507))) (node (node (lf 1026919682631049378) (lf 1144037463741677664) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12953575583) (lf 117661166649416) (lf 12953575583) (lf 12953575583)) (node (lf 8523604055) (lf 6124949611188743929864) (lf 8523604055) (lf 8523604055)) (node (lf 3440925) (lf 8707746009480191049784) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138823) (lf 3457327) (lf 8707800060372300988486) (lf 1138823)) (node (lf 7046832167) (lf 918828887084204048) (lf 7046832167) (lf 7046832167)) (node (lf 1630403) (lf 138552827412566) (lf 1630403) (lf 1630403)) (node (lf 942181) (lf 7305577260705321746440) (lf 942181) (lf 942181))) (node (node (lf 1006739467) (lf 3342691) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155303) (lf 7822320292945868685340) (lf 105015240155303) (lf 105015240155303)) (node (lf 12175328511995280900106) (lf 1130494775464869902) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1908841) (lf 6051198665889813790732) (lf 1908841) (lf 1908841))) (node (node (lf 14161191059) (lf 954852741669879836) (lf 14161191059) (lf 14161191059)) (node (lf 103915996881045) (lf 100067101294636) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101206729) (lf 936838892849070116) (lf 15101206729) (lf 15101206729)) (node (lf 16980549875) (lf 7674728321559367811092) (lf 16980549875) (lf 16980549875))) (node (node (lf 10537312397) (lf 1008906383028650038) (lf 10537312397) (lf 10537312397)) (node (lf 1564851) (lf 123157382692916) (lf 1564851) (lf 1564851)) (node (lf 680011) (lf 1130517868833275972) (lf 680011) (lf 680011)) (node (lf 1148555360443678942) (lf 7674728330355460833316) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 2483200005) (lf 3375425) (lf 2483200005) (lf 2483200005)) (node (lf 11745468587) (lf 918839882200645648) (lf 11745468587) (lf 11745468587)) (node (lf 8412634141899923931268) (lf 1130493675550572552) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 6789140484234552836104) (lf 1892515) (lf 1892515))) (node (node (lf 95118293049483) (lf 3309935) (lf 95118293049483) (lf 95118293049483)) (node (lf 26941189365777) (lf 94568603549726) (lf 26941189365777) (lf 26941189365777)) (node (lf 100344237589254090412032012) (lf 1130537656418992142) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792478797) (lf 7231952416195958210572) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 117110136348821) (lf 1008913529518686238) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123407855654) (lf 9298167914032467279916) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544308438262509879316) (lf 1130517866820010022) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13798700558169410289718) (lf 8560027923010472411158) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 14966841503) (lf 918844288233209928) (lf 14966841503) (lf 14966841503)) (node (lf 4094074909) (lf 116560447045686) (lf 4094074909) (lf 4094074909)) (node (lf 1663131) (lf 1071965573368102982) (lf 1663131) (lf 1663131)) (node (lf 3293443) (lf 9076843009546522525732) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1543577607) (lf 3342663) (lf 1543577607) (lf 1543577607)) (node (lf 90673421238059478307651596) (lf 14362001424) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259987013) (lf 1130533257969762312) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906709733) (lf 7231952413996934955016) (lf 15906709733) (lf 15906709733))) (node (node (lf 25840603750411) (lf 3219847) (lf 25840603750411) (lf 25840603750411)) (node (lf 1466419) (lf 7527136360068471586846) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132620) (lf 1062934734143586324) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135037413930401964) (lf 8560027918612425900046) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 118209782145171) (lf 13087637548) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925142) (lf 7822338317239982850094) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704470204565) (lf 1130511270421233712) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023669) (lf 7305793441184017317910) (lf 2023669) (lf 2023669))) (node (node (lf 1351843) (lf 1144030864524427348) (lf 1351843) (lf 1351843)) (node (lf 4362592311) (lf 9371900858127027437632) (lf 4362592311) (lf 4362592311)) (node (lf 15101304989) (lf 1130538761970434152) (lf 15101304989) (lf 15101304989)) (node (lf 3440913) (lf 9002839867066505691184) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13355901063) (lf 3424599) (lf 13355901063) (lf 13355901063)) (node (lf 8707709976289488486540) (lf 95667980976156) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912455614601) (lf 1130504670935449612) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986864231) (lf 9002902895471056437256) (lf 7986864231) (lf 7986864231))) (node (node (lf 26939175854089) (lf 116559171977232) (lf 26939175854089) (lf 26939175854089)) (node (lf 93089501971846011145191444) (lf 117658348077086) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 999913480043151502) (lf 1130531059885998102) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1990771) (lf 6789140490831622602772) (lf 1990771) (lf 1990771))) (node (node (lf 153935386165268) (lf 819754099167117364) (lf 153935386165268) (lf 153935386165268)) (node (lf 12416639157) (lf 7822284277342989189172) (lf 12416639157) (lf 12416639157)) (node (lf 15101255893) (lf 1130512370469748792) (lf 15101255893) (lf 15101255893)) (node (lf 2056427) (lf 7674593222366639472676) (lf 2056427) (lf 2056427))) (node (node (lf 1368103) (lf 17047249022) (lf 1368103) (lf 1368103)) (node (lf 17114325175) (lf 9372081006510169096264) (lf 17114325175) (lf 17114325175)) (node (lf 17114603743) (lf 8559919828922833928200) (lf 17114603743) (lf 17114603743)) (node (lf 3359007) (lf 8707800052675719594040) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 286725) (lf 3178789) (lf 9002902928456405270596) (lf 286725)) (node (lf 819750800901554310) (lf 900805692213133328) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 4362543153) (lf 117661435084876) (lf 4362543153) (lf 4362543153)) (node (lf 2089183) (lf 6493893499862860808200) (lf 2089183) (lf 2089183))) (node (node (lf 73733) (lf 3490139) (lf 73733) (lf 73733)) (node (lf 61026184060967) (lf 8264952078723155656732) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107132035269) (lf 936833944040112140) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040927463) (lf 9002947931467330224136) (lf 16040927463) (lf 16040927463))) (node (node (lf 44533509398541) (lf 1597456) (lf 44533509398541) (lf 44533509398541)) (node (lf 101716973740197) (lf 139648580960286) (lf 101716973740197) (lf 101716973740197)) (node (lf 1712209) (lf 1130538756467507222) (lf 1712209) (lf 1712209)) (node (lf 16577880275) (lf 6789149498030877360148) (lf 16577880275) (lf 16577880275))) (node (node (lf 253979) (lf 963869287243235380) (lf 253979) (lf 253979)) (node (lf 499755) (lf 109963242962996) (lf 499755) (lf 499755)) (node (lf 1761481) (lf 1062950677531951160) (lf 1761481) (lf 1761481)) (node (lf 139104664527037) (lf 7305703376888051138596) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1335435) (lf 3506485) (lf 9003056051943247773766) (lf 1335435)) (node (lf 3288637449) (lf 1008901980485435408) (lf 3288637449) (lf 3288637449)) (node (lf 97926681115943860034904130) (lf 85221278965768) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 876611) (lf 6051207670890045292552) (lf 876611) (lf 876611))) (node (node (lf 7453250302387237781643) (lf 3178861) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 9298077833243826683932) (lf 131403384971431) (lf 131403384971431)) (node (lf 1663115) (lf 1130511268139532302) (lf 1663115) (lf 1663115)) (node (lf 15638241481) (lf 6493992581253686394892) (lf 15638241481) (lf 15638241481))) (node (node (lf 1946329107) (lf 1144003926019784732) (lf 1946329107) (lf 1946329107)) (node (lf 9002839869819446395028) (lf 7822320301741961707564) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430150867) (lf 1130537657895387172) (lf 14430150867) (lf 14430150867)) (node (lf 16980549813) (lf 8560226080294565445652) (lf 16980549813) (lf 16980549813))) (node (node (lf 14832607389) (lf 1144014371850010678) (lf 14832607389) (lf 14832607389)) (node (lf 1466523) (lf 7527136373262611120182) (lf 1466523) (lf 1466523)) (node (lf 1810635) (lf 1071964473856475204) (lf 1810635) (lf 1810635)) (node (lf 8523849825) (lf 7674737337554715590692) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 11074084997) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 963880277192015888) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 98531217821732469624815622) (lf 828747552714588168) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990819) (lf 6494001586253917896712) (lf 1990819) (lf 1990819))) (node (node (lf 112711552835717) (lf 3228021) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288702993) (lf 7084360459103108497438) (lf 3288702993) (lf 3288702993)) (node (lf 121510062301381) (lf 1130494775867523092) (lf 121510062301381) (lf 121510062301381)) (node (lf 13429788191944442740780) (lf 9076861010750892507148) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 7822230220957683957892) (lf 783720904101576748) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717107957927) (lf 98967723868206) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295916693) (lf 1071947981182058534) (lf 14295916693) (lf 14295916693)) (node (lf 17114783975) (lf 7231871356900223533078) (lf 17114783975) (lf 17114783975))) (node (node (lf 15101075613) (lf 954875282128011340) (lf 15101075613) (lf 15101075613)) (node (lf 12953559221) (lf 9371954895824997842998) (lf 12953559221) (lf 12953559221)) (node (lf 8389402717) (lf 1130531063778312272) (lf 8389402717) (lf 8389402717)) (node (lf 3482023) (lf 8560081975002093977638) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764852231) (lf 3178833) (lf 4764852231) (lf 4764852231)) (node (lf 130303739125901) (lf 7084261378811794538524) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729796874309) (lf 1107970729612066824) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 8781478916191355863048) (lf 15906676933) (lf 15906676933))) (node (node (lf 96217938911371) (lf 3383707) (lf 96217938911371) (lf 96217938911371)) (node (lf 12282388627) (lf 7896107270340352737310) (lf 12282388627) (lf 12282388627)) (node (lf 16040730823) (lf 1107970730417373204) (lf 16040730823) (lf 16040730823)) (node (lf 1648378493627318318) (lf 8560036925811680657422) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 819742003734659206) (lf 878301994572759086) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35737953558581) (lf 117659421818926) (lf 35737953558581) (lf 35737953558581)) (node (lf 12617996332616565440534) (lf 1044931880975925296) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2007273) (lf 8560181045397803286550) (lf 2007273) (lf 2007273))) (node (node (lf 3557138469) (lf 1144031964036055126) (lf 3557138469) (lf 3557138469)) (node (lf 4228309023) (lf 138551351017536) (lf 4228309023) (lf 4228309023)) (node (lf 14832738461) (lf 1130538762238869612) (lf 14832738461) (lf 14832738461)) (node (lf 3408153) (lf 7674737344151785357360) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 548875) (lf 3162407) (lf 8781587035567761784900) (lf 548875)) (node (lf 8486322024707295297670) (lf 1144000075715018768) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953559225) (lf 139651667968076) (lf 12953559225) (lf 12953559225)) (node (lf 6510321745) (lf 8707502788712033533960) (lf 6510321745) (lf 6510321745))) (node (node (lf 598025) (lf 3440993) (lf 598025) (lf 598025)) (node (lf 91277957943850287122169894) (lf 7527091322972686172188) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128106595131529) (lf 1062934733606715404) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577847527) (lf 9076842994153359736840) (lf 16577847527) (lf 16577847527))) (node (node (lf 10035389090457605750796) (lf 774708756574732316) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 134702322573477) (lf 95669054717996) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750363153) (lf 1130500274499485732) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007157) (lf 7674638249566820237332) (lf 2007157) (lf 2007157))) (node (node (lf 1269899) (lf 13087703092) (lf 1269899) (lf 1269899)) (node (lf 417835) (lf 112162266251316) (lf 417835) (lf 417835)) (node (lf 123159665344712) (lf 1098979474550980664) (lf 123159665344712) (lf 123159665344712)) (node (lf 1139548160517701820) (lf 7231952429390097743908) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 7158066364012550996100) (lf 3424567) (lf 9003056057440805912656) (lf 7158066364012550996100)) (node (lf 7046733833) (lf 12080021520) (lf 7046733833) (lf 7046733833)) (node (lf 97926681115943859833552900) (lf 698136016694919176) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925349) (lf 7674521149379438624776) (lf 1925349) (lf 1925349))) (node (node (lf 42333143965709) (lf 3309933) (lf 42333143965709) (lf 42333143965709)) (node (lf 7010555477762724118670) (lf 9298113862040845713436) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 42336231399437) (lf 1044920335231418382) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040960235) (lf 7674584201973245181964) (lf 16040960235) (lf 16040960235))) (node (node (lf 5704687637) (lf 878297595452440606) (lf 5704687637) (lf 5704687637)) (node (lf 31339772796967) (lf 8265060173910305767468) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430134419) (lf 828753601303609382) (lf 14430134419) (lf 14430134419)) (node (lf 139104664330421) (lf 9076897043945958047764) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10551960965571011592206) (lf 1008913531800387648) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 2056347) (lf 9298023804341949300790) (lf 2056347) (lf 2056347)) (node (lf 1827019) (lf 1107993270875504708) (lf 1827019) (lf 1827019)) (node (lf 211114689265760) (lf 8560226089090658467876) (lf 211114689265760) (lf 211114689265760)))) (node (node (node (lf 13221601413) (lf 3260741) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 1144024264971190288) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512007) (lf 891797947497889800) (lf 13490512007) (lf 13490512007)) (node (lf 7852597349) (lf 8560036922513145774088) (lf 7852597349) (lf 7852597349))) (node (node (lf 918828891447050372) (lf 3211639) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 106114751783085) (lf 9371756724247253647390) (lf 106114751783085) (lf 106114751783085)) (node (lf 130306155323533) (lf 882790749048438804) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127590605) (lf 6789077437138304417806) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3691241495) (lf 918828887084204067) (lf 3691241495) (lf 3691241495)) (node (lf 135802102669463) (lf 100067235512366) (lf 135802102669463) (lf 135802102669463)) (node (lf 16443482325) (lf 1107976778201088038) (lf 16443482325) (lf 16443482325)) (node (lf 16577781943) (lf 6789194535126662774806) (lf 16577781943) (lf 16577781943))) (node (node (lf 123158188507292) (lf 13691805772) (lf 123158188507292) (lf 123158188507292)) (node (lf 12685058221) (lf 7896107289032050409536) (lf 12685058221) (lf 12685058221)) (node (lf 6241820701) (lf 1130537660848177232) (lf 6241820701) (lf 6241820701)) (node (lf 3195149) (lf 8560118003799113007142) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10134560903) (lf 3391829) (lf 10134560903) (lf 10134560903)) (node (lf 103915728511117) (lf 7084324429206577840156) (lf 103915728511117) (lf 103915728511117)) (node (lf 12101532526851584983048) (lf 666609718919331852) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 15369543845) (lf 8560172030501967134728) (lf 15369543845) (lf 15369543845))) (node (node (lf 10671480967) (lf 107213926793232) (lf 10671480967) (lf 10671480967)) (node (lf 1482805) (lf 7896125284738862252062) (lf 1482805) (lf 1482805)) (node (lf 16040681671) (lf 792718756635082774) (lf 16040681671) (lf 16040681671)) (node (lf 140203773485231) (lf 9076861011850404134926) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 963870386419851398) (lf 963877534318641198) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362543159) (lf 139649654702126) (lf 4362543159) (lf 4362543159)) (node (lf 14967038151) (lf 1071953478740197424) (lf 14967038151) (lf 14967038151)) (node (lf 135256306679992) (lf 8781695096670051434518) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 125905692565637) (lf 1135030262339436640) (lf 125905692565637) (lf 125905692565637)) (node (lf 8523341855) (lf 9298077857433082495048) (lf 8523341855) (lf 8523341855)) (node (lf 6510338135) (lf 5239505895649074839560) (lf 6510338135) (lf 6510338135)) (node (lf 3522841) (lf 7305793459875714990136) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1204357) (lf 3391789) (lf 9076843027138708570180) (lf 1204357)) (node (lf 7046750245) (lf 783720896249823248) (lf 7046750245) (lf 7046750245)) (node (lf 565315) (lf 139652204838996) (lf 565315) (lf 565315)) (node (lf 1843409) (lf 6124985639985762959368) (lf 1843409) (lf 1843409))) (node (node (lf 109960357789828) (lf 3162467) (lf 109960357789828) (lf 109960357789828)) (node (lf 97318524510375) (lf 7527136358968959959068) (lf 97318524510375) (lf 97318524510375)) (node (lf 15638012041) (lf 1130485979371716622) (lf 15638012041) (lf 15638012041)) (node (lf 16577781927) (lf 6493893502061884063756) (lf 16577781927) (lf 16577781927))) (node (node (lf 1543675923) (lf 819744752848519196) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 98967589650476) (lf 101716973625493) (lf 101716973625493)) (node (lf 12396644407632368042000) (lf 1130511269615927332) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 13724936101522781667380) (lf 7674674278363839266836) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 10478164998020038606868) (lf 918834390481076278) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548459) (lf 9298113875234985246772) (lf 1548459) (lf 1548459)) (node (lf 1007709) (lf 891820488761327684) (lf 1007709) (lf 1007709)) (node (lf 69826975227999) (lf 8781478931584518651940) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 1409392645) (lf 3391803) (lf 9076870070726705397868) (lf 1409392645)) (node (lf 7046897673) (lf 918834384642424848) (lf 7046897673) (lf 7046897673)) (node (lf 117111747289221) (lf 698140414741495816) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925351) (lf 9076473698983914684424) (lf 1925351) (lf 1925351))) (node (node (lf 81000833945388945089052676) (lf 3244399) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 139648446742556) (lf 1450033) (lf 1450033)) (node (lf 59929625468997) (lf 1071941932995690510) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943787) (lf 8707610877302113878028) (lf 16040943787) (lf 16040943787))) (node (node (lf 117110136283283) (lf 954852741804097566) (lf 117110136283283) (lf 117110136283283)) (node (lf 30239992635415) (lf 9371900847131911159852) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327135043605) (lf 891803996086911014) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826975031351) (lf 7231862349700968775702) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12819095703) (lf 1144019869408149568) (lf 12819095703) (lf 12819095703)) (node (lf 4362575901) (lf 8265060179407863906358) (lf 4362575901) (lf 4362575901)) (node (lf 2056403) (lf 1130531063107223622) (lf 2056403) (lf 2056403)) (node (lf 3187075) (lf 9076734923155465437220) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7231862348606289805445) (lf 3227975) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90671650296583557193433100) (lf 14227767312) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8486466154191170060422) (lf 1044920334828765192) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693605) (lf 7305703361494888349704) (lf 7315693605) (lf 7315693605))) (node (node (lf 1171471) (lf 3309943) (lf 1171471) (lf 1171471)) (node (lf 105564995961004) (lf 8264961087021922041886) (lf 105564995961004) (lf 105564995961004)) (node (lf 8707854109071898132676) (lf 1130517865612050452) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135037413930598604) (lf 7231862345302922264590) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 84023517546408279781031942) (lf 963877534184423468) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135801968320663) (lf 7896107279136445759534) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443416725) (lf 828759096714264624) (lf 16443416725) (lf 16443416725)) (node (lf 140204310192311) (lf 7674674279463350894614) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 319523) (lf 14228676692) (lf 319523) (lf 319523)) (node (lf 16980091053) (lf 9298077853035035983936) (lf 16980091053) (lf 16980091053)) (node (lf 15101305045) (lf 1071984265065775208) (lf 15101305045) (lf 15101305045)) (node (lf 3326223) (lf 7674674293757002055728) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11208351879) (lf 3539285) (lf 11208351879) (lf 11208351879)) (node (lf 130304812884109) (lf 94568469331996) (lf 130304812884109) (lf 130304812884109)) (node (lf 128106595147973) (lf 792718755963994124) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986815079) (lf 7674737322161552801800) (lf 7986815079) (lf 7986815079))) (node (node (lf 9346855575561) (lf 107214597963792) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325255864357) (lf 116558836432926) (lf 64325255864357) (lf 64325255864357)) (node (lf 16040648847) (lf 936833944711200790) (lf 16040648847) (lf 16040648847)) (node (lf 16040911023) (lf 8707538824106122330132) (lf 16040911023) (lf 16040911023))) (node (node (lf 3825377289) (lf 13087653934) (lf 3825377289) (lf 3825377289)) (node (lf 466997) (lf 9371765743541136310324) (lf 466997) (lf 466997)) (node (lf 16577650839) (lf 882806692436803640) (lf 16577650839) (lf 16577650839)) (node (lf 2072827) (lf 6789149506826970382372) (lf 2072827) (lf 2072827))) (node (node (lf 1026915284114751620) (lf 16912769148) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 17114341567) (lf 123158724870216) (lf 17114341567) (lf 17114341567)) (node (lf 6376054815) (lf 6493884492663606050824) (lf 6376054815) (lf 6376054815)) (node (lf 3473693) (lf 9076680890955053170744) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204359) (lf 3244337) (lf 8781587036667273412678) (lf 1204359)) (node (lf 3825524745) (lf 11543085072) (lf 3825524745) (lf 3825524745)) (node (lf 1663171) (lf 139652339056726) (lf 1663171) (lf 1663171)) (node (lf 827459) (lf 7674512142180183867400) (lf 827459) (lf 827459))) (node (node (lf 9597722763) (lf 3178857) (lf 9597722763) (lf 9597722763)) (node (lf 97318524477583) (lf 109961632350236) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679563) (lf 792718756098211854) (lf 1679563) (lf 1679563)) (node (lf 7047274569) (lf 6493920523659648335884) (lf 7047274569) (lf 7047274569))) (node (node (lf 12013723795) (lf 963859940924637212) (lf 12013723795) (lf 12013723795)) (node (lf 134702322458773) (lf 7527136367765052981292) (lf 134702322458773) (lf 134702322458773)) (node (lf 123159329734856) (lf 1130517866685792292) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443662517) (lf 8560172037099036901396) (lf 16443662517) (lf 16443662517))) (node (node (lf 12684861589) (lf 1008913531129298998) (lf 12684861589) (lf 12684861589)) (node (lf 1564843) (lf 138550545711156) (lf 1564843) (lf 1564843)) (node (lf 679963) (lf 1044942876092203076) (lf 679963) (lf 679963)) (node (lf 1148555360443678910) (lf 8560172045895129923620) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 4630683653) (lf 3408193) (lf 4630683653) (lf 4630683653)) (node (lf 11611234443) (lf 1008911876090232848) (lf 11611234443) (lf 11611234443)) (node (lf 8412670170696942895236) (lf 747682759421771784) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 7305649318299359805448) (lf 1990891) (lf 1990891))) (node (node (lf 112710479093899) (lf 3342703) (lf 112710479093899) (lf 112710479093899)) (node (lf 4362477615) (lf 9371720695450234617886) (lf 4362477615) (lf 4362477615)) (node (lf 100344827939109294114947084) (lf 698140415546802196) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792233005) (lf 7674674273965792755724) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 810733704834072708) (lf 10940039198) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 93696104730989123407855638) (lf 138550008840236) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308434414017740820) (lf 1044926383417786406) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 13798732086115580952630) (lf 8707601875600417259542) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 8191210140077751713934) (lf 954873083104755784) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389107765) (lf 9371900852629469298742) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956932425629850) (lf 1130534361642156102) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3318163) (lf 9076861023945032040484) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617319431) (lf 3457353) (lf 2617319431) (lf 2617319431)) (node (lf 90673421238059478307602444) (lf 15033171984) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 40136939708425) (lf 1071941932593037320) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443580645) (lf 7305739390291907379208) (lf 16443580645) (lf 16443580645))) (node (node (lf 9961376916589078724614) (lf 3391869) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 3691421747) (lf 8265006123018195828766) (lf 3691421747) (lf 3691421747)) (node (lf 8707854107422429315212) (lf 1130533258775068692) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298226494919463764140) (lf 8781388847497343172622) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 100615985488007) (lf 1135001675037114412) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076626847213796245654) (lf 8265060175009817395246) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002017000365523092) (lf 891809493645049904) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896633) (lf 7674728322658879438870) (lf 16577896633) (lf 16577896633))) (node (node (lf 1368227) (lf 1008923977362178134) (lf 1368227) (lf 1368227)) (node (lf 4362592303) (lf 117660629778496) (lf 4362592303) (lf 4362592303)) (node (lf 14832804045) (lf 1130534364192292972) (lf 14832804045) (lf 14832804045)) (node (lf 3457297) (lf 9076626843361478115376) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13356032135) (lf 3490135) (lf 13356032135) (lf 13356032135)) (node (lf 8707709974640019669132) (lf 7084360458003596869660) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15638012103) (lf 882790748511567884) (lf 15638012103) (lf 15638012103)) (node (lf 7449927751) (lf 9076689871766028861448) (lf 7449927751) (lf 7449927751))) (node (node (lf 44531361898505) (lf 117660831105040) (lf 44531361898505) (lf 44531361898505)) (node (lf 93091568025198314593337380) (lf 9371909846634584522782) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1071971074081079438) (lf 1130533258909286422) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7986913395) (lf 7231862348601457147924) (lf 7986913395) (lf 7986913395))) (node (node (lf 153935386165256) (lf 864790095440904244) (lf 153935386165256) (lf 153935386165256)) (node (lf 12953526455) (lf 105565196386356) (lf 12953526455) (lf 12953526455)) (node (lf 14430150857) (lf 936849887965347896) (lf 14430150857) (lf 14430150857)) (node (lf 8389566573) (lf 8560036937906308562980) (lf 8389566573) (lf 8389566573))) (node (node (lf 3691372583) (lf 1144052854756982908) (lf 3691372583) (lf 3691372583)) (node (lf 12819226783) (lf 7896161338824648720460) (lf 12819226783) (lf 12819226783)) (node (lf 15101321375) (lf 8707493781512778776584) (lf 15101321375) (lf 15101321375)) (node (lf 3408159) (lf 9076861034940148318264) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 90119) (lf 3227941) (lf 9076689904751377694788) (lf 90119)) (node (lf 1035927981531652258) (lf 918820090991050768) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 11806208975238779568176) (lf 123158993305676) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1826975) (lf 6789041405042750504968) (lf 1826975) (lf 1826975))) (node (node (lf 139273) (lf 3318163) (lf 139273) (lf 139273)) (node (lf 61026184060943) (lf 98966515908636) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912455598217) (lf 1130517865075179532) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577798375) (lf 9076734907762302648328) (lf 16577798375) (lf 16577798375))) (node (node (lf 44533509398537) (lf 138549404860432) (lf 44533509398537) (lf 44533509398537)) (node (lf 101716973740181) (lf 7084333445201925619756) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750395977) (lf 747687708499165220) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880243) (lf 7674593213570546450452) (lf 16577880243) (lf 16577880243))) (node (node (lf 1286299) (lf 1008905283517022260) (lf 1286299) (lf 1286299)) (node (lf 1007677) (lf 9298059832039456702516) (lf 1007677) (lf 1007677)) (node (lf 1843413) (lf 1130533261190987832) (lf 1843413) (lf 1843413)) (node (lf 1139548161054703836) (lf 7674638258362913259556) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1597579) (lf 3522869) (lf 9076843028238220197958) (lf 1597579)) (node (lf 7046832165) (lf 11677319184) (lf 7046832165) (lf 7046832165)) (node (lf 97926090784102505085681668) (lf 138002668584987) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 942147) (lf 6789077433839769534472) (lf 942147) (lf 942147))) (node (node (lf 1155085) (lf 3195245) (lf 1155085) (lf 1155085)) (node (lf 131403384971407) (lf 7896161312436369653788) (lf 131403384971407) (lf 131403384971407)) (node (lf 1679437) (lf 1130512367651176462) (lf 1679437) (lf 1679437)) (node (lf 128108541542600) (lf 6789140486433576091660) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 29139004465171) (lf 1144021518205829148) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857884217955877012) (lf 109962706092076) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309199059) (lf 1107975678689460260) (lf 16309199059) (lf 16309199059)) (node (lf 16443547829) (lf 9002947938064399990804) (lf 16443547829) (lf 16443547829))) (node (node (lf 8117414155484147122316) (lf 954868685058244672) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056371) (lf 7822284278442500816950) (lf 2056371) (lf 2056371)) (node (lf 2056413) (lf 1130534361507938372) (lf 2056413) (lf 2056413)) (node (lf 8523849793) (lf 8560181053094384680996) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 13221568645) (lf 3178821) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 1008916274136809488) (lf 1417261) (lf 1417261)) (node (lf 12027736550504384708614) (lf 1130504670667014152) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8929278100447367282850) (lf 6789149491433807593480) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112711552966797) (lf 3277173) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737416605713) (lf 7896017198347805163550) (lf 35737416605713) (lf 35737416605713)) (node (lf 130306155323589) (lf 792718756500865044) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639757) (lf 6493920524759159963662) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 954862087519248516) (lf 878297596391964716) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105015777091751) (lf 9371756733043346669614) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704470319301) (lf 1130534359494672422) (lf 134704470319301) (lf 134704470319301)) (node (lf 17114783959) (lf 7674593214670058078230) (lf 17114783959) (lf 17114783959))) (node (node (lf 12886196380) (lf 1008918479804039244) (lf 12886196380) (lf 12886196380)) (node (lf 12953559213) (lf 138550679928886) (lf 12953559213) (lf 12953559213)) (node (lf 6510321693) (lf 1062963871671484496) (lf 6510321693) (lf 6510321693)) (node (lf 3547567) (lf 8707655927592038826022) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764917767) (lf 3211601) (lf 4764917767) (lf 4764917767)) (node (lf 103915728511141) (lf 9297870667660967264284) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535120437257) (lf 1130538755527983112) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 9076626821371245559816) (lf 15906676901) (lf 15906676901))) (node (node (lf 10671480971) (lf 3277185) (lf 10671480971) (lf 10671480971)) (node (lf 16308953267) (lf 109961766567966) (lf 16308953267) (lf 16308953267)) (node (lf 14027382927) (lf 1130538756333289492) (lf 14027382927) (lf 14027382927)) (node (lf 1648386740300103726) (lf 6789194530728616263694) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 963857191810515078) (lf 864786796906020910) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3825655861) (lf 123156980039726) (lf 3825655861) (lf 3825655861)) (node (lf 12618104422856248672278) (lf 1130531061630828592) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443580601) (lf 8560226081394077073430) (lf 16443580601) (lf 16443580601))) (node (node (lf 88255274414894044026257412) (lf 1144031966183538774) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341879) (lf 139650862661696) (lf 8523341879) (lf 8523341879)) (node (lf 16980353181) (lf 1130537662861443182) (lf 16980353181) (lf 16980353181)) (node (lf 3424537) (lf 8560181059691454447664) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 9002947964452679057476) (lf 77978150488493595035746308)) (node (lf 3288653861) (lf 819741997224149008) (lf 3288653861) (lf 3288653861)) (node (lf 12953559217) (lf 117661971955796) (lf 12953559217) (lf 12953559217)) (node (lf 1585320401457348688) (lf 9076437670186895654920) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 9195012228) (lf 3473761) (lf 9195012228) (lf 9195012228)) (node (lf 91277957880799342247591950) (lf 8264961085922410414108) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 15638077641) (lf 1130533258238197772) (lf 15638077641) (lf 15638077641)) (node (lf 16040911047) (lf 9076861008551869251592) (lf 16040911047) (lf 16040911047))) (node (node (lf 10035389090457605750792) (lf 878296495806578716) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 134702322573461) (lf 7379508371979579588652) (lf 134702322573461) (lf 134702322573461)) (node (lf 12396644407632368042000) (lf 828752501791981604) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 68727329169461) (lf 9002803822876323872788) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1286173) (lf 1135006073083625524) (lf 1286173) (lf 1286173)) (node (lf 94905178124558540946620442) (lf 7896161325630509187124) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778333) (lf 1130537659237564472) (lf 778333) (lf 778333)) (node (lf 9335178535360133824700) (lf 7305739405685070168100) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1089541) (lf 3506487) (lf 9076843033735778336848) (lf 1089541)) (node (lf 3825606665) (lf 1144013269854748688) (lf 3825606665) (lf 3825606665)) (node (lf 117111747322053) (lf 1130481580922486792) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990885) (lf 8559964864919107715080) (lf 1990885) (lf 1990885))) (node (node (lf 42334217707533) (lf 3342701) (lf 42334217707533) (lf 42334217707533)) (node (lf 8781505959783715651750) (lf 117658213859356) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928820162629) (lf 1130531059349127182) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 8560027917512914272268) (lf 15906726091) (lf 15906726091))) (node (node (lf 29139004465157) (lf 810737553727979550) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339772698647) (lf 112161729380396) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309182611) (lf 1130504672680280102) (lf 16309182611) (lf 16309182611)) (node (lf 9298262528114529304756) (lf 6125057705276382412822) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10551960982613777399830) (lf 12886237248) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9224227824150015983770) (lf 7896107283534492270646) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056415) (lf 1130538759554515012) (lf 2056415) (lf 2056415)) (node (lf 211114689265728) (lf 8707800041680603316260) (lf 211114689265728) (lf 211114689265728)))) (node (node (node (lf 11074183301) (lf 3293509) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416805) (lf 954875276826345488) (lf 59926672416805) (lf 59926672416805)) (node (lf 15503909063) (lf 1130512367248523272) (lf 15503909063) (lf 15503909063)) (node (lf 7047258181) (lf 8707610875103090622472) (lf 7047258181) (lf 7047258181))) (node (node (lf 918828892453707914) (lf 3228023) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 105564995961004) (lf 7084369466302363254814) (lf 105564995961004) (lf 105564995961004)) (node (lf 130306960629957) (lf 891797948303196180) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127590573) (lf 6125057700878335901710) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5838725143) (lf 918828892922937388) (lf 5838725143) (lf 5838725143)) (node (lf 100617327796375) (lf 8265006131814288850990) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832803989) (lf 1130538757541249062) (lf 14832803989) (lf 14832803989)) (node (lf 16577650871) (lf 9076590800270807924758) (lf 16577650871) (lf 16577650871))) (node (node (lf 15033958558) (lf 1135019269370642508) (lf 15033958558) (lf 15033958558)) (node (lf 12685058205) (lf 109964048269376) (lf 12685058205) (lf 12685058205)) (node (lf 8389369933) (lf 1130538760359821392) (lf 8389369933) (lf 8389369933)) (node (lf 3244301) (lf 8560226090190170095654) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208302727) (lf 3424597) (lf 11208302727) (lf 11208302727)) (node (lf 130304007577741) (lf 7379472334386467536924) (lf 130304007577741) (lf 130304007577741)) (node (lf 12101532530700077006856) (lf 738675560435449868) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 9003074085041038983332) (lf 8707745983091911983112) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11745222791) (lf 95668450738192) (lf 11745222791) (lf 11745222791)) (node (lf 29140480991253) (lf 112160789856286) (lf 29140480991253) (lf 29140480991253)) (node (lf 13624729743) (lf 828747553654112278) (lf 13624729743) (lf 13624729743)) (node (lf 16040943791) (lf 6051207677487115059220) (lf 16040943791) (lf 16040943791))) (node (node (lf 1543675913) (lf 1008901984982138926) (lf 1543675913) (lf 1543675913)) (node (lf 466999) (lf 7084369478396991160372) (lf 466999) (lf 466999)) (node (lf 14967038103) (lf 1098975076504469552) (lf 14967038103) (lf 14967038103)) (node (lf 2056315) (lf 9076843001849941131286) (lf 2056315) (lf 2056315))) (node (node (lf 125906229436549) (lf 1135030264486920288) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575607) (lf 116561655005256) (lf 12953575607) (lf 12953575607)) (node (lf 8523620447) (lf 5460866824533992112136) (lf 8523620447) (lf 8523620447)) (node (lf 3375389) (lf 7674728341350577111096) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335429) (lf 3457325) (lf 9076861041537218084932) (lf 1335429)) (node (lf 3825606695) (lf 864785690750451728) (lf 3825606695) (lf 3825606695)) (node (lf 581699) (lf 9372081013107238862932) (lf 581699) (lf 581699)) (node (lf 843877) (lf 6789068426640514777096) (lf 843877) (lf 843877))) (node (node (lf 13422895238) (lf 3195235) (lf 13422895238) (lf 13422895238)) (node (lf 97318524510351) (lf 7822284264148849655836) (lf 97318524510351) (lf 97318524510351)) (node (lf 8560226109437932765320) (lf 738675560569667598) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15503777959) (lf 6789041407241773760524) (lf 15503777959) (lf 15503777959))) (node (node (lf 10134659219) (lf 864780749122306076) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025317) (lf 9371756731943835041836) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027432137) (lf 891802896575283236) (lf 14027432137) (lf 14027432137)) (node (lf 13724904574675183108148) (lf 8707691946493453205524) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10478164998020038606860) (lf 954863187500105782) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548443) (lf 9371900851529957670964) (lf 1548443) (lf 1548443)) (node (lf 778323) (lf 1130512371275055172) (lf 778323) (lf 778323)) (node (lf 69826975227967) (lf 9076626836764408348708) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 2483134469) (lf 3506491) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 12214255632) (lf 1400875) (lf 1400875)) (node (lf 8412670172896167502018) (lf 1130485978969063432) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990887) (lf 6125057697579801018376) (lf 1990887) (lf 1990887))) (node (node (lf 81000834017446539126980612) (lf 3260783) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719405) (lf 9372080982320913285148) (lf 3288719405) (lf 3288719405)) (node (lf 59928551661581) (lf 1130534357884059662) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 6789194529629104635916) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516339626117) (lf 963859941058854942) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424633159703) (lf 117659287601196) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262509879364) (lf 1130512369261789222) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13798732086116386390070) (lf 7305649325995941199894) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 14966579351) (lf 918844280247222307) (lf 14966579351) (lf 14966579351)) (node (lf 8389140541) (lf 112162400469046) (lf 8389140541) (lf 8389140541)) (node (lf 1728667) (lf 1062958374113345606) (lf 1728667) (lf 1728667)) (node (lf 3195139) (lf 8707908128071660404772) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1105927) (lf 3260743) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307651620) (lf 1144030862041055248) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1646665) (lf 1130531058946473992) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 7674638242969750470664) (lf 7852564549) (lf 7852564549))) (node (node (lf 25839664226315) (lf 3449251) (lf 25839664226315) (lf 25839664226315)) (node (lf 12886352046) (lf 100066161770526) (lf 12886352046) (lf 12886352046)) (node (lf 8117504253868195217548) (lf 1044920335634071572) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135037413930598572) (lf 7305649321597894688782) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 100615985488019) (lf 1008900885470511148) (lf 100615985488019) (lf 100615985488019)) (node (lf 7010591510958326464662) (lf 109962840309806) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134705007206597) (lf 1130504673351368752) (lf 134705007206597) (lf 134705007206597)) (node (lf 9372058511608756486326) (lf 8560117995003019984918) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 352291) (lf 1135023665269669972) (lf 352291) (lf 352291)) (node (lf 16980091037) (lf 116561118134336) (lf 16980091037) (lf 16980091037)) (node (lf 15101305037) (lf 1130534363923857512) (lf 15101305037) (lf 15101305037)) (node (lf 3375377) (lf 8560118009296671146032) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355835527) (lf 3359063) (lf 13355835527) (lf 13355835527)) (node (lf 6936768500368374268044) (lf 9371720694350722990108) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 110514274869385) (lf 1130500272888872972) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274567) (lf 8560181037701221892104) (lf 7047274567) (lf 7047274567))) (node (node (lf 26939175854093) (lf 105564055535632) (lf 26939175854093) (lf 26939175854093)) (node (lf 64325255864341) (lf 9371900839435329765406) (lf 64325255864341) (lf 64325255864341)) (node (lf 16040845455) (lf 1130517865746268182) (lf 16040845455) (lf 16040845455)) (node (lf 17114718383) (lf 9002686729286012026900) (lf 17114718383) (lf 17114718383))) (node (node (lf 1261038683465875464) (lf 1135002774548742190) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 532537) (lf 7379562419573154644020) (lf 532537) (lf 532537)) (node (lf 135804116066455) (lf 1130511270958104632) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089211) (lf 7231871364596804927524) (lf 2089211) (lf 2089211))) (node (node (lf 1026919682161262724) (lf 16913031292) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12819292335) (lf 138551887888456) (lf 12819292335) (lf 12819292335)) (node (lf 8523603999) (lf 6789032397843495747592) (lf 8523603999) (lf 8523603999)) (node (lf 3490077) (lf 7674737348549831868472) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335431) (lf 3375413) (lf 9002947965552190685254) (lf 1335431)) (node (lf 7046897703) (lf 1144008871808172048) (lf 7046897703) (lf 7046897703)) (node (lf 1728707) (lf 138553498501216) (lf 1728707) (lf 1728707)) (node (lf 827427) (lf 8559955857719852957704) (lf 827427) (lf 827427))) (node (node (lf 11476770955) (lf 3211625) (lf 11476770955) (lf 11476770955)) (node (lf 131403519221927) (lf 7822338307344378200092) (lf 131403519221927) (lf 131403519221927)) (node (lf 15772262603) (lf 1130500273023090702) (lf 15772262603) (lf 15772262603)) (node (lf 7047258185) (lf 6789068428839538032652) (lf 7047258185) (lf 7047258185))) (node (node (lf 14161207443) (lf 10940022812) (lf 14161207443) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 8265006130714777223212) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728595) (lf 1044925283906158628) (lf 1728595) (lf 1728595)) (node (lf 139104664576181) (lf 9076680871163843870740) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14832345237) (lf 12215148598) (lf 14832345237) (lf 14832345237)) (node (lf 1564827) (lf 139650057355316) (lf 1564827) (lf 1564827)) (node (lf 104576584825608356753915930) (lf 1130531062973005892) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1148555360443547838) (lf 8707745998485074772004) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 4630814725) (lf 3440961) (lf 4630814725) (lf 4630814725)) (node (lf 15772000427) (lf 12885426192) (lf 15772000427) (lf 15772000427)) (node (lf 8412670172895966150788) (lf 1130494775062216712) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 7674584199774221926408) (lf 1925315) (lf 1925315))) (node (node (lf 112711552835723) (lf 3482023) (lf 112711552835723) (lf 112711552835723)) (node (lf 3288719377) (lf 7895990176750040891422) (lf 3288719377) (lf 3288719377)) (node (lf 114912724082885) (lf 738675560972320788) (lf 114912724082885) (lf 114912724082885)) (node (lf 13429788191944845590572) (lf 8707691942095406694412) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 954848892909928580) (lf 13087522846) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 93696104703966975552176150) (lf 139649520484396) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12544308438262509764628) (lf 1130531060959739942) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 17114783987) (lf 9076536757075279380502) (lf 17114783987) (lf 17114783987))) (node (node (lf 12953313437) (lf 13423108168) (lf 12953313437) (lf 12953313437)) (node (lf 4094009373) (lf 117659958689846) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 1130537660177088582) (lf 1810525) (lf 1810525)) (node (lf 3326211) (lf 6789194543922755797030) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764803079) (lf 3162443) (lf 4764803079) (lf 4764803079)) (node (lf 97318390292645) (lf 16912449552) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729796874311) (lf 1130534357481406472) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241477) (lf 7674674271766769500168) (lf 15638241477) (lf 15638241477))) (node (node (lf 9961448974183116652550) (lf 3416479) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12282405043) (lf 105563719991326) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898083468) (lf 1071941933398343700) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135037413527748780) (lf 9076536752677232869390) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 118208171532423) (lf 1144008874291871788) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653869361651826838) (lf 112161863598126) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761367) (lf 1130512369932877872) (lf 1761367) (lf 1761367)) (node (lf 2023657) (lf 8560172038198548529174) (lf 2023657) (lf 2023657))) (node (node (lf 1400995) (lf 14362632278) (lf 1400995) (lf 1400995)) (node (lf 4362592287) (lf 9298122889031309770816) (lf 4362592287) (lf 4362592287)) (node (lf 16980353237) (lf 1099008061853302892) (lf 16980353237) (lf 16980353237)) (node (lf 3522833) (lf 7305793455477668479024) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7305658333200028598407) (lf 3539287) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1433647) (lf 7379508363183486566428) (lf 1433647) (lf 1433647)) (node (lf 13490512009) (lf 1130511268005314572) (lf 13490512009) (lf 13490512009)) (node (lf 7986798663) (lf 8560226073697495678984) (lf 7986798663) (lf 7986798663))) (node (node (lf 44533509398543) (lf 123156241842192) (lf 44533509398543) (lf 44533509398543)) (node (lf 93091568025198314593337364) (lf 123155906297886) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1071978771065159822) (lf 1130534358420930582) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16577896691) (lf 7674584206371291693076) (lf 16577896691) (lf 16577896691))) (node (node (lf 153935386148872) (lf 900818892459933748) (lf 153935386148872) (lf 153935386148872)) (node (lf 12953526453) (lf 9371810779537410097204) (lf 12953526453) (lf 12953526453)) (node (lf 1761493) (lf 1130517868027969592) (lf 1761493) (lf 1761493)) (node (lf 68727329366077) (lf 8707610890496253411364) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 88859811120685952352403462) (lf 810733698323546128) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 17114325167) (lf 8265096220299510841420) (lf 17114325167) (lf 17114325167)) (node (lf 1827031) (lf 9076428662987640897544) (lf 1827031) (lf 1827031)) (node (lf 3440927) (lf 7674737355146901635140) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 286727) (lf 3309861) (lf 8560226106682844512324) (lf 286727)) (node (lf 1035923583015338118) (lf 954848888546885648) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12953575609) (lf 9298167931624653324364) (lf 12953575609) (lf 12953575609)) (node (lf 17114587295) (lf 7674485120582419595272) (lf 17114587295) (lf 17114587295))) (node (node (lf 4899086345) (lf 3375457) (lf 4899086345) (lf 4899086345)) (node (lf 61026049777679) (lf 9297969746852769595420) (lf 61026049777679) (lf 61026049777679)) (node (lf 15638012101) (lf 1044920335097200652) (lf 15638012101) (lf 15638012101)) (node (lf 15638257863) (lf 8707908112678497615880) (lf 15638257863) (lf 15638257863))) (node (node (lf 10035244958226898321416) (lf 139648916504592) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 134702591025331) (lf 7527055302971760164908) (lf 134702591025331) (lf 134702591025331)) (node (lf 44535388905489) (lf 1130494776941264932) (lf 44535388905489) (lf 44535388905489)) (node (lf 16309182643) (lf 9002758786880050085908) (lf 16309182643) (lf 16309182643))) (node (node (lf 1302683) (lf 1008913530995081268) (lf 1302683) (lf 1302683)) (node (lf 516147) (lf 9371846808334429126708) (lf 516147) (lf 516147)) (node (lf 1745097) (lf 1071957876786708536) (lf 1745097) (lf 1745097)) (node (lf 1139548161054703804) (lf 8560081973902582349860) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1335443) (lf 3359031) (lf 9076861042636729712710) (lf 1335443)) (node (lf 3825508361) (lf 900818886352863248) (lf 3825508361) (lf 3825508361)) (node (lf 97926681079912863791333380) (lf 698134917183275016) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106994141370981130044981282) (lf 7231799291609604079624) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 24740957888523) (lf 3244397) (lf 24740957888523) (lf 24740957888523)) (node (lf 131404458746023) (lf 8265096193911231774748) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535388921925) (lf 936833944174329870) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449976939) (lf 7231862344203410636812) (lf 7449976939) (lf 7449976939))) (node (node (lf 3557007381) (lf 774708756708950046) (lf 3557007381) (lf 3557007381)) (node (lf 9002857885867424645268) (lf 7822338316140471222316) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295916691) (lf 792724804284579878) (lf 14295916691) (lf 14295916691)) (node (lf 16443416757) (lf 8707908119275567382548) (lf 16443416757) (lf 16443416757))) (node (node (lf 1302559) (lf 963875884313002048) (lf 1302559) (lf 1302559)) (node (lf 1400987) (lf 8265006136212335362102) (lf 1400987) (lf 1400987)) (node (lf 1810587) (lf 1098986071620747332) (lf 1810587) (lf 1810587)) (node (lf 8523620417) (lf 8707755005684329529380) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 10000375941) (lf 3195205) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 13422362640) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430052551) (lf 882790748243132424) (lf 14430052551) (lf 14430052551)) (node (lf 1876069) (lf 7305658325498614562824) (lf 1876069) (lf 1876069))) (node (node (lf 774704907278172292) (lf 3309941) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4362477585) (lf 98966650126366) (lf 4362477585) (lf 4362477585)) (node (lf 114912724033677) (lf 828747553519894548) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639725) (lf 6051207674188580175886) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1237015) (lf 810742501865848876) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 7896026214343152943150) (lf 101717107859607) (lf 101717107859607)) (node (lf 117112149942421) (lf 1098969578946330662) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783927) (lf 8560036930209727168534) (lf 17114783927) (lf 17114783927))) (node (node (lf 15033680028) (lf 13690830883) (lf 15033680028) (lf 15033680028)) (node (lf 12953559197) (lf 139650191573046) (lf 12953559197) (lf 12953559197)) (node (lf 6241820749) (lf 1130533262801600592) (lf 6241820749) (lf 6241820749)) (node (lf 3383707) (lf 9076590809066900946982) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4765048839) (lf 3244369) (lf 4765048839) (lf 4765048839)) (node (lf 97318390243469) (lf 9371657643955939688476) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259970569) (lf 698136016963354636) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 7305793433487435923464) (lf 16443547845) (lf 16443547845))) (node (node (lf 11745222795) (lf 89620666875920) (lf 11745222795) (lf 11745222795)) (node (lf 16308920467) (lf 9371846796239801221150) (lf 16308920467) (lf 16308920467)) (node (lf 16040845521) (lf 738675561106538518) (lf 16040845521) (lf 16040845521)) (node (lf 1648386740300070958) (lf 7674638246268285353998) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 963870386419851410) (lf 918829992434565166) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 3825655861) (lf 9298167915131978907694) (lf 3825655861) (lf 3825655861)) (node (lf 14430134471) (lf 1062946279485440048) (lf 14430134471) (lf 14430134471)) (node (lf 2007225) (lf 8707800033984021921814) (lf 2007225) (lf 2007225))) (node (node (lf 99517413499013) (lf 15033720928) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228243487) (lf 7822338331533634011208) (lf 4228243487) (lf 4228243487)) (node (lf 9298167940976408625308) (lf 1130538762373087342) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3473689) (lf 8560226095687728234544) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1106053) (lf 3227943) (lf 9076734940747651481668) (lf 1106053)) (node (lf 3825524773) (lf 864777994168942608) (lf 3825524773) (lf 3825524773)) (node (lf 12953526449) (lf 123159530176596) (lf 12953526449) (lf 12953526449)) (node (lf 1843423) (lf 5534689829625983565832) (lf 1843423) (lf 1843423))) (node (node (lf 109960357789828) (lf 3514795) (lf 109960357789828) (lf 109960357789828)) (node (lf 91277957943850287122169870) (lf 100066027552796) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027399305) (lf 1098963530625744908) (lf 14027399305) (lf 14027399305)) (node (lf 16040911015) (lf 6051171644292049518604) (lf 16040911015) (lf 16040911015))) (node (node (lf 10035389090457605734408) (lf 783715955829489692) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 103916265447589) (lf 7527082324569524437036) (lf 103916265447589) (lf 103916265447589)) (node (lf 1513254010118275088) (lf 1130504672546062372) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 13724936101522781798484) (lf 7231952420594004721684) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10478020865789331144716) (lf 1144013272338382900) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564861) (lf 8265096207105371308084) (lf 1564861) (lf 1564861)) (node (lf 761939) (lf 1107986673805738040) (lf 761939) (lf 761939)) (node (lf 2089087) (lf 7674674287159932289060) (lf 2089087) (lf 2089087)))) (node (node (node (lf 872488965) (lf 3522871) (lf 9076861048134287851600) (lf 872488965)) (node (lf 7046897713) (lf 864791188308672528) (lf 7046897713) (lf 7046897713)) (node (lf 112713432342661) (lf 698139315229851656) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876163) (lf 8707538817509052563464) (lf 1876163) (lf 1876163))) (node (node (lf 42334217805837) (lf 3162479) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959783715651726) (lf 123155772080156) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535388872717) (lf 1062934733740933134) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 6494001588452941152268) (lf 15906726059) (lf 15906726059))) (node (node (lf 46732801187861) (lf 819744752982736926) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424767508519) (lf 9298077842039919706156) (lf 65424767508519) (lf 65424767508519)) (node (lf 8929188018558074372242) (lf 882796796832153638) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023543) (lf 6493992586751244533782) (lf 2023543) (lf 2023543))) (node (node (lf 10551960982613777399822) (lf 13087801408) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575925) (lf 109963377180726) (lf 4362575925) (lf 4362575925)) (node (lf 1826971) (lf 1130517868967493702) (lf 1826971) (lf 1826971)) (node (lf 211114689036352) (lf 8781587017975575740452) (lf 211114689036352) (lf 211114689036352)))) (node (node (node (lf 13221666949) (lf 3162439) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416781) (lf 13690830864) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430036103) (lf 936833943771676680) (lf 14430036103) (lf 14430036103)) (node (lf 7852630117) (lf 6789194527430081380360) (lf 7852630117) (lf 7852630117))) (node (node (lf 7527046286980775231620) (lf 3252619) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105564995961004) (lf 7527091324072197799966) (lf 105564995961004) (lf 105564995961004)) (node (lf 121509793800333) (lf 1130512368053829652) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307497500845) (lf 6493992582353198022670) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5838921751) (lf 918841537910636588) (lf 5838921751) (lf 5838921751)) (node (lf 135801968418967) (lf 105564793733166) (lf 135801968418967) (lf 135801968418967)) (node (lf 16443416773) (lf 828759092217905179) (lf 16443416773) (lf 16443416773)) (node (lf 140204310421687) (lf 7231952421693516349462) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 15033958556) (lf 1144026466477916236) (lf 15033958556) (lf 15033958556)) (node (lf 16980091061) (lf 7822338327135587500096) (lf 16980091061) (lf 16980091061)) (node (lf 6241755165) (lf 1062977065811017832) (lf 6241755165) (lf 6241755165)) (node (lf 3162383) (lf 8707908129171172032550) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13355786375) (lf 3473749) (lf 13355786375) (lf 13355786375)) (node (lf 103915460010125) (lf 7527046286976412385308) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912455614661) (lf 747682759690207244) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892455) (lf 9002893888271801679880) (lf 1892455) (lf 1892455))) (node (node (lf 11745353871) (lf 98966985670672) (lf 11745353871) (lf 11745353871)) (node (lf 64324987412517) (lf 9298077834343338311710) (lf 64324987412517) (lf 64324987412517)) (node (lf 16040681615) (lf 882790749182656534) (lf 16040681615) (lf 16040681615)) (node (lf 17114718439) (lf 7305586274501646270484) (lf 17114718439) (lf 17114718439))) (node (node (lf 3825393685) (lf 1008913530592428078) (lf 3825393685) (lf 3825393685)) (node (lf 4362543157) (lf 8264961099116549947444) (lf 4362543157) (lf 4362543157)) (node (lf 16577650887) (lf 1107982275759226928) (lf 16577650887) (lf 16577650887)) (node (lf 1024123) (lf 9076861016248450646038) (lf 1024123) (lf 1024123))) (node (node (lf 810742502000967812) (lf 1144037461594194016) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12953575599) (lf 9298113886230101524552) (lf 12953575599) (lf 12953575599)) (node (lf 6510338079) (lf 5534653800828964536328) (lf 6510338079) (lf 6510338079)) (node (lf 3391773) (lf 8560172056890246201400) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597573) (lf 3359023) (lf 8560226107782356140102) (lf 1597573)) (node (lf 3288653833) (lf 900814488306286608) (lf 3288653833) (lf 3288653833)) (node (lf 1614019) (lf 123159664394326) (lf 1614019) (lf 1614019)) (node (lf 876645) (lf 7231790284410349322248) (lf 876645) (lf 876645))) (node (node (lf 13422895236) (lf 3309923) (lf 13422895236) (lf 13422895236)) (node (lf 131403519221931) (lf 7527172387765978988572) (lf 131403519221931) (lf 131403519221931)) (node (lf 1663051) (lf 747682759824424974) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 7674485122781442850828) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12013707411) (lf 918841536836894748) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025301) (lf 7527091331768779194412) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101206733) (lf 1130512369127571492) (lf 15101206733) (lf 15101206733)) (node (lf 13724936101521842143284) (lf 7305793440084505690132) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 85837127663780156267462668) (lf 963870386754863158) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056381) (lf 117659824472116) (lf 2056381) (lf 2056381)) (node (lf 778315) (lf 936856485035114564) (lf 778315) (lf 778315)) (node (lf 115457101795695841518534718) (lf 7305793448880598712356) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 4630618117) (lf 4630618117)) (node (lf 3154485291) (lf 900825483422728208) (lf 3154485291) (lf 3154485291)) (node (lf 7822338331541218279556) (lf 738675560167014408) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 6493992579054663139336) (lf 1892547) (lf 1892547))) (node (node (lf 81000834017453136196747268) (lf 3285391) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 35737416622125) (lf 7527046288075924013086) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939109294114947140) (lf 1098963530759962638) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 7674638245168773726220) (lf 1941613) (lf 1941613))) (node (node (lf 117108525670533) (lf 1008895937332641822) (lf 117108525670533) (lf 117108525670533)) (node (lf 93694038668630720082395158) (lf 123156845821996) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12544200348022960848916) (lf 936839992360697894) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 13798732086116386258998) (lf 7674584207470803320854) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 12819095695) (lf 918844286085726280) (lf 12819095695) (lf 12819095695)) (node (lf 4094074925) (lf 9371864823832450269238) (lf 4094074925) (lf 4094074925)) (node (lf 2056395) (lf 1130533262130511942) (lf 2056395) (lf 2056395)) (node (lf 3219847) (lf 9003056033251550101540) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1006706695) (lf 3293511) (lf 1006706695) (lf 1006706695)) (node (lf 90673421184014633310388236) (lf 1008923970718318608) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535120453701) (lf 1062934733338279944) (lf 44535120453701) (lf 44535120453701)) (node (lf 6778560549) (lf 8560081958509419560968) (lf 6778560549) (lf 6778560549))) (node (node (lf 25840603766799) (lf 3187075) (lf 25840603766799) (lf 25840603766799)) (node (lf 12886352044) (lf 9371765731446508404766) (lf 12886352044) (lf 12886352044)) (node (lf 8707800064226900869260) (lf 1130531059751780372) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1067481769849749676) (lf 7674584203072756809742) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 118208171532435) (lf 11544059948) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651925158) (lf 9298059828740921819182) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510330671253) (lf 882802294390292528) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577896681) (lf 8707691947592964833302) (lf 16577896681) (lf 16577896681))) (node (node (lf 417827) (lf 1135023667417153620) (lf 417827) (lf 417827)) (node (lf 1564735) (lf 9298113881832055013440) (lf 1564735) (lf 1564735)) (node (lf 16980386013) (lf 1130537662458789992) (lf 16980386013) (lf 16980386013)) (node (lf 3408145) (lf 8707691961886615994416) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208417415) (lf 3408215) (lf 11208417415) (lf 11208417415)) (node (lf 8707709976289488486564) (lf 8264925057125391384604) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027399367) (lf 828747552983023628) (lf 14027399367) (lf 14027399367)) (node (lf 7047274535) (lf 8707754990291166740488) (lf 7047274535) (lf 7047274535))) (node (node (lf 44531361898509) (lf 112163272884240) (lf 44531361898509) (lf 44531361898509)) (node (lf 64324987297813) (lf 8265105202209998159902) (lf 64324987297813) (lf 64324987297813)) (node (lf 1071978771065159878) (lf 1044920335768289302) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1144045712696983726) (lf 6493992585651732906004) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 153933104447496) (lf 1144009973803499566) (lf 153933104447496) (lf 153933104447496)) (node (lf 106115288719541) (lf 7527136372163099492404) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798001593970114710) (lf 891813891691561016) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056435) (lf 7305658340891777351716) (lf 2056435) (lf 2056435))) (node (node (lf 8412526040113556504708) (lf 17046986878) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819292319) (lf 139651399532616) (lf 12819292319) (lf 12819292319)) (node (lf 1843423) (lf 7674476113383164837896) (lf 1843423) (lf 1843423)) (node (lf 3522845) (lf 8560226100085774745656) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597575) (lf 3391797) (lf 9076734941847163109446) (lf 1597575)) (node (lf 7046750217) (lf 864786790262095888) (lf 7046750217) (lf 7046750217)) (node (lf 1613893) (lf 139653010145376) (lf 1613893) (lf 1613893)) (node (lf 876647) (lf 8707529810309797806088) (lf 876647) (lf 876647))) (node (node (lf 11476787339) (lf 3228009) (lf 11476787339) (lf 11476787339)) (node (lf 131403519221903) (lf 7896125283639350624284) (lf 131403519221903) (lf 131403519221903)) (node (lf 13758980235) (lf 828747553117241358) (lf 13758980235) (lf 13758980235)) (node (lf 1621353597059760200) (lf 6051207673089068548108) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7748434236364146507923) (lf 13087506460) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759972) (lf 105564659515436) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839167571) (lf 1062939682415673380) (lf 5839167571) (lf 5839167571)) (node (lf 16980549861) (lf 7674737328758622568468) (lf 16980549861) (lf 16980549861))) (node (node (lf 12684861581) (lf 13087719478) (lf 12684861581) (lf 12684861581)) (node (lf 2056383) (lf 9372080995515052818484) (lf 2056383) (lf 2056383)) (node (lf 1827037) (lf 1062957274601717828) (lf 1827037) (lf 1827037)) (node (lf 1148555359906676926) (lf 8781532974780047196196) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 9463472261) (lf 3506497) (lf 9463472261) (lf 9463472261)) (node (lf 11745452171) (lf 918844280247222288) (lf 11745452171) (lf 11745452171)) (node (lf 1630279) (lf 792718755695558664) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 8560027915313891016712) (lf 1925283) (lf 1925283))) (node (node (lf 95118293049477) (lf 3178869) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416622097) (lf 8264925058224903012382) (lf 35737416622097) (lf 35737416622097)) (node (lf 130305886871749) (lf 1130493676355878932) (lf 130305886871749) (lf 130305886871749)) (node (lf 13429720636300764741676) (lf 8707800028486463782924) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 954862087519248530) (lf 1134996726899245086) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 93696104730989123407757334) (lf 6715425586424339398702) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14295916741) (lf 1062940781927301158) (lf 14295916741) (lf 14295916741)) (node (lf 16577880279) (lf 6494001593950499291158) (lf 16577880279) (lf 16577880279))) (node (node (lf 15100797085) (lf 13423370312) (lf 15100797085) (lf 15100797085)) (node (lf 8389107757) (lf 123157516910646) (lf 8389107757) (lf 8389107757)) (node (lf 6510321749) (lf 1130538759688732742) (lf 6510321749) (lf 6510321749)) (node (lf 3350935) (lf 7231916401692590342182) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543626759) (lf 3391821) (lf 1543626759) (lf 1543626759)) (node (lf 97318390292621) (lf 17046683664) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120453641) (lf 1098963530357309448) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241445) (lf 8560117987306438590472) (lf 15638241445) (lf 15638241445))) (node (node (lf 9961448981879765196810) (lf 3473789) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 12148170899) (lf 9298023791147809767454) (lf 12148170899) (lf 12148170899)) (node (lf 14027415751) (lf 1098963531162615828) (lf 14027415751) (lf 14027415751)) (node (lf 1957999) (lf 6494001589552452780046) (lf 1957999) (lf 1957999))) (node (node (lf 118209782210711) (lf 810743601377476654) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653868811560468630) (lf 116559910174766) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65427317907527) (lf 936845489918836784) (lf 65427317907527) (lf 65427317907527)) (node (lf 16577798329) (lf 8707745990788493377558) (lf 16577798329) (lf 16577798329))) (node (node (lf 1466531) (lf 14362894422) (lf 1466531) (lf 1466531)) (node (lf 8523358271) (lf 123158187999296) (lf 8523358271) (lf 8523358271)) (node (lf 14832803997) (lf 1130537662727225452) (lf 14832803997) (lf 14832803997)) (node (lf 3277079) (lf 7674728336952530599984) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1122313) (lf 3359067) (lf 1122313) (lf 1122313)) (node (lf 26941189349415) (lf 7527082315773431414812) (lf 26941189349415) (lf 26941189349415)) (node (lf 128106595147913) (lf 891797947766325260) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986798631) (lf 8707800026287440527368) (lf 7986798631) (lf 7986798631))) (node (node (lf 26939175837705) (lf 123158389325840) (lf 26939175837705) (lf 26939175837705)) (node (lf 93091568025196665124454420) (lf 9371954882630858309662) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1071978771065127054) (lf 1130537656955863062) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16443662547) (lf 8560027921910960783380) (lf 16443662547) (lf 16443662547))) (node (node (lf 1269787) (lf 918833290969448500) (lf 1269787) (lf 1269787)) (node (lf 105565532897460) (lf 7527172400960118521908) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101255881) (lf 1044936279022436408) (lf 15101255881) (lf 15101255881)) (node (lf 114852565098911132447113276) (lf 6789194542823244169252) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 100617059360903) (lf 819740897712504848) (lf 100617059360903) (lf 100617059360903)) (node (lf 17114325151) (lf 116561923440716) (lf 17114325151) (lf 17114325151)) (node (lf 17114587351) (lf 5534662808028219293704) (lf 17114587351) (lf 17114587351)) (node (lf 3473695) (lf 8560181070686570725444) (lf 3473695) (lf 3473695)))))))
set_option maxRecDepth 524288 in
private def p31850 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaa267c4cf098216ea8c0c5fd0b75155620c868508f615528bfd15d1f1d45f633d86e2a2f73ebc8bcc67b220145de0cc8047019145068a08810a2eb19547d8514f8e7a191245cc701075911067d588b922c21d747d98659043608b47bc8f8503b61a24104820706520a6c3528ed700ae453c7d7867908f61d8c7d18fb1082a11043c886fb10ae45cc39a489591b2225431350db8da61b5c3c190daa2e72214469447388e6197435247bb8f762132464c8d7119122e68af8fad1f4622e43448f79043645828b8c04f222922e602e84150eba1da47d98f8f0cfa086c1168f791f0a076c103914f04fa3ebc22086a7117145be4289102a2db066409e48b990ae221445c86e2a2d71aac36b5169869208228b3c413006210a28a9c41722a545962ba8f36a2c71fbc3fd473b84820eb239bc73b0c421cda8afd15f22c31da47c7515f8d0e106423d84530ae245760b88f36a2a7013c8a9515b8d1242da8acc5310aa210a47cc515791ba2224306515583b608228a9c487087545460cc80470f3d453e14e90b2a287450c34f426b801e007c333854f0875097e135825f07594536007801b0aa60c5c0a0514b90ae45168a2869e909f213c422514984fa0b528a3c63b0ded15b62b685690b75451644288a0a2874404871889aa28320dc42c9100a1d3106423a90e8a27f01b4047513d8cce153c8754893882e224a0a9c15302e2069c7c7913b881e071289cc67d0ac2110a1aec69100de114a1adc35b07320d7289bc043226b01bc0495133919e1f42898c6410c6a44be2b88452a25b004c0078162a257003c0b251298926025a193c7450e8e059a191c32707220c8a837c07b20dd41e61fe9078a24f16942cf83f90f3905ae01f808d0032032a0b3c16b0036059a85ac74721694496339864b0df61a7c44d88d711921cd2891c1d9009207ba36ec49b09f11b6636e862b0db1237e46f8815917a2052050c4ff09ee02840785121846e0a3a2a3c5470b75447e04d80c6a23b0fd41aa511b822a059288cc6290c561bda88bc66320c9213e46b884f2201445608a8140a22704e41905111813603c2887c09b0195082e349820aa1a30fbc868482b91aa20aa886c18b030a0322885c89d22132364460510783ba08ec0155105803a1912881c6812203105422048c5916e231287fc2dd075943f6027813ca1f7076c3478644a1f304742b4852ea1ef1a3c03682069037233c40d50f5a1c6218a879c46908ba3132878c239055543be6c682f119c121b646a886ca1db03c427c50eb882e1224874c0450875439e32287770e0616ea872c413084d438e46b884ea1c3169c2dc84d4a1bf01ac04750dd882619342318426a1b709841d6472b8e561e223cfc1150279034630383ff0f3d0336066801101a1042e284810aa1b3176c21684d48ea71dd42ff87530f39435e0c183e3029606b286ac3f30eea1cf43ce478b8eea0fcc2fc879d0d160f242eb878b0d561bf2869c5f9219d434611c82cb055d433e3ba83f30f3d43362b287c10ff9432e5ef8c1f0f4a3072864c5e10f15431e25087790c061ba43cf839b0d691bf63b987890f161bf43308644827f04fc0098144a18b07640218669062a07d204bc097001e0252861c06b01291ede02784368f6b00343db87b4a1831dd439e879d0b521c2285fc88b0fcb23543f250bd87fa1e8285dc65d086942e632f86a4a16f076c85b50998832426285bc347041142d61fc879a8aab15bc22945458a8a15542dd50b383b61a2410342a1813e0a8407850b1878e071a2a4c5490b7542be17283aca15b0b741ab50a9836242a407850ab809e0502854c02102c9424e0c29092a14f04540b447a18eea1e82851c4172145429620b81d900a200aa851c43d0a2a10ea850c663099a10d265ac5db0b7522be46b88ae8f771eec4634cb3996a32cc2dd509f8cd6014421c509d910a213284dc1b102c6008407850998ae211dc2294809822e0eb23dfc7bf1011028e0c580a2a12f0a6414983aca12b02ac0568a72a12716ec1cb81a4a123175424d851709a942263d18b3aa0fb139484447f9a0fa1fe2847c1a50b4a0eb2846c6650dad422e3ba879ea113138c15750878eea082c34786930f4142160ed820aa107046c0b15081822a058a83fc0ef055d41f64718886a0f703bc11c82aea0f31dd430186f50f3d41de0ed8695041541d60df8aec914f21243e6c8cf0f99209646788a68f8b1f1441250738ee61e2a838c8d9108d41be34a8208a0db229c4678848a0d7221c43ac8e310e921ee3f78888902723744094879911e21ea3e0c7c110f141a62f084daa0bb0f1482e5067904223543f8503f8c4e40fc422479b8eea1e6a832c6ab0da9418e11c82aca0c30e0419d505f83ba077c1d6505d847209e282dca47058a2c9282cc2c7148d415e3b983d30da21e32823c3d9208d1f0e3e187db0215415641d87ef91ba1fba40fc8dd103d414e20d841d0b75414628f8564a09f030c0f3827aa09b0b74825c23907960eb2824c1810ba2064a3e3c7c710ea1592823c2db0675224e333843a9017235c40548418f8a21023d9c7b31126189a40cc8bd1031205e471881691b7237446d50459072410e47187f89003223c40048e191c62382820c3cb04ed40fe46b8892a07b06040548195021640ee3f788dd0fad40e60c185ef07ba06b281bc6b5074e16ea81ac4a109ed) (ReplayFast.packedGroup 6 0x234c77e8fa3012a1d9c2148fb094870b5482582d691a7002402081531e6e1cde035808c82a71fd47d1873702a521561fa904c909b025c00447f5812a054c10e8f8e82a702547d180091ef201b40a9845508b246c2153c7f5071a0a8e447883482a73de40a9884c841301b40ed90f70d1e0a8c1538208909b002477e8041059f01b404641539ef202547d1867502a60b3c42b888511420254426869e859f00244238fb300da02547d18675082a110c89c855d1e6e0d1c167484d80120254325864d1f6244f47cc41539f1e05bc79b8fa3001221347c285e7012e3e642c18152909b3e3c1178094908f01b44604811906e20423efc3fb03990826104834307591f4624d84d88f0701a40474737812a19d420a87610ece3ecc7d886fb0ac245cc89c45e7808a122486f44298c9619d4213c415007614cc2148311a28a2132182c6ab20690b3e004829982d2004c04641a38d161aac3224153801201ac0468013002e464c755803b012a193420a8d1b1a3205940b483f7036a0d340a9885111b2211c2138429094a12d429885331f5a3ec433090db0c761abc35690f9075a16ec3c186110346179a0a9c1db22ba45e4103868f1f5d020e2d885768013025471e82331f1e002402e906f1f45002671e809504663e3c8978f851a32346c10f8f79001201ec34a91a91f563cdc20c816d1dfa066c188813f0afa161c2294009812a38f410f8f7903b608cc7c7912f1f0a0a6471e809504663e3c1678efd1f4619d420a8461010615742218857110a2284004914d1f62192c34f4009859e3bf471e809504663e3c10f8f79225e3e1420780851f4619d420a8461010615742218855116e1f7c42988cf0fa2215c44288d3060a3b5c39b827d01ba0384004809902963aac0cc81528e6f38f404a82331f1e087c7bc87611f66076c10382030d1e0ca439b8fae860b0a6c16a42cf9c7a025410f8f7903b608cc7c7912f1f0a469414cd15f1e6d020e04a8e3d1f46118410f8f7903b608cc7c7912f1f0a020c1a380770406457442988cf0fa244bc7c280951c7a087c7bc807703b608cc7c7834704060a6c76b829904fa346c68c816702d2069c01080130236038484b80f31d56097c0cf80c68107025471e821f1ef2290c0398ed7001e006c79b91a51dfa3e8c230841504663e3c8978f851a3634640418085081e1d847d9913910a2236442387cb22b2050409e8145060a06340cc9097059e3aac1228099016146e60ed83490d260812521cf371f46105404a8e3d08c208cc7c7821f1ef223047d9913910a223644238561234a3bf40ed912f1f0a1a6468d8d19010602148ac840f1486125402781452372080c1bf8305212d46e604a8e3d043e3de468c8d1b225e3e141198f8f234a3bf47d1841508c223047d9913910a22364423808322b21a642b0808514861254027814523521a3c20b8629087a0d0c1a28201075a13ec04f80f1236f18148d6c49b09ed46a60ed8209040e0d0c84b41458622066c0a251a582da38f2460c1db118121ae46e886aa343069c0e5517ba0aa10122abc26d05ad151e2ab8546a2d30f340e75165882610a28b0c4eb0b75457e1a38077216e080c347829b09f5082e03b81db06a6082a8aec29d22f5455e33a9100a25f38f411880949f57076c7d550bd81ce00aa837c05b20de076c7bc506f80b601647bc8f371f570d1c83748cba2ae21aa460c69322d119fe13183ac8aeb1bd485e4095812a1da47d5454380f244ba278c5430b75111627885ba8883106403c857508a502567c784451ef202547d586870882115420c915d00de114c8b2855d0aaa3ecc33f87631f621bec39c88cb11b223048d4919d1f323bf417a91b4a2bb3e3c04a8e3d22ba38f47d5915f0129457603c915c888b02547d5844108aa01ec7c7912f1e6e46847d5809500f6457a04acfab22c202548d28e3d00da3de40358f37065a3e8c3408055082a3eac3ae87631f663ec42b086fb0e72111446851a59f4611047d5845b1f321da48a991ac914b10040e245ab91b2229204acfab0ed2025227fc49b0b7502567d191a5012a38f227dc4fb0b5613fa8dac6550a661c5204ac44108aa02528d9c1a702c946c68d48f98888b22dc42a84448f9f235c3e748b3919e22ca8d7c24f0ca212d48c451a59f1e11047d5845b1f3246948a9c65d22a546b68d28f8ea35706c40b251a9808a023a8d2c1731df946868d08e3ca2a715448a9483191c620c41c6519b881e0b5a8b9c33522e545fe3bd8b2e88833eac8bf8440a32b46548bc517f8ed244a471e8f8f22fe01dc10d8f78a2eb19648b55159a2ea456230ac615220111062208e3d1f56466c3b4912f2349469e0ed906ea34b3e3c23f91a11e6d468e3a6835aa343024c020816f1df9466e2208e3d1f561da4249919aa33f0104046519b9f46466c7c7519d8082023a8cdc4150eba1d8c7d98fb10df6024c016804500823e6477e865505ea14cc21487bb0e2946661e282748877105c21d5197a202465606e913310a545be42388d900ce45ba8c9c03f0119464601f808e8c37186c30c86150ac244e4198917390ae45cc39c51758aa2154c8ba8f98869715cc1a58166a31f09f4371518d893613f239bc7910e6d4596197832d22ca3eca8c5c79117ed462635386bea07f1a9c81f5187881e0b52897c687083211ec8975185853642ca8c1c6370c72)) (q (ReplayFast.packedGroup 6 0x213625690dc9017453428740d588fa4702000c09709260002059c49b09a5000604b84550012234c0008ecd1db23b548b98489109a3b4c326916f210e3a3c84c869f1d8e226c871821d10e23b443b08edc8003234c04b845500121224000841500c6036c0e9917320ae02cc428885901ee41c4408880b1f363ab401f909923263ce400c801b109e3ed4136816b018e12940cc8eff0076044c87287b50caa03547db81fd065a1d9c7c8484f895a194421190e50a6200ec8b68efe9017018c06d905721c6226c8b99149109e0874405840f0292155c7ce484f80c6036c82b90e3113603dc8b9850d82923a9a06dcf7b1eea19d406cc64d228502ce000806308aa45cc82b885110a621643e5913310ba204406c884f1f363ce40598ead01b603840a581fc81b709f48e48fb5095a143a059c099006e12bc06d80b30a1a069c0c68a578c12071a427c4550002036482b90e31136214c899885120e245cc0319149043a202c207884f2386069c52b81c51e663cec0cc803b1dd9213e22a8e9f14ae470a405cf8b0293193434f40d9a0ae21644088853226621448b981d300c610540359099238e0364070827d043a461c427400188aa3e947bb8f970cee018410e864d1f1a103c00080f71d52426434f8f3511360524405400188aa3ddc7d28f97043a3e3420791b31e6a295c0004149866a1d847d440018c9a018433b81491d521a7c44e889b20e21f3c07080db04fa000416690dd04da12b47d34a57834e0734304814d14ad05260308f79029243228d9cf971eee01840e98fa500d642648d98ea8a39309b41684f3b9e663cec86e826d094a05aa06cd07100c2074c0d3816502ce446c088832903fa03643da80331d4e00ec74c4033a10e00cc77d50c9882601840e990c894af162452b4f7981323de484351c780d6464c756809901b6069c0b2911b02223bfc01987bca38b175c3c251498c921a7a405c80b229207f28e1d14901c146ce2098099210e00dc42287cf001a036c08891b2a38312247cb51bf833204fa8dec1990a6204fa864c099006e432287ad0f50a1d213e7c88ea5109e3e2a8ddcf871f02213c7515087806e421a8d8c65522c946962a8843aa30b18141fb81baa2f3197421c51738cee1a047d2515f808a44d2796cf2d1e720864797515d85be047a81ed03d1f223dcc10c8f7ea1934324843515b89361352427c037210e19d4427515980da40da74fce9f1e723cd4799867500c600dc4279086a29b217442451458cc61f4289cc559112544c603788d4a25f181c0dd449f893e028a68bcd151a2e16ea881c4af21c9185630a90e4a1f3196435250f78ec6156a86dc0fd01ee3a8a864c00d10893de67bc80daa1773e947bb82191f0542a675084af1ee9426e3468452a10f12bc86e50478b5216c427c503da07a3e1c10a8f7aa07b08741178f70a06f0a74472c68f040d23462cf88d091c717dc36e48dd8652059a46cc8b30dc5235e34a845291ab1a1c22948d18b4613e2467c66121b522f61de903c8c37019430d48b780e2426a44cc0712151225e0ed9086911f1de481b44c7882e131a442c0690119220634186a490e3105489c472b8ee61caa3c5c78b21a5064e0c081928353060c0d441af830606ba3bfc76f0efd07960e881e4832b06040ca41978302065a0c7c181031d06460c081908847104c211442588261092215c4130855210e1b19046835b060c0d641ab830606aa0fec1d303f9110e20a84428f2f1dc43cb482f908620ba3fbc8430fed1fae42187ea8fbb210c3ee4837911e21c23f4c88f0fd11ef641b87bc8fa720dc3e947b9910a1ee242bc88510ad218645e886090b722f442d47db917a1f6a410c8d5104120ce46e88328f6323743d8485f91ba217a2cec8e30b39209e471882690ff22dc4724867916e234242ec8cf10cd1f2e46c87ca8933235c24c400d91ae0032313c8990c4d20d644b86268b3b21fc2ce48339102167224cc85d09310e3641a838c8f6320cc1c6400d8f6200323dcc7b900191ef63de800ca16f18ec36a50a180c645e284fc079226142660359192a0ef076c87b506f883a43e282bc067220541363b990c88f6f105c3db4fb3882e42827d8c41721753ebe03b90b69f5b01e484c4fa38d1242e2150c0730541047e0c4811e8e131ddc384424383ba090a3ccc7750f311e763ba879c840f076c103420583b608120d2c185034907de0ec81f683eb07640fa41f183b207c20f9c1d903e5080e0ed8202886f105c21b443d882e10f235ac7790d691e263b987888f0f1dcc3c347858ee61e12229c41908a50ba60ef82e88a5f107429741ef83b207ba0ddc18703751e363b9878c8873105c21c4435882e10d22bac6030ae9110634884409f3301dc8ad4f8f80e646123a9c3f90ea503463ba80d09f0b01ec83b4ed7882e427a68cc5e120ad213603180671d99131e2638438812b0e841cd8356801302540048d190b06430a04ac84d1f4602540318ed70012346403581b1011a004c0b24f798f9e2112426c00908fa213279bc1a701c10a6603582989dfb168c27e4eab8f4e2e7268cc0091a32002479b806511a63e8a441c06f01190a8e2ce838d0546220a71ec09901b9346e01080c69a330254469c47d012d1fd6020913e86bb11f420c856f06b910a635586d2812b002404a815388aa025a04ac00902a63cdc3fa85e71f32) (ReplayFast.packedGroup 6 0x3bee309858a9db7013c89c44c78096131a222c4ed08893b0e32f86e7862607d2372c6e50c3e1b9a472c65721c921460b98ffa8d6b116c880449d8cae440a241c4830d4909be24e86b484cb0b741ac4057a0660374746826504de40c447280571d86012442848e5801e004c0088edb11ca405276dc0dd1d1a429442848e588aa0374746845b204e1a1c3b486a51ff6197c1138fba80af09bc81880dd1d1a015c7f48217045a088c7e88ffb1f763e6402688e51edd015e1379031001e037474680571db53bae8a081fc80af03747468f8f21663bac13e8057013203cc8ca902701ba3a342a18f6f0aa705c4766426f801e0374746821f046608c41158fd11ff63fa47dd8051009a012480a8f291d86119c137902700ba154c7b78347040609f414d8eeb013203cc8ca455381ba05b4746426f81ba3a341198ffb043e3f447d5816d1edd0996819826f1d86099406e808b1d19099606e8e8d04ca40c42a988519f76089c766455381ba3a346f18de10cbe07d44288f6f0aa63b6e7e8821b1d99154e03b855290a30374746817102da3fec1898f2884cb03747468085005e378c6f0821f046608c41158fd11ff63fa47dd8265003601ec03b8073204e3dbc775816d01324284794885106261f2c0f7813b048a0634058426584ca46a431481f503e60c0c12e9097075a0d14101426584ca0c3c0f74ed98d2a081a76ac1f503e60c3c769c25d075909be06e8e8d04de3eec115822720623b363b48ffa9d5b18240e7426f81ba3a347668ffb04de3f4410f82171d593b3606e8e8d045a08cc756cfe92062099c427426f81ba3a346f18de104de3ab47f4426f84de099c0f991230c5218ac18191a9212e00641028243068a0eb2756c2312062197c7cc81f51ede0c4c472c16d1e5109be187826e81bb025c47280dd1fd2124c81882191d4e3f42472c8e5116640ba472c0dd1fd223947fd8ead008a1224049806d1fa208643b490309d5b03747f48ec302063ab47b79015006e12bc04b845508fa409c0328efe9d5b3b0c06e8fe90bce405404b8455091e124c81790311d53040c0304ea7807e0b3a74fc06d2321239606e8fe911ca08547e848e581ba3fa4472822f20613a3e33481f491cb03747f48de31bc223941108fba9a2718a40f948e5808601b42a9484f8cbe07ca291c523230109be13781ee8aa71a2432f9155040e07d442a81f28a1b19ac0fa40dd82a6154c7e89159206601b42868eeb11a6409c03190a110a2214c8389133109e3b0c04c88b3205e03dc06e827d216640c48438ea9202922ce2478096909f154c7e8806d007e024424785531fa214348ac88d309f520a633581f28c3b099c0f9455382a6154c7948097091211f42478493202a409c81790310076415c428907121ba421c2528ec302d6099c1098fba8aa7154c813806f08fa46722a9c041059e3f4404b8489202a124c818848f205e143477580630cea1154880885120e2421c7618041043a3fec1098fbb04ce0c4c0f7450d80d202342868fd1012e010c7dd8213092640c2286c50d1ff60a6c8c3450d8a1a3eec2a6c06909e11436114820f20623e3c7e844f18086023226ec8290675135e26b85a309b90aa68ad849b0b3e13da104c2a90d1e42120a2c2a911c903561fb8358806715342784001812e00cc000847d1da9000606a8033000201b404b845500120234022803f1da63a3c0818ecf206e3b6c0a284931db1051633d884e81b71c6432240d58066000404b800908aa124c2448ed91da601b48c980611d1d00ce04b8493000201b404b84550012035421f80631df6211c8c980331f723ab433e80f701324404429913301ba09f483b84fa80670004036919301aa018c004809708aa19d488090e3113600cc07b808d008a1432019c00901aa018c04b84550cea4404871889b10a622cc89988511df600040369193087e3b342448e9f01b646ec34f867500da464c30b861d0c9619347538fa11a2634440198f9f041201042a98144813b098c357809c9df7002406d809708aa000403680d509123bec7c380fd1f36018c79691931d593cce1f684109e5b00dc2578eff8a1e2194431907121c6185277dc0630cea4404871889b1df61a7c326822f1f153bee8c991ba9d53011416740db81aa10fc000806d206e13ea06ac00100da025c22a800908fa035406d91931d5203dc0304eed84821912070c5a90b6213f206fc0e1000a037a76ec11f00553b4644e869e9d9b0d1c101816704fa3cda763c5af0b7213e2753c2850dc521662ac843c829318cc36941138c0a06ea04ec09d0485036e23e84931f49018684384af1015000604b800100c23b34767849304323b62030c09708aa018403181130926122406d4113812e124c04b845500c2002482b88591022214c899868100c600040a480fd050203840fe811302963cb20a4c001012e115403090571f0e438c44d8681091205247c0411382260382030c001012e115400480611ee23ddc07e847f00de11d47bd91931eea42a475088dd8a1e453484348a78ca2026401b824f016a229c87240618012025c0008061092642ea030c45508fe01bc23a919321b6237410c828100c23e6c7568099095e03743e788630a1d23767c38f811d4619dc7c3884fa10e41c444e81488f6b18240e44113834e23740fe4033a0e2018c20a8efb1d4e044c04c80330f69))) (q (q (ReplayFast.packedGroup 6 0x22b633c8c27049e0e541d38279090612148fc86a704fa16e42d384db188e46bc25a88a3115e28648be92048cf3120c02291f90cf2350c11291291b3519e61d3839d090a120c021894d0b4e16e402284db00821a9c156827d005a0e5413c85af0b6a19e463691af096a228c50c88af02061b8c004867b20fa345a33cc225044219e425a9129190d1efe29982f7162119e632886a7030a29bc35f88a3115622b4457909d0f7e1b8c21581e50cde19e40979155198e0d2467151f998b647e411291291ba548161d3839d184e312c081907d189d47e662d80431a41350e6a18051008a30da6a1cc470086344265ec347225932ce66681731aed2c1e6c984e523fd25160278cbd11d706240c3817302da3434673834702c5121624288eb128a2c1a64bc04f19792c1e61b91fb0462081c3448d1c928b23ac24291fb04460894103868918a523ae24288eb18da08941068c87216631ba475c5a70b72120c02284db072a0e9c13c8485129a011447589451a2123ae0228225041a23ac25a8d9b216634ba242c5a70b72062c0c490a509b6120c0218395074e09e42428c27042e31bc10386890462321a242c24f090a251625a88eb960e0af450c4485988e085c69782070d1208c46cd4483872a0e9c13c920109060e541d3827903120e740c58485129a23ac15681db12b200aa475c94d128a23ac2dc81890b5e062c48681db00561064280494d929a47e4645494d8496093c68f490d921a0a141408d42921b16e42d785a70b6a325c1418cb291d7062c0c380f0890b120c1ca83a704f216e40c4839d0b4e062c0c38d6718e635ac684848504a2136c20b802b03b60ab46938945050e03c464d4483872a0e9c13c85b90312169c0c588eb1ace31cc4868d09090a136426d84170056076c69386390c62084c2418d62890b342412881890316253425884b51abe355c20b802b03b618c46938439090a253e1088c3e921b31cc6b38395074e09e42dc8189030a169c0c581d9214a00ac26d8d57096a253c48b80a911ed23ae1ca83a704f224344758189031648141278959240f255c01552018312062c900520598de083410c8c6d109e321a901c20d001148060f981d90c5e00aa4a6c189031625344a7802aa3ff47fc25884ad18f547fe64184b51b2d47ee8fd820d044630ea8fdcd05042e30da8fbd1f7044a086468251f79a3a083469d490d872a0e9c13c8189031624340158c8b03b2347c1258185121647dc4a680ab11d147de64581d91a3e092c2dc85a709b213a447480f5195d24361ca83a704f223ac69f91f7041a347a475c5b90312169c0c581db0056105c31784db121a322c47581f31a3d23ae0c2824b11d524362d385b9082e136c8fd890ca3fb089464351fb849a2562486c62f030a47ec12788eb929e243405588eaa3f707cc63649458312062c4a28943005547e61268c6ca3ef18bc0f941ab829a06aa395c5dd079e1caa8fac31503e147ce0578194a3e320ac41e51ef8ef21ac42dd51ed83ba076c15551eb8b8a3fea8f4c15702ba00aa38ec71d0e5219128f3c2c323cb021408751e38b8a47723eec7dd1121478616180898112043a8efc6671db610ec12dc0c10349095e12d838304ad020e2fe80830a0147761de80a90329476e24d84daa00f401c73e845b202d476622b84651cb5475e2ef8721239547562b584f8a3970f543c451418a3e14e27dac5e522813df61d882b7239539067208fb5043e3df2253c599094e14da8e9c70b0a7147462fe844f0a01473e3a285ff0f3947363a28574a39708dc12c51c98d2608128e3c70d05f9470e1e49072a38301cc10151bb8882235c1ab51b38946028a8d8c66503e5451e31a9146a3531c0c29751a5868e01dc84051958e0a3b0a8c0c603219d45ce33281f0a2df1d1c3ce516d83f60a228a6c6690cca1e328a1c6bb0b9a1dfa8a0c3d520e544e61c5824705f5114622884faa23b1c8c3c4483583fe44723dcc7b9106944c616e8320a207129c29a50db8cc610ea864c3d32177175c3c450a990561ff283bc68f040940ce1088fc2a0631fdc439502f889a1912813c1fb06714056039802a9f4f18b47d34ffb824e064a7f4c6bb15613f462a085ba9f770bbc4184197876e171c057812f032d3ee67d481749f6f19a40f84fa98fde1f8a7d3c63b0da53e8602681ee9f3f197c0f8410b815a035c15c81af02163e763ed87fe9e53010c0f94ecd88fe44c2151c51f05453b0e08b82e8841301cc1044e8d8bf21e72428c533236105163358481098d0376039814480af037474680571fa221441088ec3009a3eea761c85100ae3f4406e8e8d0422086c10f8fbb1ff63b0c818485181ba3a347948ecd10a13e6e02481f29d9b1da476690309e7719ac79d4ed5881e184c0e64ecd80ae3f4406e821f1d19015e76a903100ae3b327cbc04d1d85015e06e8e8d00ae08b47f44f8b8e020ba27b7c6030f393b5606e8e8d00ae08c47f44de3809a19a418d81f49bc3012c21b46b388e24692315c66b00a210f22a9c24307590d16359824280af015c14e868f040a18ac02b829d0d1e081c03b800f040a03747468de31bc2154c818823304563fec7dd834506863b522a9cf6f01ba154c746462b8c561bdc3018f7987f21e727bbc115062605027bac31503e93cee028843a9e73137c2b5c56b0ace16ea79bc613081e073a79ac5510f6d) (ReplayFast.packedGroup 6 0x438c0328561088502061158233043e34246a88d27009a33140c38cbd0101234e3e480b11ac6234c61f822b129a34240268cc4929b08cc10f8d511a4e3eac040494b8312061c2b88164915b06140c381011622357a455c233045635443738d088f932cbc3e448a78cc6120426284388f9302c46b1818903161f2401581d903b634241098d268f93357c0588d6318e616e42d384170832355c26a8463095e26e404684948163014c2dc81890b4e062c05887c90056105c45384d50c7a19641ca85a70afe1b4a453c0b10906014c32c848d0d491f260298659074e0e542d381d90c7e09d4354c6d50aff1d8c3c4457b8e421e2224cc4550d49120e0c4818b230502c62418c3f0162355c63980530932357c08084650af611ec6ad805d1e5915ee2418c3f00a6126487c85b90b5e1a0c34384f68933196424687690d4a3544344821b1a4d120e05880530cb2010424986a50d06120a242c6890d49120e6b58cc51aae0e542d7839d0b4e0e8c2da87630eba1da46b6855b211635bc6a883210a661e4417a8b94816301140278c3f198a1da42424053890602c40298d5700a201146848c3f0456089c6b181d18ed23542040c16d19d5014e0588c731ace120c1ca83a704f216e42d3841f0ca212d426d805304a234240268cc5083e06142d385b5010207c43348d6d0ab614cc5c48127153902060218c3f009a0e541d1808108ce358c3b48763064102060268cc5008630fc209802d030a439442281d1136a2a5c04080a7115907460268cc5008630fc0c48185030e05b40b98ceb1aa244b40b283770afe0722029c5a70b72107c26d80b118e6359c25a8483072a0e9c13c80530086013461f8cc503a212160b98d5083a30744662831511562c3a0e8ccc5083e169c2da8d6d0ab6229a029c5a70b72107c26d80b118e6359c25a865109060e541d382791a12074461f80530932121418b878d22fe35b224ccc3f1a12089c6a84485896a061c55b8185027e022c1088b211a4e4694675814d0af62ca20e8cd09030a29bc0168041198a049c0c281e5100e42740e8842a8163120c1ca83a704f216e42d380b11916121426d8d9f0932315c021894d1a3e1aa43e489451b8a12441128dce928b040c2578a188f9336d40c287c9111f285c53680ab16411f2622c86f9a252373a354c0b10906126462b80431a3e08946e7867988fe025a290cb2f1b8912660588395074e09e424c82311b9d12661118d1f0cbe085c11681f11a7e360c344837922a9121602880451a3e088c62b41d1825229ba0bfc09901ea02d2058c395074e09e424184850cf21be412785b90b4e223c05884d9189e12c459340b18cf20e541d38279090612144478c230df2093c01685b902fe06142d381870a0602c420f84130ca212d426d894b14de2adc30984e9165630ac2f785c50c1a026407a8887016a1f243e684e31092312c2158c69001a14842ce86a9093102c61ca83a704f2120c2428679111e1be4127802d1a86311c0e8804f185e25142718c4b082a31a42748c2b013203d40584c6980c613a461549458ca6093c0f28221044a0bdc6218c530eca317a058c0b1185d223e37c85b90b4e011426d888f1a862514597c185030e2c424a2c0450082332c12791ff044a25146cd488f8b4e16e402284db0082010c12784b50f7e223c6688b2782062862447c4b50b4e16e426d83950746123c2718b21199a116466a8763064a1da44474b118c26071a3dfc045008601043df818514de049c0948b0f0e4e2c9a4a2c045008601043b187bf830a29bc1ca85a7074616d4192855b161e04bc59346f9984e01140218041129a31b41128c870ec631a46368c7b072a169c1d185b5191e0c942ad87be8cf319e42428231190e1a0c6438395074e09e410b8223045a31bc6368c7722aa197c1bc81f08cf312142418679128a2c4437c823109d232aa37cc2310df2366c028880384463472058c803100a00343e6812301611be607f845b0df12c4627182311b612c1e2798494928b16e42d384d90cf2093c1ca83a704f22cb425882311b8119e61118678915b048c00648ab830a049c537488f8b4e16e426d8395030a16d43c6855b111e2c3c5378b2f164e1c340978cde911f12d46b98da719960bd458946798cf201fc8fd824f09060e541d382790b7206242d385b503164294026865f09b608b444791f50ab6085c6978cc11a8e12d4453c533164d223e10b8d2a8cf308b4242868301fe0e541d382790312062c06e91550cf242947cf8fa306f2115464f8d730df312d445346798ed23432242c483002a005c1ca83a704f216e42d7839d0b4e0e8c2da888f090a0ab433c8223046208b445686f91a42374c4558d86915b0e8c2da8c6d190e31dc455c65f0d12230458846f98b4e16e424185af0b6a223c1d3839d090a0ab433c8223046208b445684db055e00b400a8017072a09e407f86f9115612d458348ab849e286237cc6f91b3619448d784b508b6228e455909d21c91be633d8415049e1a9c34489451a1a35cc32f8651235e12d432288a312961be43d949458d120e8c2da8f991182251432f8b118c8a47d438449458b5e10fc2da85771a22339c69284b50ac22ca2456c051128919e61d3839d090a0ab42d385af0b7216d44478483002a005c1d18679115a107c6a182250442314c62186890cba230432287650e11)) (q (ReplayFast.packedGroup 6 0x155602c800d00a616e42d780dd0aaa321c30acd6d09f115560408059001a037400281db0b7206242d7818b0aaa010c015841909f115561128c6c801b1554002805903b602040c4818b001a370455b84190056010c091c22500110036002805903b616e40c485af031600340218122801b020400280590aaa00342dc85a703b623ac26a83a7072a09d430a89450503366c1128d10824700ac053c41909ed003612280a70502076c4758123001a118c643824b1a3900360ed88eb024606240c5800d0cf61064015802d0c2a040c12584af1a3a202c86e4615a3fa31b22aac5b9000a16bc33c84f68503320c12580088247185463d405985021f2c1ca83a70aaa09d402c8081024631fc33d8103143519ee2dc85af0b4e16d463f824b1a2d0a061ca83a70aaa09d4002808100a619ec486886511a6089465582811a75234e68282811929219635585b9072a16bc2d3865922ea438436a84f90af643a233dc0810cf60e741d382ab0f960e542aa8275000a014c0c285a711a618c431f8943121e092c0578d1512ce438443290e891a7001446988eb8312062c20b80450055234e04083a7072a155413a80530b7216bc2d384d523ee45d427e467b8aaa19ec04048658af61b523e5c43f0aaa020455b87cb23ed218e51f8a03015e285a3e5c0530d560e541d3855504ea00142d3865922ea438436a8045091615ec86d467b98de08346364615849634422aac4f1000910960ec80430055048e1d3839d0316061c07884f30559029e021920080b334dc00284f124060202006c43f156d00165978005189e155404085b90b5e13dc27c821701ba34da002c0530102234c5978555137216e41d38189072a16bc0c58005094a003427b84f922ea09d485280dd014e12bc10b8d2e801b0014252808111a62cbc2aa89b900a616e41d38189072a16bc0c58c27095e311c852827500b10016029808111a62cbc2aa89b90b7206242d3818b001a309c6258103024630dc85284d5188e2adc8ba824508ae00dc2878f2d10ca00143e580b4824700342aa8b2f0b7216bc27b8395074e078413a8c270102092c02988d3165e15544dc86590312062c341917521c2105c352842f240d0036029808111a62cbc2aa89b90cb20e9c0c483950316003422f84651b26429413a81231b721aac2bf86d4824716e42d786df09ed00360408b2f11a615544dc800d014f08b43b48c76801b0204111800d01022cbc4698555137216e41d38189072a16bc2d385b50316029c13a8d1723f6332c0ed8f991182339c2bb8d250ac2254c59488eb0056325c87040a781022cbc46985551372048c10b822d014e34ca091cb2f01022c9c87a81228697368c1a58ca082472cbc0408b2711a615544dc822d02450d2e06e8d2e824700bc0918f9700ba062c0c490a5042e0d2c7cc88c1084a33bc4388daa869706240c38cc102da33a41a581651a96157433e8442884b017477f412380ba062c0c490a5005e35cc09188650a1d048e838861480b345d427b400d8102092c1228b2f11a615544dc800d00ba016c02c8d331a2a33c49008f99009a32ca006c08104962cbc46985551372085c116800d1a663454053cd771f323e5c678816d19990036040822d042e092c5978b2711a615544dc80530312062c20a850f10c6438c880866f0cf6003420b90a51a0a34846b58d0c801b0204125824511a62cbc2aa89b900a616e42d384d522ea368c0068d211b0e3e5c66e400d805e061455080a70252048c2128845138e00324dcc5b90312169c0c58187190e314c6e08db108be308c590824b1a3a076485284d5092a26e4015804d19aa085c116816d1a7632f46bf4b21990e314c6e08db11846117c2dc8189030a169c0c582231a3a076485284d5092a2a5c59089b9005601340f38cd5024e2dfa611c189031612bc66f8d9a8aab0204469855518a6062c0c484191846076c01582231a3a013466a8d4302da33da6a1c18b031210640ed802b044634740268cd51f56350a6b6c65908321aac87d86950b72169c1d185b5234e11cc3a084d50e121c643694d6b83b61d922aac7690aa9355e0c281870391155661191a7073a0e8c2aa854306b1308e6ab8c3b1846020410a8d5b8ed2310a3b2c659074616d435586450eca1d7c3844d579846020410b822d0ed234aa6a3c7190f11308e4698c229a8705cc6bf4ce3845a35fa65eccbd19ed337e85288029847314c611808099a3145c0e34ccb844608b46864c8f86f20c822bfc3950b4e15fa611c2171a7529b604c9196936b085462148d380a60e9c0c48395031629b461189b5129a429413a88d2929b138c617846708c22532617cc4b08b2311a4daca6d010206240c58c69214a26d450c4c2394da06240c58c23185e4294634cc6908ce11a46cb4c69989e118c6234c2f810208c450c4c23810208c46118a190101308e5368081074e06241ce818b214a26d462384591896139415782191db230ea536c081046229b2469c66311a52c9e08280ff190529b6597808114da311c6138ea9189d2ade2dc85af09ed29b604081890316429450cc225186d26d61188080929b138c6c948d3898a45aa221c05d08851f260c48185009a04f2058c6ab21f502060588d6318e6061c3e488d31ab619d40408c3f008a010c6ab8d0908b208a41098b2f1aa2349c6af8847210e32f46b7884519d6) (ReplayFast.packedGroup 6 0x2cbc43287650cca1484134804d03e20c843b188dd0f7e120a46ec8eb18a630ec10e8c42890716e459787650a42003c2d78482903732ac1198c9e8ecb219459785b50b7216bc4da87bf1036310c46e876518a5206e59785b510ca26d43df85b90b5e206c3b2895290372cbc2da8865136a1efc2dc85af10361d963b2847b09f126d64da8c371876083c62149458f7646d2475c8eb128926d64da8227043634124dacd2b042234324a9cd7f0456343240dc233103525166bf821f1a5524366d8845b1b3523ae119821b1a7523761148233186d206e62982271a391d9634490f88df3199413881f28b6b44a42da86f900861d9440d8d7f1a3a083c69d481b903608a410e8d04903734341098d2a8ecb003c01f800522b22cbc3b246f98b6a23746bf881b0df2347410782cf1a75206e2da8d7f1036358c10a8d3a91bb16d446e881b11d6349c10e8d5091d708bc10c8d2a903701b440d48dd8b6a1be446e822904260b3c69548dd9a1a08741678d049037464c00246f9808614822dac5b5007e003c30a840f000900360c4818b001916d6459808d0b7216bc1a5c0690695148613491b088ff19a47ba44738ed20c82212c3a7072a06140c580c9019a012413b40538a4216e42d7850308e613e423f80531916012c21284752269109662b842508e616bc2dc850309f1109623984251a3e140c2dc85af044608446b38d3f00f6120a23fc5030b4e16e42698473084a347c0298c8b074e0e542d7847f221a09dc007803f18ae084469f8483a06e13f2239c4251a3e014c64585030b72169c0c5818711ba359c241807508e603c4269829b221a34fc01f881a890723746b384251a3e140c241806918ae01cc37c44838b7216bc0c5818701e20a7c27b447380a6322c02588dd1ace109468f818b030e01d40788483053634fc23985b491bb10940298c8b0a060e9c1ca82b311a709dc23fc5b9030a169c0c580cd018e012c269442580a6322c28185b90312169c0c58049084a234c28185b90b5e13e40298c8b009206140c5847f1ace099c063447f80d2315c23f82171a7d234e0378c5708fe34fc0298c8b0a06234c13382171acd11fe28185b90b5e11fc039890c91a701242dc81850b4e062c067882909a511fe0298c8b0316012428185a70b720624212d0a509a64432029c503014a11fc65784251a7e01cc3df8052884b109462b821b042e360c6b38865881e18523dfc29b00e640dc3df481b8422315a37cc2111a7d109623f8caf0a0616e405285af00d2206c029829f053634fc27b8419084a347c10986f88b6b084c6e744258312062c212447f90ca315c06985030b72169c05284d9074e06241ca85af031613e427e841900de234c6cf84af08fe23ac2da802b008609ea23fc5030b72169c05284d910ca315c2d780d309f2234c6cf84af01ee115423f88dd1b9d16d628185b90b4e029426c886518ae16bc06984f911a6367c257806f083213f407b8189072a06141d185b5031623ac01580410086336468f89451b9e220432d8ddd064a156c17b853317112516231886291d718c44db888108c6373a469c06f008a23ac23a86310871219606985030b7202942d7886511a60014486c07b09f1234e43280d30a0616e42d784fd01a6140c2dc85af053a19ec27c48659a7e086c43287691b0522b62fa81ae90cb34fc10f8dce9037062c0c3806901e11f2e34884528f7f16e42d7867b09ed1d962dc85af012e1d7e23e84f68cf701ec76c4615830a061c0e245558aaa349c1188d3a8aab085c10f8d62869701bc27c42c986fa1042140c22d1a550186002800f187e0184615807306960e541d38281069600140308c2b00ea01cc0388c3b187e0e9c1ce82151886155462d82ad05061d7c1644555803a007c34187648a271964440434b800a0184615807318760d2c61f42c9986630ec62585af073a0e8c2da8c6306be15dc2b08335168d018661f800500c2312c03d8c3b05920d2e10c8c52859330fc0028061189601ec3b489b518750a0613c884f23f5092e6178c52824706140c381c68103221c3064061887e034c2dc81850b5e061c0e3861309f1016603080590102309c5978b268103018402c8185030e040c07f8b11189d018602c800500d22cbc0308c670206329a030c0f501fa320a02cc00518e6016464d80f7165e357a02cc069115a30fa006c62f0c6200aa002c005001a06140c381c70a32025a006c05300b2003403080810c2a3702040c00500b20184006868f0102014c8aa81230cca010c0fa822f06f235ea091c06102460202030c00500b2076c475824b0502018422e84631b250186140824b00b20034347820704fa02042aa81030dbe00140ed88eb03f201846c9834b0cea018c53640618316062402c81db00c200ac31782810102092c006868f040e09f48aa80dd0aaa040c0028395030a16bc1ce85b5030e12bc8438849044a206c42e85130c1207242008411059223047d78377048a15dc0fb800080c30204125805300b200140ed88eb001a18542aa810300c10a06040824b00a6016400281db11d6003430a8555020606240c584190056010c33d806180c2010c140467b88c60a02125c05300b216e42d3800503b623ac26a800d0c2a03740408555074e06241ca818b1b3612bc76384190056010c02082751a3a335412587be8c2b03742dc85af0c29)))) (q (q (q (ReplayFast.packedGroup 6 0x1142830c50723c1411682986fc98db0ff437882ad0d261e825fecb3718da303a595c5e10bba2caa105c3ff0c0e41dc10587a096570ecc5fe8a1718da2caa81cc3b3142d40560fd8b669ff7111c27d4fd98b4216c426d4f9983be35fa7bcc4b51fd93dd63bc823d07593cb61e581e90e4a0c7a6a8c5f51aa10da63a38f6e84130ffc3038d5f01a208241b44eff966e33545574897912e2d923a8c0c50ea13bb60f4872506453b8e301908a8f871f0c3ff40e581d603926d8cdb108093b661f381ae9da703b485e434183120b7c82540e985120e2c1a040e381d2038a12dc13504b53b1e1b681fb1d533b948e08fbc9bbb079c0464dd383c20c72688c0d707ce34426e7c0a919aa3df46e2c8150fe5370637d89449b7341b435f4db5826204d40154db1a08a06a2216c5db0859366e1e6911298770f2c1d0830904e9225e06b8afc8d4736ac86586a318750396072802a8417082c44b8073136d357e15f8b64987742d46af80d1076a2d9457e8bbf057e035c6cd872f0e8a305c2f98151187606ba6cdd0b501a22bf43cc85e9035e410c41c8d9308091a8e6d58b1117321a8c86542098412225c03b81ba9b2f029459346a39b621a8c3928d7b0e8a1d1c6cb82d31a3e366c6c981211fb20c8c3bd86651fad365e0f483230242357c1da8b65182e2efc6c9814f057e365c202436996ca2efc0fd83691f7936c60e683ff185e360c34586e91b0d36ae83c90ca9b4f0e841c9831e81c7038c0154da385c21c224a2c94510a1367e18f8321009a07ca6cdcb37182e2efc6c9814f07b231cc6cbc179107f1fa441f4d9386d62efa6c3c9e713d219126c1c2e10e3643026bfc2df005535ee392876a9aef0f2c825905f05c219123a8c5e303491d3e3a8874e9ae708fc0154b11a1962c445cc4d63855a358c1574d6fa0be3bb41d64d6d857e0b145844d6b8092213a6afc3db1abd359e0a785649ac701cc8aa4d5f87b22d226adc2e10759354606b81ae97fb2a9c50b8bfc9a970eb482f823d0c89029e20d80a69a874114202430387960c0c7694d3f809610f269dc02102d12c465888bde8e071c0c3224d3781a6051c0894d338c061e62697c069136d349e2478fc09a4b01b41014b11858e0de41da8361177e0f6420288392086205c413833920f22d9219ccb1103f62bf461780d10e5e1b7c19c838b051510b621684d29a43027c1214d1f858a2cda66ec5db19b9347618183ac8f43181c1ff87a09a2f04e40d24d158de219123a7c74f0c8932ce35d8cb29a2317cc0d74cef8a2a1f42675c3d1018a09e2588c0d71621338e1fb83ac8c3b012430e4cdf82a217cc0d64cdd839e33661e58139018a069266ac5d123b933363228ccb04020d5a665c7410e961912662c08502f532f61b58c68996702b412c4caf86ea31ca06ac2dd01a932ae05691e698d30b1c202410b87ce042a2c8c491227d129e2c884a6929b25346344ca7876e44e2641c727190531be3338c6e98c7126c6314ca18bd6414264fc67122911ad602e86b4835717cc0d54c9b87723fea24ec071235500d601a849c98ef0ef46434c238bee31da5a3c3cf18452c9e1e08b469643180c59348e58baa2c8201ec03d11c9325e33491f490a300ec4284c95877e450a359c04f0d6521c6032887098cf1814633494f861a253a42cc66710b120a60288828991f17948e548d780f6235a0d1c3f3219e068c3ce4c8b834a3b6c8ed4c878b9e47ca09bc1370349320e16e8139191d31fe2e481290782064a63dc5f91ef131de24d851709f931ce1d882c5080931be21a85e323bd31b62e591dc942f173c50b4c6787f603bc0dd4c63a28a135262dc5a50349315e0a5903898a7057c8c24c4ba19a06b2623c1af1f3a043261fc5f3029a06b261dd04310721ff4415836b057e30de8308404985f181c1ff879c98471c8c3c3409b855a0abc04d9014968f17440ca4b278dde1d0c3cc4b218936145c26c4b11829606a255bc7450f31151e027854721b529b6368904c947f1ba43224a198c12073250bc0ab032927f63a1914e93732d545e682bf148d26de1ff912e86570e2c1ec840506560a224a9c49b0b76130c27e44cd897e13342dd433f8cc202c219ec33f070e0cf2370c6a70dc1253e08b8f8a90b3013c42c45238bb6126c291494b9296253c118821f1dbd253e77482171dc5252e7008e0304323822241cecf1dbe0844701418b8312062c24148eb80f2252a455c5150db9200e03484f88f93007c88245558da6030c36a44c5825604a44fe448383b20124015446f8c9a43920e8c46f098a3b5a030c05309060744030855510061be4002807b03a2018440186f9000a155403987c89007200c6b1822b1a11200e11888028f9301842dc85af0f921402030c1d10b6a018461f8c530df228623e4c1d10aaa1a3c3e48faf115608c41118cf71a3a199437c8005001e07d4189816d19a922ae0e88ceb1ac608ac68486650df2001400788ab02da33123e4c7c9046608c46a847c999c6358a140c37902cd07460e886f90b6a01843e486890ed223ac1408d2691d7085c10d8d508f93074437c8005001e19640fa8769072a0e8c3b1832121f2161c3e446f980921be20e8c5b503a230fc61b85b50442356a0e8c1d11a121da466541d1844e088c0e84865a3f6349c4a78d088f7f014429044838906014a3b2c8c50e29120e2da83950746) (ReplayFast.packedGroup 6 0xfbc16584109693051c633430d879629b43b9830c8e5300b45a483cb07e61044770877307960fcc0c3905f037a181c394872b08221c8c5a38ddd1b0609a416f81a3220a0c8a5a4cee707e23aa401681bd16920b746ee4b5ba33e010400d813c969300b439483cb14da1cac3b9818720be0acc3918b471bba1e24363826904da0b8416f859f0b4616f41918121027a005c0078041009e19141018b4916b62ecc0428e391cbe084c7224bb38d0a1a0c0428e651cc647f43c88bc296b72d6c3b587490d2205a42c581bb092a034c281808506da04345468bb30fae1fbc6934b5b8d421a0c343851b09ed2d265a48b5b14ee02141b680ab1be93b9e7548ee1805a1dcc1e58a6d0812071c186c1850bca323c7da86c704da233c18681a49d530f2c75483f108213b7e34786f69d5300b4749d0a5038d1d3e301908b0f3a1ba43a7472987961ca436687869bbb0f2c3918b4704d20c7a693c0ab0321081615e8b64805b00b410283ef0fbd32de1e08a1695ff08b411882171f952bde05087fc840b00b410283f307fe0732569c3c120912afe22484fa840b432c0168407005a0fb46938f8503f232dc1029077239247041018d250d1201dc1f683f1157e2d2456980d71bb92afe55f8ddd01ae020c57f8af71c67021440d4abfa2fa2afa6eec2bd1d5134be294873f0e36368a56dc08515b5349e01683ed07e22efc65b8d2715fa2d940fd80d7057a3b7a693c02d07da2efc65b80d316ca07ec8c24cb7881200b240dc733029e38ca3f3c5ad037500b6016907921960df43f3480788b239ca3f3c02d05963a4a19cc2dd06a900b640d802d06fa1f9a016c02d100e0732050c7e502f500b619c8807169a206c050824505d60de45d380850cae2b6c6ee802c985701ac697480786fa206a32bc085196e2b6a01ad043225d00b615e81fb15b63dc404b9193011a1154757802d008a3efc32b81e5100e427401a8d2695b70af40fd8e429037028419c8ee71856206c56d81cd21ea0b744d489ab040e1a4c8e5835895b72d3415e82050406470434480771dc2035c0898ada98570ce47738c2b174e073416e8355135226ac8fb4c2b86723b9c5a680a103f60af461551e181ca044a773c0a11d270f2c2084e039c063a4c0808ee6a3bf44d4622822f18a946e62cf91878b4614028bec08506da052c7124ee19c063b847725135988235541198d64a1eb01cc8f9508f9c0637cc07b8e549dd3126c280481b80da206a754ce031d523b861198ee89c0b111c66cc5fd09ed32de035913498b707ec615c36d1f79206e1e5919f232602340f3831d074209d23f3c379040601dc8e08113039902868c380a086070f2c18182670626316a3a5c5df19b1028660e874b03b6381416e8ee101420d643498207003e01cc03687e705ba0f2c40d87571eea01845b28afd0ef6035c65b47e785ba0f2c3f391e090370b748ef47e796ca2bf406b881b1855028670282dd1dc21d2c03b83532166081c81b81c72372061431b867b03b60acc1e5876b01421f9c87a917d220e48123f3c1850796099c12e831b211d02860e3818500ee051c06982a1113244441d685fd0b4a02840d28503024202140bb810d0fb61f9a902c02b23eb0eb42db80a29dc338143a582d5037a3b840c382dd07960d6434982070036003c03981bb0b5a0eb412e8da722270c74393813c9dc338143a582d5183a06f40ad815f06a642cc3b5870b0e4e2abc60b8c0f0ba231fc09492049c0b1d2c69291c11dc22d9457e80d71c093b868fa874a9c0b2efc042836d1c091d2e8898ee105ba0d5c3a0874b05ba3cb41e581c7030a3dd46c3520980d24824046409180d20244904c01101e147ee0a78f409dc3444c5df8b6523fa07ec57e80d723f622dc77052078a5e16ea8c0c6df2301480e0908eec947f180c5908a3f2115444e0c39203222548168189140a4070b741ab83cb1eea3cb43a587411b0d444e8898b649f730f047dc9048a227444c5df430986120eb2900c7e502ed444e88991fca3ff209c3f651fd810a46c2889cbbf012e47f4889806b05be160c0b44ee186da3b828fec1fb23f7025c1b68f41029e47e62c18c16a2270f2c0359113011947de0ad91cb82aa472c0e7511383ce444a8fac203238247ce03b8112a3c33dd48efcf2d1995472e0c383cb2372441c01583ad017216dc0d880a2a3730f2c0f38135063946c60fd836d1c8946ae8658c2f0e8e082a8bec0bf22f946963ed810ca32f1cbc3cb5185857a0db47545183a0ee47243cd517f90d61f8a8bec3cb033202e46bf831ca2d70064064514f8ec230ba19cc401067230728a2c8270fc135de1fe8d769b571d1c61743399b560ce26afcb5b03f62eca19cc2eb0d46357c1da82d5012e432c5b2808506ea0f6c727840506f220e45df9043102e209c19c51438e9a057c1ac513982960cea68bc5df1a2d44d60348112a1d341dc874512f8bea435a896d1b920ee3e1410191c1225301dc0415127818a178c3e850e99f0a470427d485585ba3cb442a877721d1444e020831ca20b005c09e50f585be045418e501585be0c7a361d01517811b068bd818e8c2f1b0c30b86c0a1d30b7442a83f50ef23332870c3830809374e6e98252a19b1a2c3aa4d778de21bac6bb50bd8e8e449c3c450a58e46323a603c0a5015a06942f18c06a0db126c26d8cef1e751146379802b1da6)) (q (ReplayFast.packedGroup 6 0x19fc84b8297052a1cac19c8357230a06d40aa8bc10e3a18d431486910a5e461c3b991c30b76126c36b4bc18f3e487233fc3cf0cfd1c761e780170e3a2e9e190804d063d1ca60cc87288e3708241f78135079e00b45e083a105c22e9c3c48c8f0f0e167c2d185e1038e03bc38d86ab22ea1bcc8e586d6978304d41e7802d174e3b043c34ba78e4604d259cc025002e031a4f8c5f507d606b2456c3eb1159279e3fb887c906b4874021831c9003415463947e786ea2e9a38dcfbf056104d609a8c1c8273061c1fa834705361f9c84b4135826a04e44008dab2442487c8b4820905ba0de43ef818707ea00b439d81cf242e367c91283210262066441a4135827208244008135005a0b741e1837707ea061c39d89e70fbe06f4042871b1b3e0c7c190862f03da467c4f490971ae61e7c19c49e998c21dec62c4139827207324f3d2271d8104e61048801005a071c16e83f50786061439d83770272021459b871b1d82367c912831f0642197c0cc8c8b1d66301238dc71b0e4a0b741fa89e913ce33322bac60701de319c24d86f50aea27b627e8ee90a2a1102400c801005a0b5c09a49a9847e02ec24f4801983a021440081bd135126ae3ed91e6935308246338147005a2efc77f836d01421fc2400c08510010efe1df8c0490032efc104907915fa052c60f836d15ee44ba351c65f0cb60c8a09ac20920f204d486543bf8bc604840d243338fca1ff209ac37d041200b490c8185079a450c19982dd07ea1cec1df89eb13da073490b8134877f48648a18333041200b41df81cd026a41e440041358d460b743ef83f5079a061419081350262066441a862f1b3d20d601580e3047e47d2400c6a313e20b741e683f5030a1cec90b46a387ea076c8f681b106710efe90c914306660efc104802d039a0b743ef89a913560f341fa81850e76485c190831f026a04c4071802b047e1a8a3efc15b10691a8e1fa83ad0556213c0ff808d22690efe01682c705862c72199d1430412432c37a820922860ccc1d081cd219631b43ef8d628667450c1df8be117820f640168b3906d631cc41e87e51076204c68f8d4f1aaa354c0e683b113da27ac3ef9219079a061410483ad046a08fc3d88dd31d6a301c09081350262038c0158ee501e6393c0ba806d06663ef21dfc7df228608241df81cd0d461bd41d0907f04111a8e8a190ca877f1f7c8a19219079a0614104802d05d61cec0e68bdf1a3e0efc6cd8321063e04d4098819d0332076490d8d932196181c35190531e76195c07191db0a362c421dfc02d1a3e08241e681850e162cdc6c983ad046a0efc86586071002034437887250e36488a6c9cd931aa9489e33086d4a44b04d40f68322a397472c6bd52238e7619146b789a913320b141b58d54a44326a43d289eea43f26ac4f8c7a513e11f7e8a187df0411345e0ee81db055904e61e68d1702721ca290ec31d18b607ca90dc6650da948668a181cea42f0b74392871b19991cee3bc873a8ddb1bb43798644a42b18cc36a52138c52358a908c15b02aa00aa8d5c0ef18ce380c03b82aaa2870824847c3c30cfd35ce1f783c320be0c841d681331ae5356e3bb8d5a9d6f0b0c59b4e03855e0aac34791549adb2ff45574345879e447204fc09f06892d9e82f86c29623423c70180f301f63ada361c5e5030a3ed473286ab01a1082610490a522850b362f0904d0d8a3992104c20906f20b3232bcc2b011d096e2f183cd04b50b368d5921104160ffc0169143037a35b41e682cd16222ce45b386c31782021432b8e43233e464c6038eae962308248d5914305d606f45885211a28646ac0de90caa35708241be81cca2870824817c37d039d3e6e29585ba9d8f1ff464ac7e502f1322e2f183cd20da33bc645831e969b13f427d84a1205d27161fb91429003061482985e313891ca662d8f9b0639082664a83cd030a3b1c3ba82090bca3ed440083ff01a2417c3558e6484133b1c39481cd1b5600b43948ec7169a0b4c10481cca2df0fe48b74c5b863a19a41904b4d9d8e00b43948d6d10020b4c5a691ab1b56316a763cc95214a3b1a907c3f706ad2e9e1b68ba6a41b01e40b44ec78e52432a6e9c3cd014a06646e94ce385ba338a6e2c38d1aa135b66b68dc5169920060e68729992a06f457e802d192a0f3439482d108220fb45b280d71d8e2efa1c6c80107193b0618f86651b3d3ace05686bb1d823af46fd821d059e3aca905c0ad0d76095a29ac7fd0fca05d225bc4210a6a166425b4f9d9f3a041a902c41107e2071a6e2c2bf05722c7212ccdc504b147de20081cea3e7012c88f51cb8eaa15cc30081ba992b32540e74cb38bb6134a64ac1c707e200b41e188df85a210421dfc3bf192a237c65951858c02057c0dd517d84523f0a882ce451c6a08a47254b0983020a9a394c2bd05862c22016c02d0e524414647516b8c0e414a882c72300591ca639481cea1eb166429c50498a3e312e2f98c4a9f533ea40be4ea98b963aa2822c2c717bd40ce8c9803f22d53efe8d385009bbb37747c390331cad37766ee821f04563dc2773c825113d3b862e583b31d5304a40c94e658ee630bc06886070d16411262dcc5b174d398e16382bd16990c6e1e5831b04e2069233fc3ef08210c5e3b983cb0bca323c7da8317060e19fc0d24ddd9c6e084c721472986fa1ca25e1c12922811ca61e587291767) (ReplayFast.packedGroup 6 0x6143ba875105aa0b5c11c829f07a20eb40dd802d069d1ef61ff8dab0b9b473c0b4434f869e17323bfc3d91ae51d460de82908e433a3c0fa86650f0d0a4614881ce8e0b3dd43de81f485230a4438283c500d60fcc208914f038d1c0e010801b01e116d682987030b750a5e0ef8027003a05941af4291839e103c38283c500d60fcc016877505221bac38d829704d209740fa91c30f0e004c2d3871905d20eb214bc06b07e63dbc38283c500d60fcc148871b05960a5c3759183005a1dd4397873d0b6a26d482f87210efe28fa390c06b239e00b43908a3e8b6b01ac39e8705078a0a4438d802d052e1bac16591850ea216d43bfc98706ca266a3a8c06b0e7a1cbc38283c507e60a4438d9185239e00b439085b48e371b3438f87868b6b0f141f987750e3628fc0ee905f0b6a09ea390c939130e25bc4cd89db07ce1c8238dc6192152009451f46eb86d201aa14bc40f00d636ac38282cb078a00b414891850af61c6c09f86eb046a0a5a382c705039d0b360c3877520be0b32390c2db17811c1638281c68b9b046c2e6470585220f2403583f3185e1c143b084108e0b01ac83c82d08b9b1c1417443e585b60dbe1f18bc0866726ac3f9420587a21d420bac175066606a2035cc1f005a01ac5cc41378bbe0f4405f813680d701ac1028401058e0f7c1d790cb07a615ec1b78c0f080a20f43f28085025605f21dfc1a51bc609d217fc2131cf90bee1f48d50852f0a5c0428e14852f34948198f031d3a357c0558a7703f62a3212bc2d90e161c5a11ac127154d08165ef8205046a095c03583c5037a2bf42bd9233181e2efc1b2808502560efa12bc06b1f6a0f145368c050bca0acc165826d16ca06f40d283e9010a2bf444b812106e617d462382ff0a0e05348fc8bf2846b081411a81bd15fa01ac1e29143177e0a5c3fe87e506ca02140a5817a846b08140de8afd010a01ac1658b6507d235443ff87db0566225c08385f5188e1ff43f287fb11b630741dd83c506e608d460285cd0a0e12c43bf8bf30e1a161c60742358ea204840be4205955e0a4417d83b900d60f145368c05142e1fc43f287f30fb61fb482180ab03021dc49198bbf05b60f944188235052e2bf41f891ab040a095a17dcaaf077201ac1e2829114da301450b87f10fca1fcc3ed87ed208602ac15982cb16ca0fa46a88afd04af0fc4093808506e605d469b810680d700b45cc806b075e0f7c2008eb721962cdc0f1836f080a20ec3f78813103e095c6478fb50e161adc17d838b0411095e59b8aaf1ada02a45958721192a095a752c515012d353e7db91730f0d01ae016806b1731207690087fc8a6b467c020801b02810efe1f285f502960bfe29a81ac83ff1d340b2406b85fe00b45ef8b3703c60edc0358bbf05b60d941df8c1d191e1c2c17d881d208607fa1dfc02d00d62efc1b282db166e0edc0f183c71d6e07fc3fd8813103e353c90582f9014a0efa6a7c3b71026207c6a7825683ff06f414b8afc80d72cdc0f183c707da0dec0de841115fa0b4404283731d4a02940568c050bc606947d08e39233e07fc03592349d4b3a9489181ef008637d2752ce391d4a00fc1679099246b3cc48d1814d182d2ff610091a285ff3adc0168aaf17322f7c59b81e305222cdc054802d17320ee41e4857b181e2ff409787f30fe22054410825704a61adc1c582fea4670f248a1c3ed228548c616d8716a45f0f242bd522d84da0692915c15f234548a60af8c6682bb09b4169407d82ba113c03e427f84fe0cda873c69121cd489e283810ea44b04ac8a052238ffa20ac89c5221846e0edc3d8513985b60d9c89c521f8b06146a177c0bf0349095640987b105de095290cd0650d5641fa6a3c3d31a8d47d61b18d42a3e30f4c1d64d7386c635ca8f6c6650da51c5e1dc87171a2939961ff8775030e417c7329072a3970d8c202506786ce0cea732c6c71cc930ae1dc81271856326a6aac3b91a2a419c6aa47078e0e14ac17451c785b60bea77ec59f1df914b62968708a30f008406442ff8f0e1c2c17f4aa782562a9a8c2c3d314d945a6274811293d748844f5514386f610422bdc5dd0af50a2e1c582d905151c5e0978716a15300fc064507f8c521bda82ac9fd0d9717843654fbf8d6e470a77fc3c90f111b2e365871f0f09036e2f0904d0f121b1436580da9d671a1c3224dd38e421e1264ac6b70f09321e16d82a7190d0da61fc836896df32543f847bd8e0a2dba152c29f05a5027e152809e848f091c418428b86ae07e4145412d8fd2208a092c125025a1ef26c9c3dd0809301e1a682aa87130124149c65f03e90256149809485233074557802d05222e642e88c0685230dcc375428d85220e241464d739a3e210a6aac12f238d354e2e88c9a9a9f1dec17d4d1fa3e2101268ac3b90b9604bc0c94cdf87c6337a645c23918db0fec8d5450d80a21432615c7f110420be2603c085024e3ea464d4be19856467a5e0c1510be60cec85481ac96df004c174471d90421ff238dc36d06e62dba38bd06705f91c4e009801b01191bae0168b988cff012474746198046005406443398092011c18e4297a25e307a14ac7170c321c4a104c3b104a904d63758d14805b04d485281cf06fa082483c802c836b003c09e402d8e360b7409a802d041206d42f28723079e3b043c641b587de048c1e7877305ba0eb439d905f038e))) (q (q (ReplayFast.packedGroup 6 0x49661e80a38432310202fce3d08c6119c22a8055226e314202ac6690cca1934209839f074a139402f805500f201ec0378c35187a31646308c2d0cee138c62e86a7050e028c632876102230d5434840a383a61bec19a8627102207f202fc62909ca19a4332864d0826107c2db83970b4a16cc22984e30146010c026804903da31646308c2d18ba30c42ad81a51852136c905856f0ce21a9c29984b5013230d46328a9d1712270402f86fb024a189a051c62908a6138c27286690cca193420f84190b6e16940ec809318b231846168c5d241615bc33886a7186a319402f86fb0222136c05141118c521394229920b073e16b40dd841903b2184c28d8fe1074a16cc0cc80bb1db9028e6168413075216dc61480a3006e12d404c802b138e04443dc4e3d901e022c62a8455226d203e0ec865f1d6520363b083a9073e0e941af867b18ce3b5483e405b8ec237643b38dd70df61954209841f00f23eb42b88fab213619bc2728d3d1baa32b40e9805b050e3bec19481fd101a203c44a91330d4e374437c8c8901e638f277dc5a50b66429c2ad8efaa4d7086c69e46918eee1dd4348926aa4db49b46c0484d8062213284cc7790eee106484c527f8ae649fa032c06522ad1ae635c8003112946ae79d8551235549fe3bb87750d260d4c3aa4f77809a3dda93ec45910a149ee326846722cd051602883a9072e051445382789d671de43bb84191d6549e60248267221d49de8d58f3aa4eb12d487252739a7234c469a81d11a8149c63bc877304d2486a937c4e318b949b60b88cf8a4d715bc3aa526988c2119c6ca526798ca36fc22d8daca4cb30f469a845b1a61498e3bc877703b2105c3358644a4c336cc6ce845b18a9497e326864b1b51497652e86bb149d496e50d82c1147949661899122980f0e84603525782522dbc7544d778eea35da88ec3cf0bae447292ac3f30f39494e0a590d706ce3b1a65ac49b196919fe18a867ea4a30e8c1ce8354a49f099c41451af84ce35aa451c4b5006e228c8d7524d85ee3c4a5c3cbf9168e2e1a925c7a517ed49261b68ba8a48f1e945ce5245829e210a921c20f1c9149060f183731efd48fe045923d810a291a91dcb9d0e1a304a282d23b148e1414527523b8a1614245f452398f46304a822c3c3208a10420dac01b036948de0c8887b0c19359e28f860d110e21d46b3523587921e1a465c5bf0bd6232c8a0522d8bb206928b1cad322c606b2911cc9b243b458c61f51eb87fa1e6a137c6c504dd3f862c081c69d230ee40c94e019fc2119c2308fdc9a4f3a4407f8e008d870f543614d178b9e349a38dc3d30e35320e1e68c828a5b0ee48f542e785ce14b204dcd17013547562fe91d4a37701e48dd520b8ae24412903c31f1db60c72900c3bd032947e61c783589f8339541088fc095f717b42f785eb15f5477e2d684f89967154465951ab8a9e0c828b9c3dd187d44d603b911a9db3035c76c511f962203e407a80fd1bed37ae2d685b709f9040e08281031bd5441603c8452a153006400780c6a1331a543224fe5820603f40828dea992b134464a4fcd845608447e64fe19fc2116c7f250658e4a07a43364e579cae394422c8e52a0ab18a4229504587320e3c18f50338042004c0654fd1823204f27e1c20d044639227c9c1d91f253efe2f2878c861f37741878d6518823ede10f8d2896cf2d9c89a4f998b5a16dc27b43398672447a099c01305be04cc90e4f95810e05ea671c18719c52d9e8ef822d0462360257fcaff16cd3e4e0ee82769f2317042df8bce96b317042df8b589ef7199436d4f798d6e0182526c5c10b7e293277cc6870b453ade76b84350f6e199c1914e8f9caa086c7e04df58cb6197c18f4dd38cba10ea6bfc5c50b8216fc54e4d739bea393c0818e5c9adb37dc73f84b51cd1168e2cf85a295ff2bfc6b68219045e39126b6caff1c96085472f4d5f85be0e9417092069aa30f347cc8321063e07646da4d4b8bc6134a551c5c30b8a17045514a518b8617045284d3f8022003c078454b8a963f4269dc3cb1a952aae2e185c50b7e2aaa69bcf791ff134963f78c769a3b198c21a4c958cc634fa607c399071e0c92600c7f903592f7e0218782861f0c3c68e4bc1978230045ef821304564412600cbc1046608748824bdf9c72087c7b94bc197822f7c107822722092f7e7e582111cbd2f067c88f7b043638fa5b3cb671f7a3f0c1198e4296cf2d9c72b821d1c9d2d9e10f821b1fa92c1622986350a5d29ae0558a6a943f170c2e08aee9427284c50f4a77879a061482f8d7f0759287e53b8b050586287a509c2c714252d960fd8fc88b47168c27b4b2b88a613da57ec3e1204d2abe31d8242954f170c2e085bf1801284e15d82c114252a3600c8d3a94ef0af451e4a6d8b421c224edcd1522c6337a166c3ff0599266e2ee8dd292df2c84301896f0d8a431a4c3cf930f223e524b7c0db20aa0e3c3ce46eb881e3be21a7c187069e06ea14cc6610dad0a462d38fbf00c101ae52d802d8522073401686eb00d60fcc301879d0e5e0a448e7829892730f8c91148db8cb241923f3c3f31edd0d3e1a783ac8ea30f442f2922d1f690a665cc8bbf15fa305c16d836706dd0a4603582910ea206f41ff802d208a36ac8e787e706fe2efc60b814f1e960a640428e4e912f0ffc0c2877507aa2d9a3a8c06b07fe181c0688c2f0522) (ReplayFast.packedGroup 6 0x1a7c44e9071221249ec8b284230e1e1ae462c40d9a29621c2003c00701461dcc3ba80d91b3a37540bf8dd101f2359434d8415091e315422187671bae1dec61085890b06307460c87a70e662f8c1bd8bc4888734f410d8d80882b002c3b9877517ee2fd43d1861317e503e60518d9d02fe374400587790eee1dcc20a8d3d01ba32b407c89bf17ea43ec3bd86691bad03e63b98775091e146462a80f914be29743d18a5a882b028c0058773042e085462a8d81091e1d9c5fa877b1bad05fe00587790ee61be433292710da6486c6448d65094a091401b841521ca212434e87cd1a7a05fc06e8cac882b002c32a8dd71bc61d9c66b8d810c3633e422184148d3b49c46b2800b108a438c438821719f2110c62a40d9800e03646d2864d0cfa002c34f889b21c621c467e84430d6a317206cc67d001613a4370885711421a7434f864901b11b86005887122ae01740318c2d0886324a06cccb11b42018c06c469d80161de43b987750df2199436990910a2a2fdc5fa87a317e51a6e3bc8775053a3b7a327cc5924e23102221c043091e437a003c0a3000e18a4397800b0b4a1dcc3ba85b308861dac2af855b0f222fdc6108c130b12307c3d48be506fa2e7491d812b19c1157e02686e68887028c22187670a06002c3b987750f222fdc610848f0b06161c2c48b671836304c60f82b324e2157c2e48625193e226c871860d14be4284313c88d010a4692312cd8504663162290c043091e44fa221c0a300161dd43c884431bae14846e886f924e232246b28bf7091e315407f8a5e88871e4400587751bc61d9c66b8d8117ee123c20ac17318a9001e00381d90eee1de432287750c49001e05186690cca191c33e800b000e37446d08ddf0d3e227444d907121c649f443890a119b633ec658811500e21274278855d08863162003c00b000e1dd42c1918a800f19a432380a30016001c2908dd6800f1a9c33e84150eea1a7c44d90e3115e21c485080070f661bec67f8cb900e2189c3988bf70dc2123c13e8c61040e087c6a4462797e2110c2478c60800f19f434f889b21c6001c8ab46258f2227e2051c48d0145131e6d68057096a3242051c0a3001648f20a9c0851495028e0a9865f0146188c93885151882197c00583a9073e22047d18c5d187a07be156828316a9028e0a980a318b1054e32f843f0b6e16b4248888117be1402051cc490ca21d8c051875d18c9028e6308c490cbe002c37d80a31862013414982eb0eea27a42468b8711021e4462e40a398c22144299884b118a27a4387400b88aa002c0a980a30cbe07bc76b875d24ce22042638c5d0c463164290876318c1188e3bc87730da514863c88520898f054c22a81ef1dae131c051800b0cbe22043ae92670ef21dcc22d8da50f22188c6d486d30a423682311c763014514863b987750ef63082263c4550146197c242815308aa07bc76b800b014631349328769098d11fe2db85a50a4107be05184550b6e16940f78f3b08fe148693891af09b511fe051845502a6002c0f78f3b0ed23e8c932847f189a131e10d8d7888ff11fc6208215188911ce2db85a5098d07be2db85a508e607bc263c4d50df2134a0f7c1ef0146013414983a51f2e378c6cd865f03e60e5c30984c704ce48140e744c788e6184c0f780a3009a0a4c1d28f971bc6366c2db8397073e169426d85210822073a23fc45b042e3562239c1ef22a6028a0f7c0a30b4a16cc0f7850d21ed07be1cb83a50e4e11ca051c1ef02a6002c22a8397074a498462a8db31052143476b8f3b08be1d2c6e180a30a9e154479b832083df002c0a984c708aa3b5c0f7861308fd131e9348c4d08b2312223fc00b02a607bc22a8397074a131c626845908fe3122263c00b02a607bc22a8397074a119c2308d9508ff20a42868f3b01461d2c2a78551039e103c19041efa1e631442308dae83db00bc76b40a3828a20a2005c455001644dc051405f87520e5c0f781f50cca09e2005c05f101e11540f68d9d1dae3cec0fe87bf005e3744005864f0a9e375a0fec80f03b219ac0e8d099016b34f410b8d64805f16dc2d287bf249e1362005c1ed101e017c6ce866b08aa131c644802f24c61a346ea81d11ba21a9c41481d9213234f40e985ad083216943bc85b70756439c6ec8f3b0a623b5c252866f0a1a0bac122854f1bae1bec38a8087117e230c3d987cd001602d20f6c05f08aa11a434e82310d3608cc10f81ed1ab235d469892710ec21d9c33d91a711ae36846d68da904fa0a74194855d0df6369439c86a711b223320f6c419087e1de42db83ab0b5a16940ec8051105219ac28692631dae3cec122909921ce0bac34684a50a6249cc6968d4d1a8a11fc8c48d4911521bec3b240a380be203c22a8c551892143479d80a30c961c9c63040a380be31240ec866b213230f422a8f3b0a623b5c252850d05d620a4122880f18aa07b431186250a9e318438a88c3104a1afc05141ed83b2017c624866b213230f4931868d18ba16b420c85a50ef216dc1d590e718ca203c62a81d308aa3cec29892630cde1434175854f18c21bec38a88bf0f661a9c051cc5904321efc620405f83b21ddc3bc841900be1914346866f0b5a16942db83ab21ce426471e846308ce19342098455226e314461e8c6518ba139461682870146074c9388c590d4e1b8c45888950df6318410e87671889)) (q (ReplayFast.packedGroup 6 0x214466742cf846635e2151c4a504ce03343949122845f036424781ef80861b7c2db85ad0f061402051c003014603640f78231189107be00180a30ce2017c324800b114607bc1188c290cfe3184188800b10a230c42af805588ee01520f7c2b30d322d9a0eac27d050619ec61e40a3800e017c00586491b2a228c6408219046234d47538c4c80bf001c00580a31b2a36dc33292711aba07546d981ef189a010c0fa82eb045e35e486283131b7a017c66741ef83aa36cc93881d7846235720ead2711aba199431181d5189a085c69a85151f4507566ae800b07520e7c02184910b22220469a81ef1b75028e0ec880f0146374433292712132359469e82170273036462a40a3814649c406c8c59072e0e94312821f1a8219ec8d381391da9028e1d4839f01460754694821f01b2193a0eac219046230f406cc479226d02de1d4839f014741f433d4003800e07642398daf101e370c0018dc70cca1ae484c80639ac2086469c400380c636640038daf101e370c326800b000635f40518dc9193e22748388065190a099c1178d608147000c6be80071b5e203c1678dc28007001c6d7880f1b86028c6e58063048a36643268c2500161db405b8d39234e01ec19483491b9a1bec33980031b9240dc6b0869f1136232439c855d213611f41188c50800719cc37d864d08261a9c64f9125113a226c3ca87930b5641c444a88c923121af40ea800303ae1ce425484b30efa0a8c8b240b7800e36bc0518dcb00c6366405b81eb101e370c10f888318a102de4078dc30cee074c32684130832002c3bc85b70eee0eac2d685a503b2439c2af86451b9a334c34686fb10a240fc6e440a3800e36bc4078dc303b219a484c87671a7208746be4063800e36bc4078dc308e6002c0318c85016e371c05187b91b95028e6cc84b5014635f43bd80d8859f08bc119821d1ac231448ac8d3881b31dcc5f5823308fa314205bc7790ee63dea051cd990c9a0194838889d0ec2373404cc6730d3d018e0038daf101e370c6cc800b0092448c0f982eb0cd2372c031831300be334a031c0071b5e203c6e184730145017e3268851128a41c43108ed0800f002c21f800708e6018c34e86b51b8619d432686e71b96017c04c80b7190a448c0518313084e334a051cd7d046608bc62880a31ac102de003847300c61a7435a8dc3087e1b9c6e5805f1b8e19d4005864d0622019202fc00b0df2199435c8d61046208bc10c8c511afa34e402188470abe017c6e684f119a502661228063000e1a7435a8dc30c9a002c6e380991b921a9c05b8c85096a36e403240b78d3a001c35a8dc30092099c6b08231043231441678d3881331a7400380630d6a370c32686750016026464282671ac208c4117821918a235f469c88470d1e37347d780d919e9026634e80071b8e091403186b51b86193421f800b075216dc1cb85ad073e029401b84b500ca09e442484430f9a34e410f821d18a235f4021854d1952026405b818d0e6e06ec89d46e78c9a002c2db85ad0cd21c3c6b086b90c3a371c64284b500ca212441287b9048a46246e484431a72087c10e86e68f7319a40f98c97008635f43b2c23318a11c3e118822f0dcf31448628d7c8d6b001c21f8f990d3a001c32f843f0ef21ddc0ec86830c8a005c35a46e38ef6275a35ac7790eee1a0c3e485b70b5a1dd437b84f901ba0a7c69c8d61042e0234628469d80c6001c239843f0ef216dc3bb85ad0eea076435a869d0cbe1a0c3e48645002e188c37b84f901ba0a7c3718d691a82085c0468c588dc712b44e5469d8d6a018c34e84ad095e001c239843f0b6e16b436d8dd1191a1b9c371469d800e11cc21f800b17d2125402188850d391b8e003843f0b6e16b427c80dd0dc634a4118854d18791b8e10f82190dc51b9e0248267221e13e2371c54d18811b866568c9d0432326236dc7790ee647b2278c2eb1b81018e00384730ef21dcc0318d9d0cbe13c43698da089e313c435ac43f000e3e62278c69d00c6367432f80071b3211cc3bc877703b21a0c32284f118fa12c44e544f180c6367432f87770ef21a0c06e8d310f9218746ac821709e2312234ec007087e16dc8ef4063800e11cc00586750d3a328c031885711421ad46ac86b92292368235cc7790ee6199413486da8d6b002c11782311aea3124862925f0d3d1a76003843f0a9a312410f8d3101ba3e62031c06322ad110e06e84f888471a0c7cc416ba1f63e62051c26702d5019601b9274800f1a742478443000e192c33a870b0846028c005876b0d3e226c87186b5188a087461e927f00ca30d235ac007001601748ab469d812e001c221842301461a740058773188a2d9c9388d850ef60214524469d80161dcc119822f012e193c263c77b17e9001e2118007014636046ec88b318aa131c93f926a8c3741ac30644c7916649b462a4443800e028c2218dd70eb23762221c4230886108c00384c70eb23642263c233043a131c4598c3c898f14843ac8c6488873634119821d18c214846a44423800e1d9c21187611bd1108e3b380070146002c3b08dd91b5a19d492f88b318ca1a7c44e907124fa459c67285311eee028c6ec86751a0622cc632842302da3392211c8b318ca1d9c92f800b0abe0c4c7d08665048a015c6d6877b0d3e22742d590710c2e459c8de84c6882b08c46ac417f80161a7a07cc64d0df6) (q (ReplayFast.packedGroup 6 0x34a404d905680bb000c931803100ca017c02e800324c619bc00582171a7a440404dc85310ba143c25284871dad019621f850308463152021c0430a19017e0038105020235a437c8c7480631a64001850d00860492003c5030006498c33585b70b5a0764003803100ca017c62a8c41013213dc34780dc8133310462a909901b9017e281805f000601442db85ad110a13e2032c0030a06498c40784228063000c9278503005e18ac0f680070d6e1dcc244854f185212c44f48c08800f140c00180070062015601785870c5500c6001926300621a3c00384870a1a010c001926300621a3c00384870169010e03f83a907560e7c5b38231061d00c6001800708e200c2003c0031e76161400340318a063e62003c003072e3cec2a7850d074a16dc35b85031dae32cc19088290e9640ba001c0030a06001c04d867b00f601940ec8007013642643238055101e010c001800b013236746b28031095a4394082880a81330764003809b2132191c8d38055101e010c03f80030016028c4269071113a08c45b38349013235c2051c4150085026e0218007101e026c05a821f046234a204dc055000e203c02180030016026c6ce80310ca212b4872884910ba143c003880f0086000c281847301f6040465692791911026e021809b043e34c204dc00300aa010c005884d20e2227410f82331a5a452433987611a990156003880f0086026c6e8805500b7087c6a040558136001c02d8ddb00f640dc02a405b80aa026c00180070146350433d86df0a06016a051c09b000e203c6e8821f0085026e04d8007101e000c281847303b21be433286b92132028c25780b71911028e0ec80070cca4264001850308e61ae440780d91b39026e001850308e6026c6d086b900a9026e003880f0086000c281847303b2026c6e886650d72074204dc0430062000c32690dd20e2227402180030a0611cc005805504661ae46c287610132015a02ac055000e203c02181d91aca35a410f8665213234a202ac007101e010c001850308e608c436d8dd0800f010c001850308e6001c02a8db3013636dc35c81d68137001c6ca80551b66000c2818043001616dc2d6884d20e2087c44e8d350886327c6dd40558086001c6ca80310006140c239800b03b2197c04d8db70ca212b48728849104a028c122918900aa36ea051c0071b2a000c04d8db7095a010c018800b0ca24394422865f08261de43bb81d91f3e213c00b86450d12028c69a8dbd04360c546bc40438006140c239800703b2010c32f880f1b2a026c6db84ad1f3201563bc877700a9026e001850308e61b6a02ac68313961912021c00700aa3134021808d0006140c2db85ad10050156001850308e6076402a809b00be316433286b92132049206ec219187903666ac82191a6102de63a821918e1026e02a84190006140c239800b0ef20ea43bb839f03b237446ce8c550df2199435c8c89213219146b284af1a7a1a346ea82ad050611f45a8405580be0152032d03700b70a6c6f5405580aa1064001800b0ef21ddc0ec8c5518ba312434684ad0c8a19a4630805b185201948a4889d113e41c442e88511862026c61e82191882099c8918313043a311204dc07b206e03746208c2d01fa143a032cc550cee19cc61e8c6500f640dc4608b6680b712b43249087109241c4412889d0d3e187c33b86bf187a093c03d903718810156001800b00be3154624867100b631040328c2900aa421a032c0030dbe140c23992791bd5016e001805f189212b42098c550ce2192436f86b70832140c239800b07520e7c3b983a50b660acc0ea88a316ba30a4604805b055a01245b380751f56230404d8767023e3194630831301f21c345c5405f8086220a02dc2b30dbe0ea41cf82af0cf62d7414286e080ab41c444e91488007001c001805500b6017c09c8db280bf197c4078c4d092222040f78dba80b70154001805f000e002c3bc87770b4a1dcc2d981d900b636546d984130ca2197c0328f970ece333c2ad8dbd10a214cc42280a30dc61912051c66f0d061a143448dbb1b7e34d435386fb03a61eca032c00700ca1a840038d7900be07643bb87790cbe19140038d95045a086c6ae8d3508fe3e3c30e8ca5190212d407988f680cb42e46bc8689043634d202dc0550006203c02d8d81043634f434a806480b7000c40780551b3a203c00584770ec2016c6ec8cf9101a469c69e8335010a28c2032cfad24d9015602a800300ca028c06c926e8147001c4598c4c80cb015400380651b7608c410f8d5d0d3634d2032c0550006017c00580650ece138c6f286490146087c6a240a3a34e0ca41a48de70ce61bec34f889b119211dc39c855d11ad019602a800309c608cc6c4405580061a64051822f016e2d9c001805f01460b3c05b8671045e01540bf90710466017c324800b072e0e946ba803100ca11bc1518c7882ff19c435388b1043e08cc23c8d2c80ab017c324800b1da2312402f8649001641c40328c2900aa187205bc2cf045e19c402f86a70c92002c0bf889d113641c445780b70ece11e42138c4918c201944288c29062230c223cd18f0cf5109e3b3907100be1924005821f1a623524032885118e2330c188c26724b102de62080b71f6d05fe02f864902fd0b3e117867100be1924003800b1b2a357462682cf0622002c0328c8104ce19fc8918dbd0626) (ReplayFast.packedGroup 6 0x34c45683ab0ff6461484887ef1b2e27d205bc4430832106c27c85f70755020602e8081016e007c00b8589011e240c4df83130a0e272a05bc6370c5e12642c489be8103026431e8637010217dc09c84f50b5e167c37b809b0ee618f431b862f003e0fbc1e491c30dae08e416583ad08220aac1a19154810318dc31e86f700ba106c20c84f90ee60a7c05b90530bae049421581c680bb184c273813908e6020422a805d0a36019420c84170bc2414c2bf894d121a092a040c9bf08e604e431e863709ce140c37b848f0a2a123404082cf07de02641e4812503e60d840e39169028e2cbc0a289d3053a1fc43f787e5111205e430681290bda24920a2c41b082e1074019854b02890a764e989cb123e11dc48141f38c6e18f437b83ef0c5e005c20882cb053a07cc5e044778252345a239c1390ee60192167c09b027102060408773059d11be00183a9072e0b2c13b44438836105c2f180c509a910ae20c841b0c0a03bc27c40a38596028a211c63d0c5e106c20b8b3909aa135c20ac5e10da90eae20d8417013217848c28b3909a9016e014801f00b6181c1ff81fd075636ac86791cf0f7a06f420a922f0bc245a400b8029027a108c48f442781560362211c99f13be240c4e989cb029e04a42848ef0882b016c1ff8607075606f492a872f239e36ac0fe85bd030e1dd420e891f133e277c48189f5029e17ac20a860d082632d44e98ca113ce31fa20ac887111221d43f78ca1196e274c2ed89ca8757016c3038609039e04941d542858b8a0a8a0e4d0a5039103ce1e182c8810316f40f7818520a5016e49e85ef01e6180c50c83f322de49548e7872f00b60f9c14288f311f6435c0a58c4b2086163c040405b8c06286492a872f20f20fcc8e7916f01e624f42f7805b12d6258c821814d07c6221c306858f18950a1607985ef0eea182406b83e7035e410c44381c7050a0494167860c8827272c284890280b70fcc1b4907900b50eae4fa87a9135d03763018419003e106c01280dc8697240c28589be8627106420b8313200e11641a4c4611cd10c563ae8c2e8627106420b8ffd00be405a188cea902523ea2187c12b0b7e4502186cd25111107f60c381fc860f0ecc181c60d10f63aa2018c3ff239d00be018802e859f170c2e089cc855b04ac92942a38c1a21ec29642958ff21832142c1850bc6414a141c14f24ad090e1b681e305b630aa118c12702f107be2e285c1122d029e05380250c7a461412182d103de08c491982828463323c1ea81850ee60c1c118428387aa06143b980290c820ba4118c407075907be00f8017191e4614168808d0c6e081c3b18afe814f3ed464783d50c7a18dc317801f002e1b5c0de81ef228642140468763003e0094078894b014e240a0f7c3d50052005c3a88409061a07ba117d0a5028107f63ba916a83df15ec0a041ed9a2a40c429c408b811605f20ebd173029a3b1a0eac40f1c6d074e0a583671d9507461f991ce82ff0f540d2416b86ee3cca08fc3c3023d054e2f08344828b17742ad4139805a23fa092c773030a1794829411f85ba0ddc19040fb85ba0ddc07cc3ed06a903ce20c801f08360094281860301bb41e487640d9825248da05bc01f002e443400240b585964172053c93d01ae25ca051c3ef21e1026e4d787a713f1026631e86370c5e19046c3806593f21e8c4fa40638bee029a02fc467100d017600f8017011d016e4b1892b19be473c4b540578fe221b429b40558a6610aa028c6290c661b5a021ce011cad00c6112802f04523f4a017cff704423f9a005c6ab20fe1b4a003c5d71dfd000e001850d072e0e940058007090246aa003c031000e00bc6e140318016000c2868397074a121c8a99276805f001c018802f1b9500c600580071afa000c89e8764805f1a6400580030a1a19ac1cb83a50e160c842a8862b21d600bc5b3400b800e000c286831500a2372c018926300861a4c6e6864b0df619ac33782eb00161a7c44e91090e2a14c431590eb005e31441188d6080a300c4001926300861de420b87770cd643ec28683150cde0bac028800b114e120479d853100aa376c6f286490ef61a7c885829480ab000c2408ed7094a0144453803124c6010c349866f10520914005805500ae19248c48ee70d3d015600580030a1a0c543bc84170eee19ac02190fb24c61a4c02888a70902148402a87750f22054a02ac7730eea319462e89e90f222fe2018c00324c6010c3448007105200c40a28dc28087001c00188290086051402a87691b85015600380031052010c0a280628087000c286831505661da4018804309023b5c2528055012e000c931866f10520914005864f18c21dec324869f1dce185a02ac0030ed200c43df805b0006143418a87690062010c240800b00aa1dcc2638d4880ab1da410f80308087000c0038d3903da122410f8c508063000c28683ab073e20a418180071e6e370a003c00300a216dc2d68503000e12241a58092800f001c001803100aa010c02e880f03fa1efc6e8405d8006498c6db8db30f7e1a246ae82171a69010e02a80030062001c0218db70f7e075a021c5030006010c23881ec80870764001866b21321a640218055800600c4003866b03b2316462687bf101e0262018c0310006140c02a81ec806310fc28187790006105c3bb866b02d6000c931800b0062019402f805d1aca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5bc0b68e5c85570abc05882aa8033006400780c88c4317f422388aa8c3b2dbc569426f8b9e04a404c84210fe61fc4430886d0972166429b4241848209ba24bc61d092e2efc2e18ba9133a18bc5a583db0f4e1ea43108bc7178a2b5426385e507aa323c5da81a50af61c2c38f85c102422ee42f480e7177918be24b8bbf0b862ea483c87a7178d187624b8bbf0b862ea430e86238f522f1230ec497177e02943108ad50b862ea451a85ef0f4e2f1c3118b1920f22d2c30e8ed88c47170c5d48497177e1e9c5e381a1133a2c842a74621892e2efc2e18ba9133a1e9c3d48bc70d862f1230ec5c31752125c5df87fb10263df435b87a91f6a2f1225bc5c7096d125e51a85d90b862ea42c085850b122ef45dc8baf0a3e021c0df860f0c262b540c191730be605343fd87ff0ffa1f6c3f287c11f2a05dc2b183710242188c21f8b71178a0f343b785c9034a20cc052849709f2034c20181068b87170c0e18bbe8b8706f456a85c3191e1c2c2f283c70c3a2f1c1f5864d17720d142df8b71025617a45de86210c8118762e18fb5191e198430e441b88361e7230ec3f3133a18722e1c1bd15aa06145e281c3177e28d42e185ef0f462f1c3ba83f3239e2ef40a6862f2086221c3068509176a178c24d90790c0616ec5a5879d0a3a0f9c3978c4a8c9b1e8c2bd8bc4802f008400d80168c9717bc76c4649815209648f1464789360f542f286d11a3203146778c6f20d119062f28773030a16fc29c851d0bfa16ec24d8641176918861f585ed0b7e21a443990430fee06b40d78d15028e034c54787a3178a28d417d86471696188437980648bd345042f48c3e8c431cbc3a486208c8f0f542f2899d01b6153c5da8b190a1202b4040464593562232320c53d0842160c5d740e78e8a1c642ed85fe817308e405c80e7236518f624d89ec8c6f17e492a45ff8bfe1e62317ced90c5741e45a542998bca3ed4647854f0531189676381ac8c4744745b8812b024e2ee48eb8a8e8c43185c5de461f8bf2175c3ce841b2115187638c849883db172c09781ec8c2f053482445e990da1ff22edc6ef0dd21062198c331065a3f1a2d5cf4d065e3cfa2d2c015003a02322cec02d11f9164630190d48aff1e242cf85a70f3a417c23b454f87a6351c38d90730d8e106220dc68b20e61aac20d454d8e8e31ea2a5c6ab0d1a10620cac10720760652217c42f01821352290c3a50ee60e5c001831d0e59143e2f78c010c1913d60258c95087a199c3c64017802e3542278c0171a75139e00b8a7689a7005c6da44c7802e25ba25ac0172421036e00b80da8967005c90b44a9802e1bb209ac0170269129e00b8b4c8933005c51f448f802e4782244c0170e9d121e00b8ed281cb005c0724451802e1142071c01701c5120600b8d7688ff005c6b74479802e215223bc01713f902c600b80b0867f005c19f4473802e3332221c0171995068e00b81a28857005c8f44423802e441a20ec0170f15106e00b86fc8833005c322402b802e00aa20bc5ff156d10561bc90ac882715448b843ab838e06c42bb4313808a10da10fc003043e343c69182f5197d087e87782f305ee33220f7c003043e08ac683418b80da04e63148206814f08341118c3c8137000c6948d0b0422310204cc1290321020e3b9829107590196226808280c7005c0c5800480b7004c895401780c604e402d8017013501762fc8798802f018c09c805d00ca005c05381c6802f026400b405d80ba07bc14ec607219d07be1d5801700c604e402e8419083601940de922f230a07bc14e87ef111218342f48313243e13da1d5c0630272017420c8503236e104a04cc2cb013100a61f6802886870ddc85640dd87de0b2c8314099802e0f148a1805d0c6e0fbc11c8d628103479c00fc7dd0c19005e0318139002e247c2e2801f0a06016c04089f901ba262a040c099168e02041a2422f877a3aa2014c37704c9005e04c85e506860f1c00f863d0c5e00a400b90730dae132c11781a480cb016c032434b87d630fa1a1d22f030a0d0c2ef90530c7a18bc36a8603075507ce81e81f3044208941068fca83e707cc107917c862717b42f589e48553060c3b883eb1b8900961f9879a803f105402e8419082e0aa400b8025018e017420c85a3082e105405983130c7a18bc36a8419003e105c64791930ec61252189c9bf083a105403181390c7a18bc20d841708460d2c2f183c71a961aa4189441d882a107400f9190883b106c20b84d50102135a04cc0630131105631e862f0dae018c02e8419082a026609c805b013110562d191c28757018c8e1809886871dcc3ba806301310b3e22e84691ccd018e02e861300c50a8e0048fc31f81092e111820d044a392a0fecf731efe085c71c41f39f7a084c7ea416b8a3e04a4253859c828b350c8b94125878605aa06ec5ed054502de06b82b91d91020631e862f082a1b5a02ec0810272016c02e408180ba184c06e861103f9017631b863d0dee0174215893d13f20fac04084190836105c05b8959024a234427c84d50bfa17dc05289df0272051448f83bd0b8a48740ca4145816e18f4317808100ba105c20d8419024a234426986d507aa13e42fb8139003e005c04d8c8f0ec61d9c04681f2824b020402e863d0c5e106c20b84f50846352c09286d4816f18dc31e86f700ba10ac49e89f90102105c221891f016e) (ReplayFast.packedGroup 6 0x264c4898237032e02bc09787ed1f763a62123c183076e1dc40ec82db049e243c4b38d15025e02bc3f68e99048e3a6a127c2db03061dc491087fb225d086e04983ed07e60fc44ae8947124e25244a8890b1a2a00d601a87ec8127086c04987730eea023c127895b12ba1e8c4aa424f81261dcc4f980930436023c3ba81d9049e263c0f18d0b0586241a127c63f0c7218c432187a31b0d086e04983970591024e00a81dd003a077c0118093079219c41d68061000a1adc82680ce8127024c0ee801d03be102c12740938126255a09dc1db03b207ca049c13b0cee19fc0ed81d903e60f1c35b821b0126122c24884d713e61aec4e44093802a0074049424f875a061410d8004849b02a4482421b802a008c063413b8cfe19dc20583c3043604ec4a3421b878e0054011821b018e093210dc1db03b20944127821a849b076c0ec8695049a07f410a8ea08d2b076c0ec8eaf1be60844751467783ba077c33b83ac8cff018482f867f0d291a7610c8e3e8d2b16941e1813b11dd086e71b81fd04363dc209dc40b078e0f0c0ed81d902760dcc342c1fd0cd3393c1088fbc8277076c0ec813b03fa08541168e348277009c00a813b03b6078c10682230cd2384a33fc06120be0f1c1e1867f0b4a009c00a813b03b607641618669010a38441068e128cff18fc31886d503b607647c48fc50816083c7eb4677802a00740118185018e0012328c1dd03be0f147c98f790759193636883d31f2514c61f883c920bd0a0e0ed801d004e077c0b2920f02d1087e35489f283ff0b144ab40f99202035c4b840a78e660dba04dc1a70389023e0478631002a0774013864303be0a0c0e181c102761614396809b081e103420481ff075a1dd410f898f13022634488892d07d617d43429163028e052c07c89788137161401380150506070c09d81db003a0764053898111de1a1404d808d010a3854708820f1c25026e00a801d080e102c046809a814f161401380150506070c09d808f003a14c4203840b011a1934093809b83b607740ef81d910ca0eb404d80a7197d193600a801d011a18c4321872d004e04ec48c88e712421a1438686b88a63009c00a813b003a023432689190d0a14c2326c015003a0234093853183b607641b981fd1e120834781432d8ba2488a07cc1db03be03e2141c581131226b40478283037e14c41dd832d1202277449d837107ba30fc8218839080a0afc83c8970865b023c14181bf0a620cb43d28906865b0a0c0df808f0a621e9432683710776250419689e28c9b0f741ef89408a63263432889b1127e24144f083af07ba0cb68b99043107231a2141c283011e0cb42c289d4865b24744c481c505060cb42c289a4865b1aa46d58c2f13ba1cbc2e88c9b0fda209c922899c8507023c3188015004e190c298872d02821a7c35a81c50cee0a0c6d5832d0d3a005400e870d0d2a1a9c473432d931a19444908905077202141884283811e1a7c35a81c50cee18c432185310e5a19fc196898d0ca224844d089e107720a0a196c027003a05a400a853102821724196870d1dea1934489814f12351936770864d0fe2265c4369140865b24444bc8983065a053c30e467f811e1a7c35a81c50cee19fc35e870d13111af604789f28cff19fc4c689210c9a268233fc67f0f4a00c44c7467f8cfe1e9401889a28cff19343d2867e8cef14c44bd8915136219dc2e5870d0fe221b48a089a70d7a264419682db1aa91af60ed81df07ee057c3a6835e8d6b1a7c00a80270a6205043188643011e1cb400e81bf13121ad44d888f50e1a1a9a35cc0851c411ad64f9870d0d6a1ae43d289408d73076c783801d004e15340b1892f1dea053c19a89350e8a3caa35ac70d0b920f742f4858113b91aa63d289f68d4f02140468e208d3f04ac4c4469d8f4a263a34ac1db1e0e07647808d150fde20ec1dc83710e2e0e1c10684048d0b04a40958910811f184c2c48015003a023c34286390b02114c2c286310876009c0a081db03b21a544be86930252244464787670d371d8c5e046958c26162400a801d011e18e42c084530b0a18c421d812b137a1a4e34986951e3e119478b469588b6117c78c46939c32385c22b8e1a8d0b16140138581002a05042c4801d130226ec3498933011e23e404381bf1232186409386851bd91a4e4e8801d0c72114c01381a7029a05944dd8631002a10ec00e808f11f2021c7138e2908ae184c7154689810e05f2342c0a9015625448c289c28cff00c44914619802a008c06391850c3119de48a8d15134919d60fd8f40865b0d9c1b5897a83ff076c00a801d004e061c0c28673027607fc0b18675065a24b4488814b19da33a465d832f02e604a46808c3313020d74597875d0b0e33c46798cf708ba25f2196c027003a061c0ff816303b607641968d2b1a1a33b4663833505ee363c3ac8d8a865b076c0ec867705e2339c1968d048cef33041968cba8ceb009c00e818703fe058c00a81850ce604ec497891312f2049c65d814d1fc2265a0ffc39d030e076c00e802703be07fa339c015004e077c0ec9113063d19c60c2877307aa417a334c947024e242a0ffc35503fe0d5a328c98d06e226c2327c2db20cd0f961b183e48c9b0d8c91841039622447c0818e0701fe3a5a320c0ad015629d2317d25d14350abe1578e2b1ea605cc77842af855e386c0b88f12855f)) (q (ReplayFast.packedGroup 6 0x7643b487630eba0c8c1ad80cf011e26444d087a913310a5e1fc8296881b086c0ee81d9233200d2115ce4104563f3c1088e86845708ac1098e4c81270cc4049420d880207fe0ff833104190a5e3a987471b560a5a063c3af018d086e2ce821b081a1ad22cec59d081b41e4206459d8b3a086c36a820c881b0b54207840d0d7e19cc2ce46bf8d7e086c35a46bf8d7e0b5236ac40f081a19ca361c59d13e61ea44d646bf83b60764207840d054a16944da46bd8d6a167235cc14b06d636c20cbc19713d51ad64f987a313ed19ce0e18673011d19a683785ba89170df4047421b8662086c24587731aae073416a83fb20bd122e3b9848a843710341e982d683fb0fec10f4197832e086c4d941d383b607640fe81d30cd11aa61658c8a8d4f0f2406d469f8bc21e3234ad07723921e621a8c351069a0eb2103c1d9005608fc2118d13040d0b963a082e506b114962928cb48cff0f547df46778cb619643c246718026003c0b446518d0642e2017c02f0011148625a8c6689670de425941d38566074a217c7770a4102662f1842e80ab172c04c403b8076015202fc46300bd19361cc8c068c870f145d940178026005a1a1c3ed068518fe24987f48c33125c54745c3800630e21c3c0031a1509561db825485170e1c14540e987c203a2195c381065511ce1fa8472877f0f441df45ab879a1ca2259c3f50965129e2fe84a68a630e8c6af44f1875e1dfa18bc185062d114631c845089af02b4830447986f211e2265c3e3227101f6075807c89130f4c732441b87f21222192c3c907e60bb620d90ce852f076c14b42a583ba077c3ba83f30759087e3b991f0841b087c4d641d383b607640dcc1fd041a088c72240f98ca200d2063c3dd23ea337a041c3310ee6031c1e980f920be355c0418650836f02ac16440f9818e008c0dc82ed080e10241f783ed064a193430c81b722ee0a94013801d02c6170c49d80f903a626220dcc1b90995124615f82c88373031c1e98143066206e41f981cc8373031c1e981430662135a063c0150046124406386710372102401a41b7803a008c0db80f0837300540118491018e19c40dc83fd09970cc40ffc1ff0b3906e619881cd002a008c24880cb0936031c33881850342067c3b9863f0c72050c0dc81b70dee16ec07084cb2099124619884f10a6200b4248814303fd14c619881cd09e30cc417683250812135e33881c681f303e449d449187aa073a0ffc1ff1359020e0ee81df07921024041410b8bde042a245c4090522417a241c2c71359102e29f906e86634474047432583ba07641e4827500690bb60c387730a610b2632580d70f850ade093861c854b077c0ec83cb0639024e2c0840101260712126c3250ece0c72049c24d07fe190c200808f0eea18c431c81df030e13c4068891d003a009c48087bd136e0a942008093002a008c063801d011a255c05486948507147c0f6424d86ea023c31c81db0c86077c141872f0eaa0de4339838f06aa093435489fa849b009c00e8165011e19cc1e587a513c217c44ad891d011e1e941ef867307960e3c0ed801503ba008c12680c7120a3ac463981b110723a5447087970dbe0a1c15889748507023c013801d050605a448e81db002a076415b83cb059226844f089fb0e66053c79e8f490422023440d42c9811e1e944f189a3029e0b247dc8085120d0b260ef81d9024204a4192872713b10ade0478027003a0a0c0b4891d056e005400e808d05921e944d08e3312090b264fd89a312ba241c1ec880119a90ade4f087a513c50a0e0ed837905060d6a154c2131879093e2f790d6848f0adc2024143830e050a10dc7a3136107fe3d389f6832f1ea43d389fa82ff02a40c741438eea0ffc82f413b8f220a3a097c5e502fd024e4d681ff120100d601a837d01260e3c0ef81d9063e1d8c01a837d0275033e067812f0b563d2a097c33506623ef2067cfdb06623d3201ac0cf006902de4d187a3133100d604983f1006a0fbc4948927125a0fb4097892e806b00d405b412f83b6076415a81fb03c63dc205bc09307e60fbc4ae83ed13460fc400e802702c6052c4bb801d004603c405b8906806b00d404983ef025e024c00e83f107de008c0788015028602340cb81db03b20ad40fd84831ee2035c0f188ee832f005400e808d03b62b6c474414381260fbc00e802307e203c41f68015004e07644a489a112f223c411b82b9245e0edc06b82a91d9e05041768ec4825f250c1f683ef12c2257c3b8818307e200740138163029604bc3fd89f0825f0fb41f7896106ce0b6c1db83d7103e1ec465384071e9500d604983ef07da0fcc1f883d7006a033c4ad89fb131a24fc4d0824f12e9033e067809307de0fb41f983d70ede04bc0c185ef0286263c4ae89a312ee0eec11b82db0f621fec86b41438f46033a097c0cf01260fcc1f887a31281033e047809307de0fb41f983f107ae25544f78937133225b41278984806b1c2c64780150046024c1c787890bc2033c2de8027245e050c1f783ed07e60fc41eb821b006a263c4d1894112ee273c49189d9076e0b6c0c18237032e02bc09787ed18d620c201ac027002a050c123892d12f225fc48880af006a4802123c771076e091c4988933125e24a4484819705b608dc5844247876e1dc40c18247123225a44ca89c3046e321a123c183076e1dc40ec824712c2) (ReplayFast.packedGroup 6 0x318c05980c31e76195c5e0433b830e126c28b85f70baa1dd421985bb018602f4293833b090e112c0134795847607ca3c6c47314b21bb43ca878c8f2f1e9460d4795876a300c5b1903907b60afc3f787a51076306c202854d06d62ef23c6c6fd0d730ed457c8b6307ce035c3d282bf1836153435c86188dfb06fc55644738dfa11cc5ed44d79a36059225ac53f196911ce37684b5155a135c52c81c1078217dc83c85850b122be460d8c0d17e20fac2fa8c7f0252021c8b187ed0622051c0a59043177a22b4069847306e6235c07d8b968b3b021c62344d78dda2ab425a81c114b20f042e885850b12167434a80a515f2135c5b1469591ca436c848459d8bee003c69f859c89af035c04282bd032912d625a8aad0dda1e346018a59196e1fb43f990430fb641e457c8c1b225e2ef41bd8643166a135c2c48bf0896b296455686ed0f1a1a5457c8c1b096a2d8a34acc030bf24354869840d14b232dc3f987db0fda209c05586370e5e17e48b783f30d2a1d3c3cb8af88d2b18dc39785f922de1a543ca8797972e132c5de4795957a2b4456283e106ce0b6c81346958bf245bc34a83f314b203cc1be8eed05661dfc2c2858916a62eb45ad91fc896b0bec3fd84b518051e4e093812917191e360e086ec8f1740ec084426f8156141c137477f810e489a3bec12922c510ce2fd81870eea32d4293849b0a2e424486c8433090d1bf637681c317b5112e22584728ddb1bf460c86ed0e511db612d83cd05ba0de489887df002e083407189a88973029420f84b88ecb438414747298f522f6a376c6fd0dda41e438b46478596191a38ac2c324811bb63768717037a181c92a872f1b562d8c5de87650e521c545cb47659b560766105860721aa49541f8837d03b21d743a88eed03d22f845e0475187e21d3e16880f28e830db45b247178e2e306239cc50918051ca65cb852d15591c5e3d18c1a8e2b0d9c16d87ed104e2bf2376c1cd0dda1bf60168a588ddb1bb437e907918351bf637681c714b22be460d83f30dfa0acc38a85ef16c61bbc281850918061b0c06285e318c51c5652c8b63166a1c3e32580d707ce08dc3ff881923020a3a37ec3c707e6450c0b3918316c62ef40a581fb057a3cfa37cc14b0a1d1bbe06b83e7010a0af4623433783f60cda376ca59005a1e8c60c46e7805244d41a1427f8ff61ff43d8882b04fd1b8e38d86c38c061b0a370c37303c6261a36dc93921ad1b56009852e8d871e7439e81d8869b0fec83d411b869a046c03b81688c8f0df4847433196420cc22acc5e50da2346424d8647018a08142ac84da8d7f0f4c8c284351a3a199c3c346bd8e4e047a073c0e714da103235ac7490e7e00aa353c3d30af518f63a68028886310c4219840d0676074c31e87a08cff111c24d851519b119ce0d884fa82eb052c0ba408f8c02023c0dd465b8a2a10b220ec65b0cb219fa065c6030bca1dcc0c281ff191e3ed459083310e321c7c20e80e70b7614bc01080130232032c09744f58bca13d231cc52b02ae04c48ae433b8c7232d2195c32b067518e629380e48c631774192461f8c0e11da27ac603064910f61ea85e509ea04bc0278859087a198c33f45db8ece1e2219ec1fb067917368c8919d025d16d664783d518dd16a602588928b4b17dc63380ef184611cc379920a8b3b308c84d84728a9f1edc6f0922c8a9710dc21a800f20a914f60d388a48a770ecc1b8917b193514861fe82a489e3053c27844e78b9604a402b8ee089a70b744e244c780ae31fa25ac7ef196d12ce1ea82a487f30fe415244a9810a0dcc0be44a7878643fa24cc53b0b1e14f2247cc9b23fe193a245c51711c5121e2d480e509fa411c4db86ef2209120e03a88d4808f011c8c3813c88f317b42f78af488ef0fcc1e485e105d911ce28b86dc888717dc28b91ac80cf019c775442b8856049c0958a98885729f40948b80883b1984356802a802b005435342ed802a0bb2192c0150649106e00a8520883300542a5440d802a176a198c0150a9d0a6600a829881cf005407342a5802a187a14bc0151d65086e00a85b4841b005426941ff802a131a0f9c0150969036e00a80da83bf005425941dd802a12a209ac0150269076e00a84a683b3005424c41d3802a123a0d1c0150835065e00a848681cb005407240e3802a038a0b1c01508f1050e00a847681f3005423940b7802a110a049c0150345023e00a842a8107005420e402b802a1062013c0150055007645c8788802b0054198801d080208340138035912e0732013c01d002a0cc48fb401d802a020c47a801501061dcc10d801d081a03e41f684072326074c1b688f0802b086c00a8035078a009c339802704360054206801d2326074c01a83c508220fb47c986b700c20a941b680b71341009e10d8015006a0f147c986b700c20a9424586bc804708541108e34802b0054013848311e900560a18027058e1b0c0478093002a241c3d28904802b00540ee801d00461dd41fe84e68287009c0a182c7057623b20a1c965004e0af447a4027804e086c31c863103b600740ec86c30b1246743528ddc804f0074013859d03be065c14b8143071e17320a1c297003a009c0a1816283bf167400e8027011e077c1bc81630f7a07fa0efc08f0436076c0ef81d903e60c74191838f0eae3a340ff459d83b2076c10d859d0b4a37722cec21b03b6))) (q (q (ReplayFast.packedGroup 6 0x105c3a280e684bf28f43d48a5c836f06dc3d387a9184102e605c91850c12097c32281b684bf02e48c287a70f5230843a98031239a473c5e28b0116d20e741eb82bf0c96097c8218b9b10720ebc8e540b98afa02e20dbcbe50f462f8a05cca190172151c7568f91036e1e8c2f68be317aa2f446478fb50e161adc306888910be21ac25b8583179906de0188be481731e9c3d480b9067606dc3d487a705d234bc1e587a920f242948e7841716d22c042ac840d09220294228433b867635fc0188c0b1566308428480ab20722d1c3f987ef0d6e2184444834d8976165c306433b80620ba68528c20836f35fc0db8c131606302c55985ef0a12109a0dbd0790e8a473c20b8399036e039e38d80e7066106de5588b6918122c0415f81b6817328643d487a70c12073c0c38031173a304c61087730bca1c6c6478fb51a8e1b1c19d8b6b01720fec63381dd069a233c0ab82e886770afc1ed833b0b062fda39ccba5174610845d046898796413a0b0c689032d05660b08159017917fe03b857684bf17f469787450bfe1e741cd839907962c84206852703d2114412f90408e27142455046d59dae0022362cb9f182a345455a41fd847207f235cca0314823454513419183222a6a34dc0e501791a260c48f9a8847126c27b8c63081902f621180bd004d13162628a07024e28a211ec23d04f119b672e8fc9042e3f4a12fc77504be0ff416a4645806207322acc5090aa71ea460445478a122f42269c37909a5149e36786c90055108e211802689ab13542a384d88a2b397424fce49090f087473e430980060c22228c39b03d20b5413a4349a00e017c1a48ffc85931bdc00582c88847108c24f42ed808204ba164c23d04f5098e2df85c115d1080658181758f462c0209bca5f0f462972084c1a905f605d49178a59230a008410086090d8204dc0848c1b181a17b406c420180422ab20bac1a90e36080417d4109955a02ac60140c187c605d205dc01b001e0502010c2fb038619b40d485e514b2008409780a5005a470c06086c10d7213442938af9010a042405d8b628213192c06b8f9c818306a417d85e52386323c3308a59038600b40608021025e06141e487730592149c24380c504c60fbc00e82ab05da19b457d80d3014a06a417d8a59245e154c44687db010a0422176c3ef05d90b260d482fb0bca29640e180c1004204bc33683c905920fbc20e42c9805a029457c82c916c508061f986c2818319b452c82fb038600b41008afb035217948e18021025e09b416880a5245e325405d8b350c8a156205dc2fb0352296428186c10a2a02ec00a80c108a21a8422487130929080617d81a90bca102417640218d120bec01083ef0332070c33681a90bca06141e48a59245e429464786d50a6a080420ec5db0821080638c91c30cc20f246f1922f0ee6103c20e86c5002a08044a790970d35080605b80f90402045c1ad805b02811076385802d15f61adc09086c10aa61074444885f10d6300c6068b35015a43d425d46d5859608e41df468985f600841f781a90bca0bb2010c12105f6070c33681a914b200841f983ed005a2bec8528af9172e494c5de4559981a16fc3064553883a1832010c19905f6070c0d4855900421a2228ac50b17e100862f2818507921dcc91790a523861b1401090ab22b614542c540218042045c2a9468994b20bec0e185590cda00b457c8b351806042c5b1455983520bec2f282ed0ab21a22366d0bf09511b0639c8c168d13048417d81c30cda06a452c922f214a00b435c8afb083a2be430688871116410c3f2864b09522d02176c3c90c060bb2336c1bd05f512668f980b288630dc409386c085f71b545ed82fb035229640ff8c1b07be4614218911d0b122e5c5f885850676303217dcbdb0daa06a452c82fb180641e460d83df223a16245cb8bf109322ab42e7826f0a7630343538430893344745cb8c8f23ae1c2c606842102560dc424c917f0d110cee1d783710256101441f868885f72f6c36a81a914b20cec6018b6305f62ab42e783db223a14ec5cb42fb87b6447406581bf172e306c57c83af05f6410c41c83710809032e1ea857b0195112e00d845282871c6c0a1443d828647aa20ec5bf0b822fea20dc2e9206604ba158c5e5066104de2e285c1153d02e61e983fb030a08e42258773017203bc633841b06a204dc05f82b1087a04bc0ee804d083a1c7c366866c8eb30dcc0bd473d8d9a1b1c01546d594b200b436a86fd97b61e9c60d46d5839a073c44b81a88d73156439c443188622cd2293c2c31669121e15e8b6288630b145ed433b96c60afc5ed41b78a1206da146c62d216d03a63ba8607196a149c29283ff086100960fd828d01d21b7c397802486570cac05680ab14e10cae59480a9153d06a619d8c1880bb0cac0d4872f0ffe410c02e881910721b7c3b2432b87ba0dac0a581a90ffe1ff48218819105620e41954473812e2f02225c777215d0cee19d847320f21e5a19dc4730dda0cec200844b14b10cee5b1833b08e61004169878d14b21bb43cb849b057e17ec0c385d50eea16ec6178b350dfa161439e87591b9e3034297877b02520464786444b88961ae2219c6d508750cee2398401067610cc225c18d038910ce19d86ed08e61ae452c433b88e61e3437687a51836145c2ea858907fe153419d8c2f062a1d84361820b0d9e) (ReplayFast.packedGroup 6 0x3ac07a8323063e369c0908fe1022e021403e869b0d12144c28080d3021a1f5c3ec87db0fde1f94446817d0c1a0db42f68bbb152231fc5e440f5893617f413482671e7619447ec83ab0a0103ae30480b9078a002c0218769240a160c032851b0936140c2fe82b30eba15f455581d10ab2021403d81eb0a0101ee2b884e51fc2102408940658b0602e430483c50016010c3b49205012e1d8c2be81d100ca092c042850b189e3a0c10884090012097479d830902b239a42998e1a80cb160c05c800b00861da404b875d0afa074409f85590496142c1578fe10ae219ca021c00b00f6010c2698fe0808701ec2c180b90c120f140058043240a025c06080650a3623745e0800304ba079c7f08409075a01f416f869a80cb02e40e885830086025c060827500c901ee00580430afa01ec3a68fe10ed6314c0af89c50e0203ac8d181390e5901ee2c180b90c120f140058043240a025c159857d15560744060827500f6146c0428bc11fc21024001826904ba099c28691db01ea07ae069810d0fae1f6c3f7888d0c1a17b4362815918fe2aca07ac5fd0b0615f40dd834f0ae215648dc407b812e01960428514808712442c180b9012e1d841be837b001607441e286090bfa44b411e8295093612dc125808500f63f8409184070006143403e804309d213940d886970aee14ac21381eb0d35010e4a581bb0ae215b402184c901ea019214ac58304f3025c304851b04f1076e39f81da833b19b4747822d033909d6285824b97ea1e8c5fb423d8a162d5456d8bae83b71d243ad81da84330024108c2191cba08447e44219844e490a10ac7a31811083618583ac83b71cf43c34159a47230420a4d2290d5105061dd8a84819f18a40a4402f83122022005c5830172002c06785e5191e3ed48c283c50c12146c28287670ec610441cd83bf04e200ba067c5830172002c852922f1f6a09b409791850d8e323c29a81bd05960504134840f0e321c6c0e886090a361d8c0ed8edf178101ee042807a81833e148e090770406472489440918bde0a54325407b9bba092c34e8e3480cb37e410c8df08017024410281210172002c2f180c506fa06f46978647030a06341e2849b00f603cc0928c3b07360e7c7968ceb04ea1b24293831b0d6a1dac2c1856d0d063e8c042806501a6033c15e861915820db406040cf819e125a03dc58301720244204800b040a04c40e8825b06fa06f42be8647030a0f1404b808500f61d3401490ad02b23e3c1508351188a170c1148c5480f702f428180b9010a025c1598205024206f40c6807b01a6470410685bf021a1f643ed87e5111a05f4306836d0bda17bc56b40bd8bc6031489390db22b501ee04b849b040a178c062818500f602f48e89119110241dc85191db04d22f02048c00b01720df43238091024a160c304851b0a0a025c04290e91caa39740cec2151c91024605c82b3001615f41be81bd0c8e07440ce858301a62a9c304851b0a0a3adc04880851cd204343ed888d0c1a17b42f7847915da1084573419d8b060672106c0850c3246c45af419d817207442fe800b06fa34bc3238185078a182428d8505012e021472e819d1dda0abc11e81db0ad2099c0d085a300121a0c1148e7c833b0744628837d1cba17f40c2819d23aa16c425084a3041a113c27d8edf0b4639243418486847b0abc0d2857111a1002e05c800b018a081411e82c9878a151a11ec0b9001615f410281bd028217f405c81d1001608142f180c5037a06140c683c50c4201ec1d49143012e02142be82c901763ba41019081223208f444087490ab2157c30c8ddd09aa03d46938dff066a383226acdfd1be20cd46f743a983a201ec31085fd078a1024207857d05923ba488c85590d6a3dd43a691948593113479c87770752000c293827a80f7188424d85fd09aa13e48c685b3089a168a005c583001602e416481bd078a450c2fe81850c12146c282807b04720fbc32180ed08a2025c0428c51075a420c3b08577089a13cc6b1407b8a0a182428d800b01720b240de83c5228622dc048857d028215cc157400b8c12487c05c83c50592450c2fe8185001608e41f7864301461144701876100f617fa005c5830a0a15f405c81d1059206141e2857308220e6c1cf800b034206648ea84a10c7613ec88c91470dee1ad439686830ed518ee2b8844f23220aba2b9c58301720f148a1912d0ed212de04b8279810a395472482191cf9002e25b827900161b4c31d81da8593182490f82c901720b2c0de840f033215cc888807100d20abc322c5830a0915ce05c81d10592066420782cb0afa160c2828097055e15cc2b8855909f5168e8f786f685930b2405c82cb03a20f140de840f0afa160c0a08505012e069415785730ae215642d142c9817206f4165818503a20f14204840f0afa160c28286450ab21d343a482c88c8b15f45538efd09f606942b8867b0242468c32285ef0c1a221c44590430fca192c86b84a9167d19160ba8ac10e822b5a2acd119228e1cb4440876a8a8f08e416586430a5309d425b855e82831c0c69f8140896f09e4332827485930b2488c87050ded124620780b8847b451c37b8527047911462d987070759109e29487071eea00aa206c50916b90cee09586cd0c190c0e3f284a885d3171418140e78256183417c87c5112102e605c825f147a1e9c52f91cf0732)) (q (ReplayFast.packedGroup 6 0x182407381cc85331e9c52f40e78bde002c09b80e70a06141418585fd088e1fb411e8fb500a20c1414c40e78016010c09b83c90ee60fbc2e080e714ae06147da8c8f214a014438f871908fe3b0c20d40e78016286c0218137079248bc3b983ef0c121d341bd9233012a048c0e3820d075a3ed46a782d900a20a643558335145a29541db81e306e6039a19ac6e114550c6e858914286330cec598430b8bde140c52f80ed0a090ba68cf8834855b27fc0568a6885432b743d38b02852b0484898426382520a5210cc887111202e682187ef21ae0972021c0b903a2010a0b0c5091449010e0218b5d008602e40b08b6b245e17042f68b5f00162894585850902ea18340568a7911123ed464790a510be21ac35b870b168612ec09590f482c3010c03ecb6b0f462da2021c0430c1602e410c8277245e06f403e81608433010c305858d01722a8c0de82630dde2942021c0b903a2010a0bac5090156042e094806500aa165c2ca87f30fe2218443684bb02ea14e2021c04318160c2c05c80430542002c0a482ad021648bc10c82e9048501360268caa85d308dc63b83bd0342304c3f882e90d6e04a4436859523a648d2156c00b043205240488abb037a29d405782ad23c90c2e0218a5e861331dc3f987db19550ab63eb804d0fde1adc02a91c30bba2cca150c0431816002c02180b9026e08641508b03167a0ab4176c1bd15650ab611b81a10d763082150c10b16790a560a5862484872acc0de8b0282eb1adc14a404381721dc43d185ed07d205d40058c09149e2cb43b983c9245e0ae411b8bff04862bb40c383f10c0206f455083bd0342099c17486b705b2140c28291c3075a111c15080428487002c59685ed04862ed41689232854f069c52b426783020a9c8ee41f983f20d0a121d22f17fe44bc15687fb17161fbc852822f1541064606686090a361834444888d0fde1f6c11e8267021e007c75d8173032105d605c8175001617b416882ed07e206f4917923301e60c1c2848a1b146a28241218a2a860f0c1c5548a8506762822183c307016a0a14589430797722e441218b3085db002c16880b902ea48cc2c182ec85e72bcc19d8ac685db17b4282860d110e222444690430fde1f6c12e912f142232ac55c417580161e8c3c781371676042c0ba878f026e14243d18b3b037a32ac5588d250fad00a6014813e803f007c3bf42a386da0cf2150c09f206a348213bc27715450a56385923484f3326c587426384c648bc50f4277a45e35fa0a0c3c1028109d638c802a84cf425411e425d8c3231dc58c423d941231dc50d40af8c82282c0578a1c84330ae459e421786d6495a0afc3d102bd00768a3801c84230c6418440e9830e03a2033c68100cd08361f684a683ef1ddc29241eb836e432a084c00b0211076e23a915e835f0b2c847403b8caa00ea0d0c3bd0c9106762e2860c8293142452f40ed87d603b2086c12722c503b622385fd208623840d781ad01a6051c7fd90470dbe465c2bb40eb8b8216fc5ff40b9943202e401881b6816b170405a40b99d5a3ed464786610bca02e43b98601030e182436b84a10d5616ec2c1851b0ace40d206ccab3060e304a060c5ed017f0ef417440b5815e0362051c12916f101362e087d70fb6217c446834c806b00d40e7404983ee0134024812e80f700fc176401da2321062005c609017201ec00582cb078a0fbc208823902be05240e3400b817201ec16583c5228602e403d8609014603bc0e380ed0bfa048c16583c507de104411c837d08a202d400580dd1ac623048d386290c6615dc3699083043d002e05c800b00f60f141f78609038e41e409182390de6007409b40b587de0b2c11c83c5016a11bc13b80bf034203ac90981f4814701ec2fe80b90c12048c16583c507de104411c90d101461bcc1f7837d08a23ebc8d387610aed01ee03d867b0c12002c2be80c1230a1c6c2c180970d7e141428d8a47090a0d22060c07b01821d4c0ed407b81720f14005807b03d6461438d8583245e182404b85050a360a8c0ce837d0abe1c84024812f098a3c1470d82171e1501ee03d8583012d01ee30480b90812103c1e281eb230a01ec2c186090a0a146c10c407b824609a412e810d0f0e3ed45a3821f002601ec0e341eb817207440edc00b026d0586526922f14a1057e10280c50a5100763b98fb50bca0072086c77304d209740868720803b007439e41398d561a0c37b410d841a1e1a07ac2f3249903ae2fe84ef02c1016603080590d6e109203ec58d16b21bbc13140658b8a0362021c44711a1002e05c83c50c12002c02182390596450c63681c68087160c021871b00fa1214304800b00fa19ec2c18043230a0194282851b012e15f435f871b069203ac04b813f08563c8c78982331c3501f62c18043230a02e430483c50a361c6c03e87630d4a1e243418ef880fb0194021871b00fa03ae5a387230d8e1ad43b5407d8b06010c05c8609078a002c0329205012e0a445e0872104d209747f0840900261e1c10f807ba4563e2a032c5830172010c8c283c506f6176c0ed87690b42167c20780650cf617fc10140658a0a09e2021c0b90c120f1400580430ed248140328f8f0182314c7f0406580861da400580652346057c7f040658172002c0218609078a1da49028583012e01940e8857d056617f4281851b00f6126c3ae87631556) (q (ReplayFast.packedGroup 6 0x170419a825e822f142451e40819d5a01960b081bd003e05840b58081015a30bc39786070c6217046d58065155a2aa450486190bd614246b340658b82045c2f5806514a608f451a87ed029e21d482841178b8229640ba8c0c815b0fc43714081803e05ac08b922f0b8207ec2f580ad141229cc2849095010102b62f585c1015a0196284860d061a0192056c5eb0b82286c52f8a53047a02b43b8819083f717042044117803e05ac0b081090bd60fc40c385c1245e097432380bf06fa0d143918b4701e6167c13082690566087c1918117027a003c33882030376034c0fd85090c4e18320fdca25146a0db40fd91fa84bb17ac2e0825d0a120a84542833b15510a8628485c102ea0a14073425d8bd617045048a5f1456294c3b8852d050a06463f6834f0fe105ae0b081bd032205842e0801f054206a42f5825d0a1208f42828a0914ba1fb43f8876f10da05ac2c38a5284bb36ac2f585c10c1a222444587ef0fca09740f9823c854306440b083f1003e182437682a10a12282452e83690d8628d40a782b706da28ac30e837d24050a86304801f02c21bb42f58191185e1cbc2e0860d110e222444588270fde1f946d582a1029e07cc504828506da28ac19e864714490a8651a8bc5196e18620c8c3bf003e1c5c2f583bb0322170430688890fde31dc18241918776007c38b85eb0b820f1409b85090c1a02ac444888d111602143f787db0fca043c65b81f30566450c5e241618322295c0b084f515ba064452b816109ea3ed464786610bca061400f82a10dae1ab4355877517b605343018ee30f3216ec1eb872f0a3a312a150c19114ae0ac40b0c19114ae058456e801f048605342e0836917520f8c28782198a12097a0b0c01f02c22be42f585c114221424306888b0fca07cc1b48ad482c317bc2e0801f0c121bb40a682a10c0641e41b4925502c2125c10c872f05570db43fe882b06790a860a6850f07c609e61b4849684871ca45ee4219a1ae30fc1f3862a8323295c0c882a117ca052400f82190042323c3858afb0b821834444888d10d61f6c852922f0b8209e4121922507350a8600f821914ae0084647870b07aa17942e082ab05420d2c2bd841a8557007c10c8021191e1c2c57d85c1055614249178a110ee2060c1a587fb10d6294c28f910310650aae647870b081e429491784188323086452b801f15f6170401081910a120aac52f441b868a1fec5ea8b7b10d64892155cc8f0e16284485286a707d628ac52981ab825617a20c8cc8f0e16179420d81ab0d4e0d145ec819116f906ae20d8c8f0e1618344438889208621ac0d590a50d4e2b2c9128af483573ed464786610e1630fc0d583d707ce034c85286a70e32109c16582390555109e5b092251689106e647870b081e42943538419958e0644579440f829a0fac2874409981a2ab40ba8a58880f049c5b74219803e2bec10c83bf0b82183444687db026e32ac1824219877e18240f58a570402007c38b814d15f61704306850f11160f9c1f587e516d60b2c3238137063608621dfc509026d0eee55987a3156108ee393823a875721e42cd85648753053c0a68acc8743053c3999050873732ac5164279972a09e452a4243962a090c50e438b829a0db433a434f90da05ae0c0816a869b1c3491242658796061c1fb837905ba44c45d3831f1eea3cb410880b704c90cde0a782b6866b1424306888b06331f940f942b786ce0ada185c3cb19c50c260a7814d14190c1e3c98a8102562a92106c3e104190bce1e587750e462d1c38d86c70afd08ee2ef81a50972156a05fc2dd07ee061c10f823b07963dd405f42c187420e4c19042658f2a0352104c3af0582078c104838b05f1081e67183790d5e42346d341e7942a31dc500415587ee0de416e8f2d0796061c7ba80b704ca05540ad8147215a02140bb812122620c74393842f03ce081c67142798a121704655824386762cca10cc1bd010a07cc56b8b73029a1d62106c36d066d07ce0a7810a832304ac4654157895614da073d22f172102fe1bc87231e5a2e9c05b81f304c9010e3859140803f007c02191cd017e1e9c60540bf803e2f4400f80e703a2302c00585ed0f462cb4604922f037a2ffc5508645017d042e042836d02f5039e00f860901ce17b43d18c0915da293c9178e9317fe03ac5c5812b067612a4281850501da1f82073c1d1003e302a05ccc9b045e2e2205ac27914dd025614c8a3c803f1914021801f07f6061c3048095001602bc3b98c672452073c0ab8c8f1f6a0f5438f87230e3201447c5847e815f00c40f54095803e069c021800b20f206f404a922f017202bc05a40b98086007c04a922f037a48a400583fb0b8217b4183837d01e60acc2c18190812b06f4304921f012902d62e082430216304a056c5ed14a602d4504409583a204dc0058305015a1b640668ebf06123fa2032ca73212a0194598401f8086473430481cd003e17043048201245e3a4c5088509160617b4179401f808641e4304801f0399013659e87a7163d007e073800b003e14242f785c10432183200fc043003e48bc3b980e70a1217bc00585c10c121d341bd9233012a048c0e3820d1f6a1adc05c80ad0a12013205cc3191625007e07385090bde002c182801f195617bc3ea80b90fad007e0058305015a14242e0860906360acc00f858304950c168448b3c81cf) (ReplayFast.packedGroup 6 0x10c0d18c2f0c0e0424397916f16e20db40a781f3228a0cf201ec0431456010c01a81a303c20ffc8e786070f1e182401781a103f611dc3768a85162617142f584a5046e086405483bd23c61adc3f987f10fde1f6c40a886d11120224129860d0a062e0c01e849b085a2e420fdc043006a3ab40f0c1bd16f5068e02181a302aa074e8c280be8347010c01a8b7b03460f2405f85e107e20b4420e41a3808605565ce87a3173502260aa808883430ae458941558a1628aa04fcc5b0345010e04f81bd02aa010c01780e98c0e0ffc1be859124aa1d0c361875d0a4e3cb4776906505be03a487e41558086027c08ec3c307fe0df446f409f808618240e7860707fe182444b80af03f630bc04f811d0101027e44b82d301021d74105825b013e161c32b876115fd047612d82050e9604c407281d3241a22ac2c5409f8c0e126c0c387750bc616ec1e683ff0a620eb408e89b7013e034208ec11d151a2abc29740438086055405f815305da1e8c0de8ab082ab02fc0a4c1b70bc208ea021c0bf02a6010a087c2b90431010e09b81a107d218240db837d07e20f0c24d84110566010c08486ed060a478c08787ed0a16205c0a4824a808706dc1e183f106fa104415987a307d21dc42e28043077a08dc8f180a904ce1fcc3f882d9102a21b412981e1063e0c743858727024245046084043836e0f0c1f8837d08221e8c2f685c5060a05543f087e30fca21d4435888b0c1a140c285824b047a30440c78042847b10b413690d882ab05540f98bc48343054c09b81a102121d440db410fa3c61fcc3ed80a90b8a22f408780d3010e188412541a18936068201ec1290a3e450429b877b007a1eb443f884a834317ac2e281b706fa0fc41e18411056608f4182823723c606843f887ef0d6e21b4444860d0a06142c610824b0ef610b45e18c12847b30842f585c5078208f43f187e50fde222c5938ea90c1a029460985030a164364125423d83e605545e3404398222cec5e281290086099211dc345036d08c644b81ce829318840a4867e843f00bc44b80be843308dc0d042158f522da20f5c7a9173500d601a84010c1207ec3d38dab173a054c05f40358f5200d452e8a2b079e1c8c14c8c8f059a00ba01ac7a9080218240f58b9b0f4e00d45ce41eb83d608463918345191e178401741eb8802061c3048081178a2da41ec82bf03d602bc61787750c0e1bb439785eb0422147428f8cb5182108461b5814f0aca21f4420882f186d07ee6d581ea83b30b6c1f0922109b9064e146852e828b0f740a2416580f205920c8c11521f9063e2f883a082f3049c0bc81ab03221f820a4c6df029105ae1ec83b1080a20ec0c0812705b6207c3f78193031e0be417e859304a2092412a40db87fa1b2c0b580db0722076409a82410055076638c90c082d718cc378843c80930f542f2914d0091050e38d83d316421b8c19883990286431c13a878682871684363873d0f02050c384414981a64482076c3cf054902d624184fc812717d40764081805e02fc03281fb176a41e405a81bd15da093c3fe882b02962d7430192550e5e0a8a017c0bf00ca007c0178c03154217141b480b501260ffc617872f02920ecc5da814f06d6020492b8b8b0e562ffa0a4c5c51746053c0408b770e560bcc5e78b1b1942279c11740b58aa62f42056c36b0576347c151408199361fc43f2820301022e8a049c7b5005f02fc032801f03b2295c3038c2f064a18c439785bd005e2a7c50285eb1b561c4c30d8148805f076405f8a570c0e0c942de8c2f0e5e18c414e83c907e61dd4032801f0c1236ac10880ad21aa02d43918b4706fa024c33186590cca369c191858b005e04f43388041136e45a458340b58bd602d43f687ef10ea2224306907902d62ed40a783e1091e32845c44211803e0194304810914b21b04594832b0666478a0ecc0bf20f202fc52b8dab03b2295c304801f0dda2a8c05f80651b562e2c5da8367029e06ac550420786e606aa101c367035507ee1b480be8357101c64d41918b1e1f1a0a4ca8b02922a720bac14f029a2b3a0b5c40d144103ae0758a7f02562a72075c12702522e2205fc0651816019405f87a717a102fe07581bd003e01940ba80bf180648bc13b85ed176a2a845ff814f0e6604a4828887710fa1f043f787eb111601540bb860d0202293a05fc0eb02ea0f243b98065037a2a84527816b017e2e2a0b5d22f17fe04a4296816186061fc205fc0bf0e46081c5a340eb82ea019452b8161191e48bc8528aed0e162ffc075816b171505860b08a5682eb019410a410b8ffa1f94085416b87d606aa0b0c01f004103668a2810a817328cc0548b16804f084411f8026816b02e405a4065803e170403284010f5203640b58161185e225c3978c191b5617ac24b836b029e05d430688871112222c413887510be1f9442190510aca05e45cd8c110b32147409083cd047505d644b82188293053c82840d98f4e100430486fd03d603642f283d5191e0d142bd870b173a304c0958149119503662f584010c1207ac3d385c1156605d45ce872b029203620bac7a70bd60524142416b80ca1004756416180ca100450c411787620f6c123408186e208c2032c01f02c20194040816b112e17941ea8c8f0dfa0d142bd870b16f62f540958117119505ae00f8065048602040c6860903d605846d586190bd6))))) (q (q (q (ReplayFast.packedGroup 6 0x6f41004001805e0dcc03d80bf0bde00041828109040a03140a68121059218941f3807c800300bc1b98137010a02fc03d85e3078e0bac12282c303c600cc04680910a06142c125849b0132005c0ea88850c42000200bc3ef082238e400b888500010246175807b078e00bc05f85e3048a00cc0f181370586021400480911d4a0752048c2eb005e02fc2f182450066078c1b98137010a3a9471c408d834e00bc09b808500fa0b4406b8e3724123b3a03dc02f077614b43f887e5024e00bc254813680cf021471c807b012e0234036873708fa11547b98f311f1a052c033407794d62c6a019d1231f420692017c033005e182411880658c12032c0e54033a0f200bc3048033015e0bec617872f1b56097c0328077057e13c40f34077805e0194304802f006602bc17d8dab04be048c5d44065842a2d3a019ca19005f01940de8dab005e042406c9079006629e40918618806714b40938160805f41e403281fb00ca30bc3978dab037a07440d480d90bd602443b7802f0066077c1f08169029e0d9c3278a7303b20eac41640338bd62c6430c8b4b021e06bc01986b7034601dc5d740d9941205a451a406583a2295c010818d00ca0da430c82db0bd6180c83c92550e5e1b6c06c8ac081232ac40b48bc480cb074452c85eb1422024452b8065029a0dcc5278205018a0484164862507ce2892048d0791436289411b8a1107ce0edc0e88a590bd618240fe8c3f0ff621ac048922f191e294c385830e8123074452c8a1107ce30fc3ff88190ff6060c1f98a5d0ede02443d881e106f642d43a3831b0dbe0acc14541fd9422074452c8a0903fa0f249178a5313b60a0c51a870b217907f65128a1103a2296450d823707ce0edc52e876f01220da451a4091830602420fdc61f043d048e16d80d9829e0364106401f803e048a0fcc3b703c60dcc18041f780163aaa0f5c00b16f507a60f58b7a83cf188c5d441e195aa078430c41698b8a05a20f0cbc507ce053408641df96d20cdc53c41af8e1a0a0a0d1c5c502d22ee20cec39123f1028e0518131824e04ac54a40c799be05440c183af018e0d8c16d813082d3053c10141598b7e17a20a9c3e1034505262e58bc2826b17241a64133830e07f2032c4a500c904c61f0827e825f16fc19d41258c06108a091c2ad151504760909162816f0edc0f180b6821708941118e7c8173134409740b786ca471a048c2db071a337a00ec0e1003a411a047c1e71471007e05580b88017007c304800b0399007e047800b05d6007c30483ef035e02440408317005d02460d782cb016e071a019c50b0065023e108808104220bac00f808f20f206da047c08f05d6007c00582110122063408e8c830216186208ec08f04220f34175801f07de0df400580910bc60614085811d092d042e83c810b026d047616e873b0b56077c18f8ec120d9042e0a5810b049d024683c8200811f002c52b4089877a096490040778936196a013c3e30239005e310829f0cfd002e00b82eb003e01dc323860900163374013407785d6007c00b83fb017e0bcc040402787f6061c11c83cb1ab6191c0a487750c0e03442408c2f06821b3c0f4875d0a5e4194267827a802f005c3958027010100ce044819c804f0bac00f8575002e15f4175801f004e052200bc2eb003e03bc00b8077005d005e00b8033037a0b5a019c2eb003e15d40a982eb003e0eec0ac813702520c14042822f0fe21f945a48176802f005c0198077a14a020200bc2eb003e0fec0798153002e453c0db401782a60bac00f80330246023c1fd80f3036e26dc6178d830eba049400b807680670bac00f83fb01e63ab2013c605030e07dc24d8c6701de15d439383c306fa04cc013920d012214041d281dd219a00cc3518d7a8123367c048803d1af5009e1e183fb030e0b743ef811f063e2e9c01341258e4a04d4068412385ba0fec0c383cd0eda1cec0ef40e38ec60c8a05bc23902bd02466fa8d9e80ef19c439b816900ee2bfa047c3fb0c72096c07189a9011d00f631686290ea9007e01e801f01d200d40918125056618241b48211010215740e380b7040204dc1f38c3f01ae0c1404887ff046e1cbc40c81f90511048e01e803501d2007c108812304020f9c61f87fd0fca04dc0f98bc50f462f1a048c14d07ce185c62581590b1e161c048824a82470fcc07982110102182409181c702621d2c16841318bc60fcc6c1855d02620fcc3a740b785ba0df479683ed078606141028f75016e1b9a098c205026214bc08bc7750c0613fa00fc01f042206a200fc1e1022e03a40e8800b003e0f9c2f781fb026e3b6406b83050ffe08dc15c8819051e1b7c33f824b0a1616720fdc153003d078608b8035003e054c0e88200834708dc15a916c823b16fc37c40918a16024208bc0e9006a045c5ed87a90422306208bc01f0292054c3ba8753239e0e741eb8523023a068c3d48bc5022e2ac460885ef06d6098a08bc5ef06d6052c62b86252086048441c8205022e2cea0d1c153023a05248e784170ea62ea436f83d7049e1ffc40c800b147a284c58f80d72241047656e87a9160103a65a1803d006a0844304807d1582071c0e88a2504f22d8c12783190ff900f650c8035807a2d0c01e8035017e054c03e4035806a06f40178035037a03a408e408990f6478a01ac03d006a2d3a021c065171500f60218a2b007a) (ReplayFast.packedGroup 6 0x2c92091c5f507d62bdc0d6411b86e204ac0eb410f8a2e175424c88e4821342a484d848a81b718a490a40d18baa02ca00fc01f1de63d5c0b98e2e803f007c78a816d1cc1007e0b8816f1c3d00160c4801f000a065a031c14d029e2b52002c0610d6e06140c3800f000a018c6688424803f0b2c8cd829b059603441f7801f072a0e8c06d800f174e0ba43ab88dc803f04242dc8395030a169c1d190ad00c21adc06d800f05d226d4414829109b618bc0428c43184e0db400f40db910a036a084c395030a0e8c19c40d1853e0a6c16585b9030a16bc0c380d1012e071c28c875e81a3466c0684063800a018c1d3839500c21adc46940db936a213c46e40d1936a3e7c46e4003874a000c18e40af819e43e2046c0d1011a2b1c084809581a2023456381bf14562a1404a8b8b015e043c5c840af811a2b1c0688a2b037e2a1404a8b8b20721fcc3ed80ab015e2e6c3538b13058a1dfc06d410f84de036e2c48b82812b03440468ac7037e2a1451580af1736175c8c28b130152043c5cb809517223b843f987f1102a21b40a4870b0f0a1adc7be8b430236036c5ce411b811a2b1c06881bf150a02545c88ee1015e2e6c8c28b1314561fbc41d83df195d043e2c080d0815f03442c2808d158e03445c880af173a07043d28b7a815f02345638dab16e202bc5cb814f011a2b1c06881c1037e2dec5428141042d04260e08b7a815f023456380d103822dec0189246813717cc0a6877c811b023404c809a811b28ac04c8a8501a202bc5ce87750bf2020c31b90d317361a2c0a085d120f21ba45a180d7057a02140468195171602942ea85170936239463186b700c2086a000c0010469041e0008e628203000451140ef800228ea074c0010f55039e00087ae81b300045c740d180022e62065c001166d03060008a82817f000428840b98002301205bc001148902be0008099150a2e6404a8b91025202bc3f69043069616045cb40af95a6345c5cd8b8b230a2c4c04ec3bd02fd02660008b990b0200045158099173a0fac2fa8b990bb206140d38b97029a30fc3ff87fd0fb61f943e080af16f61e945cd877307aa3ed4647857b0cc21c645c886170a3e063c2b1872f0f222dc405c80b700b644540d280a5013a02fc5a1815d11320afc06b8ee51d8a05cc08340bf87ea0d5c171849d0aae193204ec11b06a21abc07c809c816f1cbc05b40b986c2331205bc001087e1c641ea8a2b1732176430985890bb62e0c1ad8087067e38c427d80690b9902be00081c3173102660008b9903862dec04c83d50a420fe45a18b71145601761b5814b07ba0afc06b805c813328ac0008b9903862dec2a68b7106d6052c5cd83b507ba02645cb91cd16860afc06b8db08133000404a8b911732070c5bd854d16e20dac5cd83b507ba005c30b8b430e5e019a04ac0010b0a2e62049cbf524962f32048c7b7009e1a52046c5cf01560652045c6590851020621b8de1008a37da03ec7770ef200aa03dc37506da28ba035c3b505760dd46c9406787fa3a32032c06f08a50136276856a8093000403540439c9e3f4c0808eb4806b000458e82c3147500be2fb85ba805b000452d40278f4a2c0a00bc2bf07b6350c6884015800200b2005c6ff0a5d0006000800b03ee0052005c00b004e000400b4015802a00040f54027802a000430481a7004e06dc01781c91d5500be0008027002a2dec30481b7214a4682013c00b002a00040f481a700c900560058015004e461402180be802b00bc00a8001004e012401a81bd009900d601a850b01de019c5c1404d8086009c0008a8501ce2e740608b12809300045634043a0f200540008035158d009e00a800102aa005e56380d10dea00d200ac017002a461405f80150286005a00ac017054e323c38f87190e163ed40268049005e00040738b9d00860fac00a80270a06142c0ee849b1706381404c86a10892019c5cb888502b2125409080b8804f0fac2df8027081e143c24b8021028e0dec5fe40678a0614245c580150de62afa026d079009300bc00080e90c961ffc40c80d7002e0b449198b1302a62dc200bc1a70c12012400b82cb0472190c0e3815f0101005e0008155005e07440d480e90c96035c15e87ff0ffa2064415801706d200045b8404980020554026800102aa012401781a10e1d013683c80e880930004589402f800228aa012c5510b15005e0a88024800300040178017009a074c0db4017802e00bc00081b7017e1784365824505d60b5c0f8804907aa176c38a40498c1200040e74017800200bc04a4001805e000400b8049017e46140de8ab90092000401780bf230a286c9178b31002e323c38585ef02562cf41f5812f09520564281850b0fc200840498b248093000400b81bd00f60edc647870b245e012457981e3010a0dcc095817d025a0c02024c001002e323c385818d00920dec30c824f0e3a02da024c37303c601ec175801700020914024871505a209f4033407b800248bc529812b0b7e005c647870b03f20dcc41188370fd2489452c808b0b06291a00bc017000248bc017807d017e01ec8c28b31095216fc3f187ef1d2229ca03ec001245e01ec00b82eb027e0f2417582451a9e078c1b982c30dd63bda03dc127006704ac5544017800248bc1e4802f05d6282426280bf0a5a46142f087f114361e24410870b03f1000603d802f0002)) (q (ReplayFast.packedGroup 6 0x5341b981228277021488e922f01ae2fc461f814d1039035e0e1842a814f005c1f58a59146e30fc003922f0ff61c2c520886b0386052454d40178092005c54d83b306ea100405382fa802f0dd420082fb002e0ebc053d0590289005e3d2815d07d630fc82188390f4a05545c28017175e029c1c0806a802f0fac61f904310721e946398b250ffe20640a6818502c6320c5ab8bef057e035c00b9049070604ea0aeca49223a289a0a8c14f042d043621a8d1d02a1036608680d91e3211a478d40d988ce119479140c186e60db45b6400180020364060415980b6437a093c127111d055e7da9235238a073a0aad11d0802025429e91d702372fb408d858105f501762a68baf15ca017401641539e76481a0a8c71f238902de00a80b68263173c43587ef1d5204a428f838502ae20ca063c0a9018d00d61638034817302e40ba8bb0805f175424d802e824f09140a8886301522a5a03bd09500ee02a454940a3814604c453d4033811a049c0194151a12a218a0a1cfed1fea116c72e41419e3205bc7ad410787a20bba06cc12901b104065e780ab152903be08380ef0576040209bc6b109b104be0048fcd05fe3922096c5510321026e04d8e3b04663e9204dc229044e39d202fc09b0692017c167411d8ade11c43e5410d9c2e386c2318e1c81db3fc47fc84af1d79032e2b58b04817305d40a58aea813f0dd41b68ba2804f009c580409b8692026c23284571ce9026e735845f1ffd026686d843711261a7a033c0b9013e4474604806717a2047460180cb15da026460583eb03862a8404d858517fd032e05c806703822f4204fc0b9013e019c5e881c115da05342c08c02813f023404c8c0b00ce2f4405c81c103862bb455083eb0bea27c41dc810d0ff630243f78ea9245e2ffa04cc06717a202e40e080b900ce2f440e18aa10c6e1cbc0418c0915da02640468d530fda209c265854d176902660658aed0172019c5e8863707e609f41be81d10a9a0c9c6018bb523060e2a033c099011a02e488e8c09013e019c5ae80ad154200b405c81bf0a9a04b45764099805a019c5ae811d180602e40568aa106e20ebc00b907480cf019c605811d180602b455080b90f4a03b46048aed223a475c046811b17fd019e08e8c03015a2a840c2802d01721dd41fe84b318120ed4033872f0a9a06fc5da8aed06d60dbc1f2814505b20234162904b013104b602e8bb4815b02e42c0812d18160f7c0568c03005a02e488e808d025e2cb405482c5018d04be05c911d011a1a9c8648bff0e160a0a096c0b90a9a2ed401683b3180607cc41f806a823b160405c40ed837e02e2065d07916b9031e1d98430815b1e94604409f8f4a302a035c3d9197900ce019808c805b00b40358a11018e00c6016806b142200c452e812f038228f40568a530b96027c52f83df0a3e4474046853b03da1c2c864925a813f00b40358a110062297409781c1147a17ec1ff879d01da225c397808d141236ac51a836b029e027a056c0ad00621a9c52e40ad805a01ac508803114ba06fc50481c1147a02b452f911d011a049c1b8899b0d6e286c1d883df24b6101441d8813103e0822056c02d006229742eb806b142217ec31883ff091203b451e81bf143602345048371019628d40b590791425027e0bc858d035500c6016806b142217ec04f8a3d0f4a297c1ff879d0e5e00c452c854d146a053c1ec83b520f202b451240c7837e282204fc06b02822842035c06b005a027c52e876f025a296408e8a3d0f4a297c2a68a3507ca031c3978067144904760968a590be601ac016811d14be18dc39786db0a9a28d208ec12d14b2027c52e806b07d604741968a08823b070c016409f834e027c0e283d5025e027c51e806b023615ec529409f80d604b452c922f005a001c3858a53005a070c1418a0880d702340a88a35023a027c0358a5e813f027c0a18a3c80d7027c51e802d223a29748e68137144a410c41c806a823b00b40a88a350b0a04720a8c09f02a228f208ec02d223a29745298a59013e28f41ee86170e5e0ed41b58733028a297c03382bb1449027e0aa8147005a069c04f811d02a6297c52c816713e21b9c08f86bd0ff6070c3858a5310d605245044155813e297c1f585f5005a05540ac81c314110566016911d14ba458c094858514a505560a5814d146a18f452c411d8e5e051c0d3809f14be0fac2fa802d223a29740a98a5902ce185c52981c30d7a04745044153813e297c4f887fb0fde00b488e8a5d0386282463f857914a505460658a5f028700b43d2911d14b9032e2a6802c813f0504508802d038628240418a5d078641e451283e7019628d43a982dd06ee29642f9814d22c6048404f40cb8282284401686370e5e052c15580ca82830704016413799be04be52c812d8b0200b2065ccdf03a2296204cc0cb0132070c58f4099966a286c0658099167a153458c805d026d0266065812f16620264096412fa3ae054204cc12f14e605340658141163e45cc3fe87e5028604ac04c8a1b1f2a054c1b58b3d0a9a125a0a9c0cb223a05463d28b3a828717cc0a6851f025e29cc0a08b1f22e61ff43e085630fca1fec43580cb03ae05dc1b8845b013214dc88e85c9167505060e180ca825f032c0c6812f011a447459d809b07d60f9c59e8137a0f22c2a097ca730b02161459a8b31029a172c103412d8b12) (ReplayFast.packedGroup 6 0x126c28b85d50bee040405690a92432036c59541a3805a009c09d8087029a38aa013c02715b9009684880488047008c01281a30d09008e0dc822d0045068e10782271c85062e414867b0316017c427800f2165062e0c58f28817f217405f41a191aa003c8bc418181ae38a20bfc51f09cd04ee0bf802c826306d48ce40378b9604a428f85f1030205341f5834b2446185c2f487fb0ffa1cc43f7886b0fca1f0402a853702ee158c0988655006e03f409d87bb0e21016646b8058832f315415485c2832b1dd430385ba830706fc02440c186ea03020b0c161030505160a28e80832306447ef4183830640220a2c1452015064672a80fd1fc5060e80c80fd1cfd05860b080d7020a39b20b0d001023639da0afce1d01fe38620aac15f02aa046c0878e5e82bf3fb472e81271fed055672c80cd1fdd052e7b2811b1eb9051607e811b2035038e3b480e2821703f47b041018baa0584472869501b6003c229844281a7034c80e8e8301fa403207dc10f024e3a0a077d02902363a1a076c10f024e39fa075cff91cc2046c7f840d381a6400c0828e6e81a7046c0c1409d86ea0db4544408381da02740414081972604a45434001800210d433383131a3a19ac07584c5010e048c7418e7f010200243bd80ab212a0bdc35f8a86814f40649058f668003184c000409382aa3a1a02cc0fb08820d0a021c49d0db9005615980a70322162400a403585e23c9200ac2b3012e024c0af8059010e065400a80ef006a034c62280431cba378472c810f01ae397c72d8611009b013424140d38202048c069410182960dfc06380ef02be024c1638bcf17a62a4c1e0814481a7052c1bf80c701de025c0ca801501a6057c04382c7020200c43b48e6902161b52080cbd7152a04041e0878b142d052e163809702be065401a837f037e03bc1e6854f010e068473481970246389c5d1814b15b1068604b815f032a00d41bf81bf01de021c39c817f032e38ac0a58ad900622bca0cbc581050105fe091806681df161401ac03501de08e4159817e832b184c28d815f8566057c0778191806a08e40bfcc6d0399057e28b817f014e08e404980970566057c63681c482bf057c0628042831f1da471240938806492200ac17f002a029c11c818f00920644049858102cd0646053817f0472063c024858105f60b1c1d4418f856631b2049c0931c55005604385890029063673880d71cf50626807901f01fa3a120c1ce7901ae3a0a0b4c35d02d105fe16382c3163d05ae4728048804b05f4012416991ae0d6a012c1691f0e0e1c684817f1c6e042409380cd1f063e0400480251e5e427c90584e3081618a427084e509be254c2a48434804b05fc0b48f871c6e033400481271f0204247c183871a1205ac25e84c30ad605b477b8613004905ae0b48f8702fe38dc0938f811e6a05aa0bfc1691f0e22cc004810f01fe3e048af8f8282d305fc71b849302d23e0c3b48f7f0306002406b8f8122a6179c77b816f1e5d060e0bf88b31c6d05fe0b48f8302fe002424680fd1f02454c77b81730ed23dfa0bfc1691f0604140bec589009105e60cc81b482d305d40b4800882eb184c02441698a863cbc23d867902d105ae0b68ef682d338dc08d816d1f02454c77b41639d1240ac082902282c348643e840c381862f6a0aec5850b12436a0aace7d096237e20a8c05b2152135a0a4c097024637da0a2d23f0621050e346910482771154872401788d6005a099c46d002d049e23380168247141c00b411b88ca005a087c463002d04262308016820b117c00b40ff88ba005a07ec45b002d036622c801681af115c00b40cd88d2005a042c2dd0109000e1cb8002818f447402440c38f2e306205bc2fb238606a2043c087002d024e07e8dfe8087010c0498d728153013422940a7858e0af45a740898112005a005c445009a1504005409d896234da04cc01701b2235434940958d0613ea049c10501fe3aea044c14323b2396422f8fea810b0de4903408381da3ae42568eba80bf125402f80168063108400bc031179a005c0448083012648bc04286b88127020c91780b70106022400b80851536035c68b809d014e46145918d1516190226041911d016d020e0618017010a2a6c5fa8c7f17d9005e3f69043016e022400b80930352337c1a58082812702dc0e08ae481072ebc2a68bf6802f02243f8886d016e021454d8007038248bc385801715c605245704017816e020c00b8bf68113160405b408580ba00c45e6405d83860122018c05d15360ecc05b80310a9a2ebc20085850b022fb40a882fa80bb021401880b7037e0172042c08516a900c60188bf6810b00c483c8bf6806300c4200878f012500c605b80950112021454d80b707be461488e8b2500622e0a042c0b708022b948eb811b0109022605b81bf016e025454d80b70bf6061c2eb84010a2e169404c80c3148e26e45aa8b2517da02a411b85cb01121adc2c080ac8187161405b40ad8a2e043c3e881091845026624d87731a321b441e987d10166030c2a28098812b02540df815515c902562008585038a07045e6911d027e10ac5f68a9b015a171c88e809506e207040638bf707be14ec82d89b92192095c09940c78bae1534244914f175e049c066836b1d39029e5bf8d1517cd021688e808c806300c482d80c6802f447400b83eb014e021409d8bcb16ea))) (q (q (ReplayFast.packedGroup 6 0x3b6c02e813f21fa0f0c80a4011806a00240ba817d038e017400880370086017c09f8edb1e76411201bc035002205f40e188d715fd004602e803502ea070c0be81c70eba1f9c008848311aa008c00c81030059008e0078dd303ae073405990a90c8604e2008c763000e1d7409b805d006a00240de8175038605f40e38037027e0abc008804d1ba63ec40078053014e42cc01140a787de10441c9819d1c05014e0258d3f02d6126c27b8643222d013609f81a900a60624044804d010e02541108e22812b15840b78e18809b04fc026923f04423842008c05d027e0e24149850d1f3e004400780530c8603c404c8fe5098900de3b1805d037a05d40be81c7078603cc822839907de197c1908ba7027a1a943818094806b05f404b4009838605f400481bd02b1002602e817502fa070c0e381bd00b6059c3cf83ed0126060402f8763023e070c0ba81bd012605f40b383ed0302017c3b180070352034c044836900ba071c02d879f014e04ec14980af0012007c01a877b006d029e0de8093038605d40be80a70c862264035854303a1029e0e1805d02a20092049c1c300b605f40e38dd3012500de5c98a87159200dc5cf409b9e32386c07e8f1e8087010c038409382ea00e2021c043055e05b40b981051ea102062b080499c5a03fc715404380e2029c157816f1c5a03fc7144039838648fc03585e7038e039c06c81431e7600e473e8009025e08a41a380a6807301ac2f381c701ce03640a18f3b007239d471d809b0426029c1a38e46807301ac2f38043003e03640a181c701ce04b40388f3b01fe38fc01c86530092029c17880810b52224c6fc80930026094424e81e51c12201407b80be81031dac1a98472809301ac2f381c71e7638fc0db8043016e007c073812d01b2050c03880f9028e0d843b3837902f6055c0b187e10ef60bdc8218b9f01020d2c024404380d6071c06c8143026e34740ae8013008501c60af818d1e420414791400d9bc2070409b81d100e2012c260843b001a18b4334412d9e7604b420983cd010903660e3806b01b206440e98436832b0de4191419180d6071c06c8013093a13ea0c6c15f03ba033478f40d981b2441207cc36901cf01ac0e380e7038619c407c4165897e3472073c06b0386071c8a88137009610ec316906f1bc213042d481c11e76059c0c38195037a133c01e83a5072e039c3b540f983ae10da074d105028603662a58629039a10ec009849c80f3063406c406ba186017c2b8814300f201ac0d881cc80d704ec03540e7849a0dfa035d23f00be15c446b8e7d1c9201ac10e815480d7017c2b888d71c92050c740844100f2441433781a506c21d9c07a86fb0f22069c0a381b102f6381c3f28287107a1b9445a88bb10ce21fc3e9873501ce03a406f83b500d501e60e3805f213e41bc2b891050c52235c475807900b60a040fa80f8811f023c62a810f1891023e066808e81f304bc09d802f032e07bc047c11b1b3901e60aa81c700be427c8378571220a18cc314844111d601e40b3816522361dac1718099085e46ec07c802f07da05cc16a813b1caa023c734418182ca059c17191ba829700bc09d40fb81f6052c09380cd1eb505860c08e26821304ec15740ef820a04247b240ed872e00ba075d0950291029e72e8e5b01fe397a029c19100a6035c08d8e5280a739440828fdc8093060c564402182c20124010404d81c6131200fc021003e05d40b08049838e3ec46e9804b02d500860ba801f004239dc73f80ff1d0d008601080cd020a4082010d0290212406200fc175003e012407680ee803f05d40248021036e007a010cc590236371a00fc1c311aa235c029804d014e382c2a18e2f1cfe1da400f81c70eba05e40da835b1bf6060c01080f70611029e024811b087e1a1c053841f01d502ce0d681b90165012602981e1039206840dc8049093604dc0d684b50ad6077a0e4cdd11b42197414b41a182ea06840f181e12022150c7af80eb82e21da407541a19dae072446b81a1045507260f181e1089a482c0e48f351f623c9c0b68f6883c707847368e870cba078c21a8439001e072446a41e38cba3164029816b005e012c29f843a83c348fc73681c318b21a6402981e111ae3b5c11541e183be14fc01741df82d600bc025843b0c5a18a4225852e831b063407f810f1e2d063679080d71e35057e0af8e1a8203025c0c68175020239ec066901e831b409404b8e8b020a05d481641898312063408d81052009077608480ff1c3507060e081ad1bc102864f887fd247e0dd405041db9e36033470b40d981b23c8a07dce2b1c4e043c71640f59d1203ec73740a980ea02a206ccf1f01b23c62068c78303a1023e20180d0806b03d401a407780ee023a068cbd50062019a024c0d1009105760ae804883b342ec024402f805e0122086c10d00910246048804883af1a5402441d58b4a01220e9c443009107462458048800f001c02441cfa45a01220e6cc230091072e8648048839315e402441c78b0a01220e1c581009107062e98048837f17ec02441bd838201220dcc517009106de3088048835f175c02441ad8baa012209bc60f009102c6024868f0baa02c409b802a835701242218c230b02120a0d2c1a503563a140878e8a8357049c08d902c834b404c73880cd201d00fe0248783007e076c848410181fe042474240ad8092) (ReplayFast.packedGroup 6 0xa46f5807508a618a421780410f0500a60aa808f02e2314200bc17d000605d42a180388023000c0be81c3038e005c0148ecd11aa06dc01d8011030a30cc0da811b02ea0aba01dc17519ea046c61a4011805205d40be81c30006235c3ae835b1d9a005c002803b055e046c008818e807700140e182fb005205f4001813702ea235400d84831d9a1d743b181c7001206d405d8183033600ec29785bb09d634cc0d1403b85c2368c18f865101c100a6000817d005205d40be8003038601bc84d816906ba005c46b803b1ea6043c7aa403b9a6605f40e3803b021e3d1c7b68f6b065e1e445dd8031176d00ee7b2821d1e89005e0be81c30006235c0008f4f1e86005c10e8f5c805305d407d401782fa070c766923f1c4d000e0be8001000605d400b809700a5005e0218005038600a400b803b007a0bec3ae87630002071c0a6814f00922bcc004817f14ca29841b487a514cd00f601d801700861d740018001038e0114024803d01aa04fa01dc00503860bec01d803d808605f4002800102ea1d7404b8089031205c42b080111ce500ee0a680170052010c3ae876302ea000c000817d038e06740ec803b01aa04fc04b8046807705f40e181c700762bca00bc02900861d8c002817d0386071c0c18c8f05f605345798017007700c401d4017808605d40c181c70386001417d814d15e61d8c647875d000600040be801701722bbc2e4803c802f00043ae81c3000a0bec02481210306071c0a68af30a3e1a640be85c70a6e21bc42d8097002d012602485611fd605bc78b40499fe605bc78e4047809a062201ec51f0d320d6c0ce803d0a6e21bc42d80170c7e01b48c981ce802f02240c481710ac2005a01ec12102de073c74f80888053010c3ae87630d32000c002817d0386071c0148183191e0bec0a683a915e62b6456f819d0a3e00c42e3803d10de04d429b8295158500f642d8a0f0246021c0994029800a070c17d817d0002000c0ba80430ec600f4024875d000a070c0e3814f008e00a40d78789001204ec0ce873902810126000817d02de025c0444047829e06fc02380d507ee0d6c09f81bb00e6025c04c40478e722e945d18bab1512147c2e384c6805302240988028807b010c3ae8763000600140be81c7008a05341d48af314c6067409481d9007a2b7a022c00503860bea021c175000200d402f403d829a2bcc5318ad90a3e172463f803100ad00ee05c8aef06d21e9457840299e263c3c06b8f108013071c0638c8f027d000e0a38001000a05f40e181c702ea000c0b383290012022402f87630eba034c0c486fb005200dc04d817305ea39cc734867d0a6646d457988bf11921cd43c881450a26055c00f80a10ef62f5a014c17500be016c0b3879f0336045488a849d05ba0c7c32884fa8013070c001805b0e6d000e0be8097000a070c0d981b1030605d40a3800102fa071c044805f0ec6000c090879f008e04fc3388265247e05dc3f187ef027637dc1ba8076800705f4000805f0eba06243b180d30df60224002800905d6038c00182c1005205cc01b8e071cd246d445f88c70f9e427401d817d038600f43388a8d00f6027406480ab029100f63ae81a702fa0c2c20a8d6b01d6062c13e80de806f05f409d4029800205f40448005038602640ad809b0023027c091807a801305f40008089000a070c0e380090132056c060400986ea028a000c17d038e00240ba801106263ec475b87b700e2010c00081830125009e0248e28804703bc7b180cd1ec10046004817d00220114068401180460044013800902ea05f40e38043237e0242013c009004e024a008c00902ea008c0be80110072010a008c02902fa00440e3804f21fa3f4416f80ed02a500a60048175004605f40e181b7038e3cec0c1825b079a024c21d8085008618b46bd803d03320492011c17d038e374c0258023062a07540d5813902d5009e0d881d08047071c0be80050012454c6e9804b038a16d410281d311b605aa005c14d004d00260088009038e05f400580090386071c0be854b035a2354229909b0c6a18a40e684330d661114217876a8023001430a400b801e09ac6e9876a8013070c0e3817d0a96235c0028441023a003c86d80070c2a077a003c3a5073e0442002c17d0386071c00481bd0022008c04a8f3b0a9600dc02e8005000e1dac1918029023a00cc348800f21b6016465d81de800b152c0d6826b1126199c84d8013085e073400580051a7d02560118035001205d40be809501f500de0be81c71e7600da011c011006a00240ba81c302fa071c3ae848311aa1f9c011805d0369008e02e82af004604ea04ac035001205d40be81c700b2001c063876302aa05bc0b88095015f0abc053ce17021e387204ac05d027d01660de81c30352018c014c17d0386004446b8035001205d40e383ed00ba01641ad835524a204fc1d282e3055e46a40a54011806a00240de8175038605f40e3801100be1d8c3ae8007031206a4026805300c60174014405380a63d6c0858e2a80a70584082811b1eb1013604482af009a014c0b98160809b05c404a4011802200d400481bd02ea070c0be81c71e7601343b1875d1ba63ec48a9865d01c6001c025805d055e06a4019805300c60fb4172835b06b210cc0588f8f07460e9409b895280a73bbc0828e0e809b05f40e38f3b006a00240ba8043006f)) (q (ReplayFast.packedGroup 5 0x70c1bd806b0352025c03180fa802b05f40e188d702ea071c009800f160a114c84d81370c5218cc06d80cf039a15540d6915b093602440838f3b21d600540e280dd1a7d00560d6817d038e061c2228397005a0084043803318610036002803502ea05f4000876900be071c86d804f00e23ecc0b28c951e761d840808767038604dc006801d030e06f48a78033005a030c0ca8c0f0a620084043801500720e5c0408a431ca500760ba817d00021da402f804f00e2071c79d87670ec2070c02d801d003e0df41bd8063060d007e019800b181e3dba00ec023004d003600981070326424a002c035000a00740b5817d000a070c0ba80010ed2017c00e81a9005a021c0db8137038e3cec3b081010ece130400f8199033e01c4010808d0256003460840218386071c298824c803f029402f841f001a304400f8ab0801b008402f89e90ef600340408e78803f147c09480550b96015a00ec17d038606a409d817502fa00043b48761020200b40438e7300720202002c17d012e05f40e180010ece1d840e3801f000a00742a5802501d200a44f4877b18be077a014cc190a96235c014814d029e2c045e2818707ee0d7c1d281de8053152c61a8c3303bd00960be923e803b05f4059813a800b05f400f817500021d9c3b481c7000a02cc91f80f51cd21dec03380311821001e0b68f23024e3c62002c17d038605d40e3923f0a96314462781de8007060c0ea80ac800305d40018001000a05f40e180070ec602cc014801d03fe323c09c81d5038900760038003000202cc32c81c302fa00a4341807d0d561adc012875d0ec6001446d85550a4e031403082e7038a00bc072831503aa0072014c49b026e02d40e9400780060004002817d0386071c003805f02aa00e407d816f005205c40578615002f0094017817902322c12008c06f213600fc0e640078006001c037806903a1001e0be91910002000c0d6915a800706dc0ba8007002e00440be81c30006235c000803502aa05c409d849e800f005c008817d0386000c00281c70ec61d7476684830d0e235409b80071a6602d407084a10056060c0da8108805700dc01587090722076400540378cee002a003c00302fa070c46a801b026e235c00b875d06b63b343b18007002200040e384eb0076022c01e839d0b7614bc02080b9006e0abc0bc808302e235b2020c31518ce451a01ec763007605f40e18003002e1d742418011000a3dbc089800a8077072c8ba81568017002c0614007802e00440be81c30006235c00283a50eea1dcc1cf85ad06aa001c27981bb00c6030a003c17d02ea000c00b81c311ae001c2db85ad002200040e380b50ed6) (q (ReplayFast.packedGroup 4 0x14086803321b6003c009866321d60594038813701961332002c0010ece000c647800902ae072c06381750ed205f40e181c7000a001c005803300f1002e032801100a1001e0038033014d001e03f811b0066076a002c00100061d9c00481750ed205f4002807f000e007c07d4005800600043b38c8f0012031c0ba81c7006a00cc70d4003800a0034005801d02ea070c0be81c7004a48fc0168c510306061c0db81370006033c36c920b08a602a40da80190376040c70d8399071e09a412680328007070c0be81c7002a436c01281750002453c91f8c510306061c0db813722b6126c00b800304e609c400d8e1a803b05f491f801d02fa070c002800d038e005486d802502ea00043b4800b0276023c0c1914f030e06dc09b915b0936005c001827304e2006c70e401d82fa070c002800d038e005486d802502ea00043b4800b0276023c0c1914f030e06dc09b810f22b6126c00b800304e609c40ed801b804200ca005c1c702fa0014006801521b600043b48175003e070c01280fb0ec204dc0db801d00460614013800b017a036a005c18508a602f400d828d0a5e045c0054027819e3e9c229801b0a5e002c3ba91611a6500960328011019d008e002817d001a071c00a90db003a071200fc17500021da40be8038803b05d4000876902fa) (ReplayFast.packedGroup 0 0xba80010ece1da40be81c700061dcc0d785db018e055c0048c8f072a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31850 : (runProg 6 (evenMask 217) (s31850,get4 s31850 0) p31850).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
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
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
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
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h12 h20 h56 h64 h72 h76 h80 h84 h103 h108 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31850 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3465,Z7736,(R u1 Z4 1)⟩,⟨Z980,(R Z4757 u72 72),Z980,Z980⟩,⟨Z1606,Z5800,Z1606,Z1606⟩,⟨(R u109 Z2421 109),Z6735,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u20 (R u12 Z149 12) 20),Z3735,(R u20 (R u12 Z149 12) 20),(R u20 (R u12 Z149 12) 20)⟩,⟨Z1154,Z5121,Z1154,Z1154⟩,⟨(R u108 Z1855 108),Z6068,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u49 Z2591 49),Z6859,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z366,(R (R (R Z4034 u56 56) u72 72) u120 120),Z366,Z366⟩,⟨Z1333,(R (R Z5308 u56 56) u120 120),Z1333,Z1333⟩,⟨(R u103 Z2029 103),Z6286,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u113 Z2928 113),Z7212,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4442,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1469 29),Z5610,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6512,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3201,Z7502,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3566,Z7782,(R u65 Z28 65)⟩,⟨(R u20 Z1000 20),(R Z4817 u72 72),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1723,(R (R Z5871 u56 56) u120 120),Z1723,Z1723⟩,⟨(R u49 Z2496 49),Z6761,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3799,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1186,(R (R Z5161 u56 56) u120 120),Z1186,Z1186⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6130,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u124 Z2662 124),Z6946,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z459,Z4182,Z459,Z459⟩,⟨Z1356,Z5464,Z1356,Z1356⟩,⟨(R u45 Z2090 45),Z6386,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 Z2984 124),Z7259,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u80 Z712 80),Z4506,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1493 93),Z5653,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2314 109),Z6552,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3263,Z7528,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1083 93),(R Z4861 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1788 u39 39),Z5984,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2518 113),Z6801,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z291,Z3843,Z291,Z291⟩,⟨(R u20 Z1212 20),(R (R Z5231 u56 56) u120 120),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1957,Z6182,Z1957,Z1957⟩,⟨(R Z2758 u56 56),Z7022,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R Z509 u76 76),Z4250,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1386,Z5515,Z1386,Z1386⟩,⟨(R u108 Z2165 108),Z6432,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u124 Z3029 124),Z7321,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u80 Z813 80),Z4593,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1510 29),Z5700,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2331 45),Z6606,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3333,Z7570,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3675,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1125,Z5061,Z1125,Z1125⟩,⟨Z1828,Z6020,Z1828,Z1828⟩,⟨(R u113 Z2553 113),Z6834,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3880,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u93 Z1287 93),Z5270,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2008 103),Z6224,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R Z2809 u56 56),Z7096,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z558,Z4374,Z558,Z558⟩,⟨Z1413,Z5571,Z1413,Z1413⟩,⟨Z2209,Z6464,Z2209,Z2209⟩,⟨(R u124 (R u108 Z3088 108) 124),Z7362,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨Z883,Z4686,Z883,Z883⟩,⟨(R u29 Z1564 29),Z5745,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2363 109),Z6682,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3432,Z7646,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3496,Z7743,(R u1 Z12 1)⟩,⟨(R Z986 u84 84),(R (R (R Z4764 u56 56) u72 72) u120 120),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u80 Z1640 80),(R (R Z5812 u56 56) u120 120),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2435,Z6742,Z2435,Z2435⟩⟩,⟨⟨(R u20 Z160 20),Z3759,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1169,Z5127,Z1169,Z1169⟩,⟨(R u108 Z1859 108),Z6080,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2605 113),Z6871,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4122,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1341,Z5426,Z1341,Z1341⟩,⟨Z2045,Z6354,Z2045,Z2045⟩,⟨Z2942,Z7227,Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4454 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1474 29),Z5618,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6520,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R Z3207 u128 128),Z7507,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3574,Z7803,(R u65 Z32 65)⟩,⟨(R u20 Z1004 20),(R Z4831 u72 72),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1736,Z5956,Z1736,Z1736⟩,⟨(R u113 Z2506 113),Z6770,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z261,Z3814,Z261,Z261⟩,⟨Z1193,(R (R Z5174 u56 56) u120 120),Z1193,Z1193⟩,⟨Z1930,Z6140,Z1930,Z1930⟩,⟨(R u49 Z2687 49),Z6950,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u12 Z472 12),Z4198,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1360,Z5475,Z1360,Z1360⟩,⟨(R u109 Z2121 109),Z6404,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2990,Z7285,Z2990,Z2990⟩⟩,⟨⟨(R Z745 u16 16),Z4534,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1497 93),(R (R Z5659 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2318 109),Z6560,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 Z3280 64),Z7537,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3635,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1101,(R Z4866 u72 72),Z1101,Z1101⟩,⟨(R u103 Z1797 103),Z5992,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2523 49),Z6810,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3850,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R Z1225 u56 56),Z5245,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z1965,Z6192,Z1965,Z1965⟩,⟨Z2770,Z7056,Z2770,Z2770⟩⟩,⟨⟨(R u12 Z513 12),Z4322,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1395,Z5527,Z1395,Z1395⟩,⟨(R u108 Z2173 108),Z6440,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u124 Z3033 124),Z7330,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4606 u56 56) u120 120),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1530 93),Z5707,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2335 45),Z6616,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3372,Z7580,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3707,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1134,Z5090,Z1134,Z1134⟩,⟨Z1837,Z6034,Z1837,Z1837⟩,⟨(R u113 Z2557 113),Z6840,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z343,(R Z3990 u72 72),Z343,Z343⟩,⟨Z1304,Z5278,Z1304,Z1304⟩,⟨(R u103 Z2013 103),Z6242,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u103 Z2827 103),Z7112,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z562 u76 76),Z4394,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u20 Z1418 20),(R (R Z5582 u56 56) u120 120),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u108 Z2219 108),Z6476,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z7383,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨Z927,(R (R Z4696 u56 56) u120 120),Z927,Z927⟩,⟨(R u29 Z1568 29),(R (R Z5757 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2382,Z6704,Z2382,Z2382⟩,⟨Z3437,Z7680,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,Z7754,(R u65 Z20 65)⟩,⟨(R u20 Z992 20),(R (R (R Z4780 u56 56) u72 72) u120 120),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1654 u128 128),(R (R Z5848 u56 56) u120 120),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6750,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3764,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1173,Z5137,Z1173,Z1173⟩,⟨Z1863,Z6096,Z1863,Z1863⟩,⟨(R u113 Z2615 113),Z6888,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z406,Z4138,Z406,Z406⟩,⟨Z1345,Z5436,Z1345,Z1345⟩,⟨(R (R Z2054 u39 39) u56 56),Z6362,(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨(R Z2968 u60 60),Z7239,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z693 u16 16),Z4470,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1485 93),(R (R Z5634 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2299 45),Z6528,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3216 64),Z7516,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3589,Z7835,(R u1 Z39 1)⟩,⟨(R u20 Z1008 20),(R Z4839 u72 72),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1755,Z5964,Z1755,Z1755⟩,⟨(R u113 Z2510 113),Z6775,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z268,Z3820,Z268,Z268⟩,⟨Z1200,(R (R Z5188 u56 56) u120 120),Z1200,Z1200⟩,⟨Z1940,Z6152,Z1940,Z1940⟩,⟨(R u113 Z2719 113),Z6960,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z491,Z4218,Z491,Z491⟩,⟨Z1370,(R (R Z5490 u56 56) u120 120),Z1370,Z1370⟩,⟨Z2136,Z6412,Z2136,Z2136⟩,⟨Z3011,Z7309,Z3011,Z3011⟩⟩,⟨⟨(R u80 Z755 80),Z4546,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1502 29),Z5674,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2322 109),Z6578,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3317,Z7543,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3644,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,(R Z4874 u72 72),Z1114,Z1114⟩,⟨(R u103 Z1810 103),Z6000,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2528 49),Z6819,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3855,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z5252,(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z1969,Z6202,Z1969,Z1969⟩,⟨Z2780,Z7084,Z2780,Z2780⟩⟩,⟨⟨Z531,Z4342,Z531,Z531⟩,⟨Z1403,Z5542,Z1403,Z1403⟩,⟨(R u108 Z2177 108),Z6450,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3043,Z7344,Z3043,Z3043⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4650,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1534 93),(R (R Z5721 u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2339 45),Z6656,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3385,Z7625,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3713,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1140,Z5096,Z1140,Z1140⟩,⟨(R u108 Z1846 108),Z6052,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2576 49),Z6846,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4002 u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1321,Z5284,Z1321,Z1321⟩,⟨(R u103 Z2021 103),Z6258,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2831,Z7180,Z2831,Z2831⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4406 u56 56) u120 120),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u12 Z1425 12),(R (R Z5594 u56 56) u120 120),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u108 Z2224 108),Z6488,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7489,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z931 u84 84),Z4708,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1582 93),(R (R Z5775 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2394 45),Z6718,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3454,Z7692,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3540,Z7771,(R u65 Z24 65)⟩,⟨(R u20 Z996 20),(R Z4804 u72 72),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5858 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2492 49),Z6755,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3774,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1179,Z5150,Z1179,Z1179⟩,⟨(R Z1894 u39 39),Z6120,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2628,Z6903,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z441 65),Z4162,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1350,(R (R Z5450 u56 56) u120 120),Z1350,Z1350⟩,⟨(R u103 Z2061 103),Z6370,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u124 Z2973 124),Z7249,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u80 Z708 80),Z4494,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1489 93),(R (R Z5643 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2306 45),Z6540,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3258 u128 128),Z7523,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3614,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1070 93),(R Z4850 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1761,Z5976,Z1761,Z1761⟩,⟨(R u113 Z2514 113),Z6795,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z281,Z3824,Z281,Z281⟩,⟨Z1204,(R (R Z5218 u56 56) u120 120),Z1204,Z1204⟩,⟨Z1946,Z6160,Z1946,Z1946⟩,⟨Z2742,Z6982,Z2742,Z2742⟩⟩,⟨⟨Z504,Z4236,Z504,Z504⟩,⟨Z1382,Z5501,Z1382,Z1382⟩,⟨(R Z2159 u44 44),Z6420,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3023 u60 60),Z7314,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u80 Z760 80),Z4556,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u29 Z1506 29),(R (R Z5689 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2326 109),Z6586,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3325,Z7555,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3651,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1119,(R (R (R Z4890 u56 56) u72 72) u120 120),Z1119,Z1119⟩,⟨Z1821,Z6012,Z1821,Z1821⟩,⟨(R u113 Z2549 113),Z6829,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z314,Z3868,Z314,Z314⟩,⟨Z1254,Z5259,Z1254,Z1254⟩,⟨Z1974,Z6214,Z1974,Z1974⟩,⟨(R Z2784 u120 120),Z7089,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z554,(R (R Z4356 u56 56) u120 120),Z554,Z554⟩,⟨Z1409,Z5552,Z1409,Z1409⟩,⟨Z2182,Z6456,Z2182,Z2182⟩,⟨(R u124 (R u108 Z3081 108) 124),Z7353,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4670,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1554 29),Z5737,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2359 109),Z6668,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3394,Z7640,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3719,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1145,(R (R Z5111 u56 56) u120 120),Z1145,Z1145⟩,⟨Z1851,Z6060,Z1851,Z1851⟩,⟨(R u49 Z2586 49),Z6853,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z359,(R Z4022 u72 72),Z359,Z359⟩,⟨Z1328,(R (R Z5299 u56 56) u120 120),Z1328,Z1328⟩,⟨(R u103 Z2025 103),Z6272,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2893,Z7204,Z2893,Z2893⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4422,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u124 Z1443 124),Z5601,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u108 Z2269 108),Z6500,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7493,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z936,(R (R Z4720 u56 56) u120 120),Z936,Z936⟩,⟨(R u93 Z1592 93),Z5788,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2411 109),Z6725,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3460,Z7707,Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3488,Z7738,(R u1 Z6 1)⟩,⟨(R Z983 u84 84),(R Z4758 u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u64 Z1624 64),(R (R Z5803 u56 56) u120 120),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6736,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u20 (R u12 Z155 12) 20),Z3739,(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨Z1155,Z5122,Z1155,Z1155⟩,⟨Z1856,Z6070,Z1856,Z1856⟩,⟨(R u113 Z2602 113),Z6860,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z369,(R (R (R Z4036 u56 56) u72 72) u120 120),Z369,Z369⟩,⟨Z1335,(R (R Z5309 u56 56) u120 120),Z1335,Z1335⟩,⟨Z2030,Z6288,Z2030,Z2030⟩,⟨(R u113 Z2933 113),Z7216,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4446,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1470 29),(R (R Z5613 u56 56) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6514,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3202,Z7503,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3569,Z7784,(R u65 Z29 65)⟩,⟨(R u20 Z1001 20),(R Z4821 u72 72),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1733,Z5875,Z1733,Z1733⟩,⟨(R u49 Z2500 49),Z6765,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z244,Z3810,Z244,Z244⟩,⟨Z1187,Z5163,Z1187,Z1187⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6132,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u124 Z2668 124),Z6947,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u12 Z460 12),Z4186,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1357,Z5466,Z1357,Z1357⟩,⟨(R u109 Z2110 109),Z6392,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2985 124),Z7266,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u80 Z713 80),Z4510,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u93 Z1494 93),Z5654,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2315 109),Z6554,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3267 64),Z7531,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1091,(R Z4862 u72 72),Z1091,Z1091⟩,⟨Z1789,Z5986,Z1789,Z1789⟩,⟨(R u113 Z2519 113),Z6806,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z292,Z3845,Z292,Z292⟩,⟨(R u20 Z1213 20),Z5236,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1961,Z6184,Z1961,Z1961⟩,⟨(R Z2760 u56 56),Z7029,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z510,Z4314,Z510,Z510⟩,⟨Z1388,(R (R Z5517 u56 56) u120 120),Z1388,Z1388⟩,⟨(R u108 Z2166 108),Z6434,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u124 Z3030 124),Z7322,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u80 Z819 80),Z4594,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1527 93),Z5701,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2332 45),Z6608,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3335,Z7572,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3689,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1131,Z5062,Z1131,Z1131⟩,⟨Z1830,Z6022,Z1830,Z1830⟩,⟨(R u113 Z2554 113),Z6835,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z340,Z3881,Z340,Z340⟩,⟨(R u93 Z1292 93),Z5271,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2009 103),Z6226,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R (R Z2810 u39 39) u56 56),Z7101,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R Z559 u76 76),Z4376,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1414,(R (R Z5573 u56 56) u120 120),Z1414,Z1414⟩,⟨(R Z2211 u44 44),Z6470,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z7364,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨(R u20 Z894 20),Z4690,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1565 29),(R (R Z5748 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2364 109),Z6684,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3433,Z7652,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3498,Z7744,(R u1 Z14 1)⟩,⟨Z988,(R Z4767 u72 72),Z988,Z988⟩,⟨(R u80 Z1644 80),(R (R Z5813 u56 56) u120 120),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u64 Z2449 64),Z6743,(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨(R u20 (R u12 Z161 12) 20),Z3760,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1170,Z5129,Z1170,Z1170⟩,⟨Z1860,Z6082,Z1860,Z1860⟩,⟨(R u113 Z2612 113),Z6872,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4130,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1342,(R (R Z5427 u56 56) u120 120),Z1342,Z1342⟩,⟨Z2048,Z6356,Z2048,Z2048⟩,⟨Z2946,Z7230,Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4456 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1477 29),(R (R Z5621 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6522,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨(R Z3208 u128 128),Z7512,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3575,Z7805,(R u65 Z34 65)⟩,⟨(R u20 Z1005 20),(R (R (R Z4834 u56 56) u72 72) u120 120),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1737,Z5958,Z1737,Z1737⟩,⟨(R u113 Z2507 113),Z6771,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z262,Z3816,Z262,Z262⟩,⟨Z1195,Z5176,Z1195,Z1195⟩,⟨Z1931,Z6146,Z1931,Z1931⟩,⟨(R u113 Z2708 113),Z6951,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u12 Z475 12),Z4200,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1362,Z5476,Z1362,Z1362⟩,⟨(R u109 Z2122 109),Z6406,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2991,Z7290,Z2991,Z2991⟩⟩,⟨⟨(R Z746 u16 16),Z4536,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1498 93),Z5661,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2319 109),Z6562,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 (R (R Z3285 u56 56) u60 60) 64),Z7540,(R u64 (R (R Z3285 u56 56) u60 60) 64),(R u64 (R (R Z3285 u56 56) u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3637,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1107,(R Z4867 u72 72),Z1107,Z1107⟩,⟨(R u103 Z1798 103),Z5994,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2524 49),Z6812,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3852,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1229,Z5246,Z1229,Z1229⟩,⟨Z1966,Z6194,Z1966,Z1966⟩,⟨Z2777,Z7057,Z2777,Z2777⟩⟩,⟨⟨(R u12 Z518 12),Z4333,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1396,(R (R Z5528 u56 56) u120 120),Z1396,Z1396⟩,⟨(R u108 Z2174 108),Z6442,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u124 Z3034 124),Z7332,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z4608 u56 56) u120 120),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1531 93),Z5711,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2336 45),Z6620,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3373,Z7582,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3708,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1135,Z5091,Z1135,Z1135⟩,⟨(R Z1842 u44 44),Z6035,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u113 Z2558 113),Z6842,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u103 Z344 103),(R Z3992 u72 72),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1307,Z5279,Z1307,Z1307⟩,⟨(R u103 Z2015 103),Z6246,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2828,Z7165,Z2828,Z2828⟩⟩,⟨⟨(R Z563 u76 76),Z4400,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u12 Z1419 12),(R (R Z5583 u56 56) u120 120),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u108 Z2220 108),Z6478,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R (R u124 Z3100 124) u128 128),Z7384,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z928,Z4702,Z928,Z928⟩,⟨(R u29 Z1569 29),Z5759,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2383 45),Z6713,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3439,Z7688,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3528,Z7757,(R u65 Z21 65)⟩,⟨(R u20 Z993 20),(R Z4799 u72 72),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5849 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z6751,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3765,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1175,Z5139,Z1175,Z1175⟩,⟨(R u108 Z1864 108),Z6108,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u113 Z2616 113),Z6889,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4142,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1347,(R (R Z5439 u56 56) u120 120),Z1347,Z1347⟩,⟨(R Z2056 u56 56),Z6364,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R Z2969 u60 60),Z7240,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R Z694 u16 16),Z4478,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1486 93),Z5636,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2300 45),Z6534,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3228,Z7518,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3591,Z7844,(R u1 Z40 1)⟩,⟨(R u20 Z1009 20),(R Z4840 u72 72),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1756,Z5966,Z1756,Z1756⟩,⟨(R u113 Z2511 113),Z6777,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z269,Z3821,Z269,Z269⟩,⟨Z1201,(R (R Z5189 u56 56) u120 120),Z1201,Z1201⟩,⟨Z1941,Z6154,Z1941,Z1941⟩,⟨(R u113 Z2720 113),Z6966,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z495,Z4226,Z495,Z495⟩,⟨Z1374,Z5493,Z1374,Z1374⟩,⟨Z2156,Z6414,Z2156,Z2156⟩,⟨Z3018,Z7310,Z3018,Z3018⟩⟩,⟨⟨(R u80 Z756 80),Z4550,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1503 29),Z5675,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2323 109),Z6580,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3318,Z7544,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z87,Z3645,Z87,Z87⟩,⟨Z1116,(R (R (R Z4885 u56 56) u72 72) u120 120),Z1116,Z1116⟩,⟨Z1815,Z6006,Z1815,Z1815⟩,⟨(R u49 Z2529 49),Z6820,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z300,Z3856,Z300,Z300⟩,⟨(R (R Z1251 u72 72) u120 120),Z5253,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1971,Z6204,Z1971,Z1971⟩,⟨(R Z2781 u120 120),Z7085,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z538,Z4348,Z538,Z538⟩,⟨Z1406,Z5545,Z1406,Z1406⟩,⟨(R u108 Z2178 108),Z6451,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3044,Z7345,Z3044,Z3044⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4660 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1535 93),Z5723,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2356 109),Z6658,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3390,Z7635,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3715,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1141,(R (R Z5098 u56 56) u120 120),Z1141,Z1141⟩,⟨Z1847,Z6054,Z1847,Z1847⟩,⟨(R u49 Z2577 49),Z6848,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z354,(R Z4004 u72 72),Z354,Z354⟩,⟨Z1322,(R (R Z5294 u56 56) u120 120),Z1322,Z1322⟩,⟨(R u103 Z2022 103),Z6262,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2832 103),Z7183,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4408 u56 56) u120 120),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u20 (R u12 Z1427 12) 20),Z5597,(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨(R u108 Z2225 108),Z6494,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7490,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4714 u56 56) u120 120),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1583 93),(R (R Z5779 u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2395 45),Z6719,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3455,Z7695,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3547,Z7772,(R u65 Z25 65)⟩,⟨(R u20 Z997 20),(R (R (R Z4809 u56 56) u72 72) u120 120),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5859 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2493 49),Z6756,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3793,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1180,(R (R Z5153 u56 56) u120 120),Z1180,Z1180⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6122,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u20 Z2638 20),Z6905,(R u20 Z2638 20),(R u20 Z2638 20)⟩⟩,⟨⟨(R u65 Z446 65),Z4166,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1353,Z5455,Z1353,Z1353⟩,⟨(R (R Z2082 u72 72) u120 120),Z6372,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u124 Z2976 124),Z7251,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u80 Z709 80),Z4496,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1490 93),(R (R Z5648 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2308 45),Z6546,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3259 u128 128),Z7525,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3615,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1076 93),(R Z4854 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1762,Z5978,Z1762,Z1762⟩,⟨(R u113 Z2515 113),Z6797,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z282,Z3825,Z282,Z282⟩,⟨(R u20 Z1206 20),Z5221,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1948,Z6170,Z1948,Z1948⟩,⟨Z2754,Z6984,Z2754,Z2754⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4238 u56 56) u120 120),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1383,(R (R Z5504 u56 56) u120 120),Z1383,Z1383⟩,⟨(R Z2160 u44 44),Z6426,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R Z3024 u60 60),Z7315,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z776,Z4562,Z776,Z776⟩,⟨(R u29 Z1507 29),Z5692,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2328 109),Z6588,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3326,Z7559,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3656,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1121,(R (R (R Z4894 u56 56) u72 72) u120 120),Z1121,Z1121⟩,⟨Z1822,Z6014,Z1822,Z1822⟩,⟨(R u113 Z2550 113),Z6830,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3874,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u29 Z1255 29),Z5263,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1975,Z6216,Z1975,Z1975⟩,⟨Z2785,Z7091,Z2785,Z2785⟩⟩,⟨⟨Z555,Z4362,Z555,Z555⟩,⟨Z1410,Z5554,Z1410,Z1410⟩,⟨Z2187,Z6458,Z2187,Z2187⟩,⟨(R u124 Z3082 124),Z7354,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4676,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1555 29),(R (R Z5739 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2360 109),Z6676,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3395,Z7641,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3722,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1146,Z5116,Z1146,Z1146⟩,⟨(R u108 Z1852 108),Z6062,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2587 49),Z6854,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z360,(R Z4028 u72 72),Z360,Z360⟩,⟨Z1329,Z5302,Z1329,Z1329⟩,⟨(R u103 Z2026 103),Z6276,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u49 Z2895 49),Z7205,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4426,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u124 Z1446 124),(R (R Z5604 u56 56) u120 120),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u108 Z2270 108),Z6502,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u64 Z3169 64),Z7495,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u20 Z941 20),Z4730,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u93 Z1593 93),Z5796,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2412 109),Z6726,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3462,Z7725,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3491,Z7739,(R u1 Z8 1)⟩,⟨(R Z984 u84 84),(R Z4759 u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1627 u16 16),(R (R Z5807 u56 56) u120 120),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6737,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u20 (R u12 Z158 12) 20),Z3756,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1158,(R (R Z5123 u56 56) u120 120),Z1158,Z1158⟩,⟨Z1857,Z6072,Z1857,Z1857⟩,⟨(R u113 Z2603 113),Z6861,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z372,(R Z4042 u72 72),Z372,Z372⟩,⟨Z1336,Z5420,Z1336,Z1336⟩,⟨Z2041,Z6350,Z2041,Z2041⟩,⟨(R u113 Z2934 113),Z7219,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4450,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1472 29),Z5615,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6516,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R Z3205 u128 128),Z7504,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3570,Z7785,(R u65 Z30 65)⟩,⟨(R u20 Z1002 20),(R (R (R Z4822 u56 56) u72 72) u120 120),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1734,Z5922,Z1734,Z1734⟩,⟨(R u49 Z2502 49),Z6768,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z247,Z3811,Z247,Z247⟩,⟨Z1190,Z5172,Z1190,Z1190⟩,⟨Z1924,Z6136,Z1924,Z1924⟩,⟨(R (R Z2677 u84 84) u120 120),Z6948,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z465,Z4188,Z465,Z465⟩,⟨Z1358,(R (R Z5469 u56 56) u120 120),Z1358,Z1358⟩,⟨(R u109 Z2115 109),Z6394,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2987 124),Z7269,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z722,Z4526,Z722,Z722⟩,⟨(R u93 Z1495 93),Z5656,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2316 109),Z6556,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 Z3268 64),Z7533,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1095,(R Z4863 u72 72),Z1095,Z1095⟩,⟨(R Z1791 u39 39),Z5988,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2521 113),Z6807,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z293,Z3847,Z293,Z293⟩,⟨Z1215,Z5241,Z1215,Z1215⟩,⟨Z1962,Z6186,Z1962,Z1962⟩,⟨Z2768,Z7041,Z2768,Z2768⟩⟩,⟨⟨(R Z511 u76 76),Z4316,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1391,Z5520,Z1391,Z1391⟩,⟨Z2170,Z6436,Z2170,Z2170⟩,⟨(R u124 Z3031 124),Z7324,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4604,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1528 93),(R (R Z5703 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2333 45),Z6610,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3339,Z7573,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3690,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1132,Z5071,Z1132,Z1132⟩,⟨Z1831,Z6024,Z1831,Z1831⟩,⟨(R u113 Z2555 113),Z6837,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3890,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1293 93),(R (R Z5273 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2010 103),Z6228,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R (R Z2811 u39 39) u56 56),Z7107,(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩⟩,⟨⟨(R Z560 u76 76),Z4378,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u20 Z1415 20),(R (R Z5577 u56 56) u120 120),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R Z2212 u44 44),Z6472,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3093 124),Z7371,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z908,Z4692,Z908,Z908⟩,⟨(R u29 Z1566 29),(R (R Z5749 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2365 109),Z6692,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3434,Z7654,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,Z7745,(R u1 Z18 1)⟩,⟨(R u20 Z990 20),(R Z4772 u72 72),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u80 Z1646 80),(R (R Z5839 u56 56) u120 120),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6746,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3761,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1171,Z5133,Z1171,Z1171⟩,⟨(R u108 Z1861 108),Z6084,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2613 113),Z6876,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z378 u16 16),Z4132,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1343,Z5433,Z1343,Z1343⟩,⟨(R Z2052 u39 39),Z6358,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2965,Z7235,Z2965,Z2965⟩⟩,⟨⟨Z671,Z4462,Z671,Z671⟩,⟨(R u29 Z1483 29),Z5632,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2297 45),Z6524,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3209,Z7513,Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z35,Z3578,Z7806,Z35⟩,⟨(R u20 Z1006 20),(R Z4837 u72 72),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1749,Z5960,Z1749,Z1749⟩,⟨(R u113 Z2508 113),Z6773,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z263,Z3817,Z263,Z263⟩,⟨Z1196,(R (R Z5179 u56 56) u120 120),Z1196,Z1196⟩,⟨Z1936,Z6148,Z1936,Z1936⟩,⟨(R u113 Z2713 113),Z6953,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z476,Z4202,Z476,Z476⟩,⟨Z1368,(R (R Z5477 u56 56) u120 120),Z1368,Z1368⟩,⟨(R u109 Z2128 109),Z6408,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2997,Z7307,Z2997,Z2997⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4538 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1499 93),Z5666,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2320 109),Z6564,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 (R (R Z3286 u56 56) u60 60) 64),Z7541,(R u64 (R (R Z3286 u56 56) u60 60) 64),(R u64 (R (R Z3286 u56 56) u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3639,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,(R Z4869 u72 72),Z1108,Z1108⟩,⟨(R u103 Z1808 103),Z5996,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2525 49),Z6813,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3853,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5247,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1967,Z6198,Z1967,Z1967⟩,⟨Z2778,Z7082,Z2778,Z2778⟩⟩,⟨⟨(R u12 Z519 12),Z4334,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1400,Z5537,Z1400,Z1400⟩,⟨(R u108 Z2175 108),Z6444,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u124 Z3035 124),Z7341,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4616,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1532 93),(R (R Z5713 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2337 45),Z6624,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3375,Z7606,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3710,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1137,Z5092,Z1137,Z1137⟩,⟨(R Z1844 u44 44),Z6046,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2574,Z6843,Z2574,Z2574⟩⟩,⟨⟨(R u103 Z345 103),(R Z3994 u72 72),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1315,(R (R Z5281 u56 56) u120 120),Z1315,Z1315⟩,⟨(R u103 Z2016 103),Z6250,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2829 103),Z7174,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u12 Z567 12),Z4402,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u20 (R u12 Z1421 12) 20),Z5587,(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R u108 Z2222 108),Z6482,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3105,Z7386,Z3105,Z3105⟩⟩,⟨⟨Z929,Z4704,Z929,Z929⟩,⟨(R u93 Z1580 93),(R (R Z5770 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2385 45),Z6714,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3451,Z7689,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3531,Z7761,(R u65 Z22 65)⟩,⟨(R u20 Z994 20),(R Z4802 u72 72),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5852,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2490 49),Z6753,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3767,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1177,Z5141,Z1177,Z1177⟩,⟨Z1867,Z6114,Z1867,Z1867⟩,⟨(R u113 Z2617 113),Z6890,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4146,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1348,Z5442,Z1348,Z1348⟩,⟨(R u103 Z2057 103),Z6366,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R Z2970 u60 60),Z7243,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z695 u16 16),Z4486,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1487 93),Z5637,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2302 45),Z6536,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3229,Z7520,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3595,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1042,(R (R (R Z4845 u56 56) u72 72) u120 120),Z1042,Z1042⟩,⟨Z1759,Z5968,Z1759,Z1759⟩,⟨(R u113 Z2512 113),Z6793,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z270,Z3822,Z270,Z270⟩,⟨(R u20 Z1202 20),Z5192,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1943,Z6156,Z1943,Z1943⟩,⟨Z2731,Z6971,Z2731,Z2731⟩⟩,⟨⟨Z502,Z4230,Z502,Z502⟩,⟨Z1380,(R (R Z5495 u56 56) u120 120),Z1380,Z1380⟩,⟨(R Z2157 u44 44),Z6416,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3021 u60 60),Z7311,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u80 Z757 80),Z4553,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1504 29),(R (R Z5676 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2324 109),Z6582,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3319,Z7552,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z88,Z3647,Z88,Z88⟩,⟨Z1117,(R Z4888 u72 72),Z1117,Z1117⟩,⟨Z1818,Z6008,Z1818,Z1818⟩,⟨(R u49 Z2530 49),Z6821,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z303,Z3861,Z303,Z303⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R Z5254 u56 56) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z1972,Z6210,Z1972,Z1972⟩,⟨(R Z2782 u120 120),Z7086,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z550,Z4350,Z550,Z550⟩,⟨Z1407,(R (R Z5547 u56 56) u120 120),Z1407,Z1407⟩,⟨Z2179,Z6452,Z2179,Z2179⟩,⟨Z3051,Z7347,Z3051,Z3051⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4666,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1536 93),(R (R Z5734 u56 56) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2357 109),Z6660,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3392,Z7637,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3716,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1142,Z5101,Z1142,Z1142⟩,⟨Z1848,Z6056,Z1848,Z1848⟩,⟨(R u49 Z2578 49),Z6850,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z356,(R Z4006 u72 72),Z356,Z356⟩,⟨Z1323,Z5297,Z1323,Z1323⟩,⟨(R u103 Z2023 103),Z6264,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2833 103),Z7185,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4414,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u20 (R u12 Z1430 12) 20),Z5598,(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨Z2235,Z6496,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7491,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4716 u56 56) u120 120),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1590 93),(R (R Z5784 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2398 45),Z6720,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3456,Z7697,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3563,Z7773,(R u65 Z26 65)⟩,⟨(R u20 Z998 20),(R Z4812 u72 72),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5864 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2494 49),Z6758,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3794,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1181,Z5158,Z1181,Z1181⟩,⟨(R u109 Z1905 109),Z6124,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u20 Z2644 20),Z6906,(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4174 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1354,Z5459,Z1354,Z1354⟩,⟨Z2083,Z6378,Z2083,Z2083⟩,⟨Z2979,Z7255,Z2979,Z2979⟩⟩,⟨⟨(R u80 Z710 80),(R (R Z4498 u56 56) u120 120),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1491 93),(R (R Z5649 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2312 45),Z6548,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3260 u128 128),Z7526,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3616,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1077 93),(R (R (R Z4855 u56 56) u72 72) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1763,Z5980,Z1763,Z1763⟩,⟨(R u113 Z2516 113),Z6798,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z283,Z3830,Z283,Z283⟩,⟨(R u20 Z1207 20),Z5229,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1951,Z6178,Z1951,Z1951⟩,⟨(R Z2756 u56 56),Z6987,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4240 u56 56) u120 120),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1384,(R (R Z5505 u56 56) u120 120),Z1384,Z1384⟩,⟨(R Z2162 u44 44),Z6428,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u124 Z3026 124),Z7318,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4574 u56 56) u120 120),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1508 29),(R (R Z5694 u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2329,Z6592,Z2329,Z2329⟩,⟨Z3327,Z7567,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3661,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1122,(R (R (R Z4899 u56 56) u72 72) u120 120),Z1122,Z1122⟩,⟨Z1824,Z6016,Z1824,Z1824⟩,⟨(R u113 Z2551 113),Z6831,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3875,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1281 93),(R (R Z5264 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1976,Z6218,Z1976,Z1976⟩,⟨(R Z2786 u120 120),Z7093,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z556,Z4366,Z556,Z556⟩,⟨Z1411,(R (R Z5555 u56 56) u120 120),Z1411,Z1411⟩,⟨Z2189,Z6460,Z2189,Z2189⟩,⟨(R u124 (R u108 Z3086 108) 124),Z7356,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4678 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1556 29),Z5741,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2361 109),Z6678,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3399,Z7643,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z139,Z3724,Z139,Z139⟩,⟨Z1148,Z5117,Z1148,Z1148⟩,⟨(R u108 Z1853 108),Z6064,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u49 Z2589 49),Z6857,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z363,(R Z4030 u72 72),Z363,Z363⟩,⟨Z1330,(R (R Z5303 u56 56) u120 120),Z1330,Z1330⟩,⟨(R u103 Z2027 103),Z6280,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u113 Z2921 113),Z7207,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z4430,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u124 Z1452 124),Z5607,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6504,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3176,Z7496,Z3176,Z3176⟩⟩,⟨⟨Z962,(R Z4755 u72 72),Z962,Z962⟩,⟨(R u93 Z1594 93),Z5797,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6729,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3463,Z7733,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3495,Z7742,(R u1 Z10 1)⟩,⟨(R Z985 u84 84),(R Z4761 u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u80 Z1638 80),Z5809,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2424 109),Z6740,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u12 Z159 12),Z3758,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1167,Z5125,Z1167,Z1167⟩,⟨(R u108 Z1858 108),Z6078,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2604 113),Z6869,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4046 u72 72),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1337,Z5422,Z1337,Z1337⟩,⟨Z2043,Z6352,Z2043,Z2043⟩,⟨(R u113 Z2939 113),Z7224,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4452,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1473 29),Z5616,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6518,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R Z3206 u128 128),Z7506,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3572,Z7789,(R u65 Z31 65)⟩,⟨(R u20 Z1003 20),(R Z4828 u72 72),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1735,Z5954,Z1735,Z1735⟩,⟨(R u49 Z2505 49),Z6769,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z255,Z3813,Z255,Z255⟩,⟨Z1192,Z5173,Z1192,Z1192⟩,⟨Z1925,Z6138,Z1925,Z1925⟩,⟨(R u49 Z2682 49),Z6949,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u12 Z471 12),Z4194,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1359,Z5474,Z1359,Z1359⟩,⟨(R u109 Z2116 109),Z6402,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2988 124),Z7278,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z724,Z4530,Z724,Z724⟩,⟨(R u93 Z1496 93),Z5658,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2317 109),Z6558,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3274 64),Z7534,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1096,(R (R (R Z4864 u56 56) u72 72) u120 120),Z1096,Z1096⟩,⟨(R u103 Z1796 103),Z5990,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2522,Z6809,Z2522,Z2522⟩⟩,⟨⟨(R Z294 u72 72),Z3848,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u20 Z1218 20),(R (R Z5243 u56 56) u120 120),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1963,Z6190,Z1963,Z1963⟩,⟨Z2769,Z7054,Z2769,Z2769⟩⟩,⟨⟨Z512,Z4318,Z512,Z512⟩,⟨Z1394,Z5526,Z1394,Z1394⟩,⟨Z2171,Z6438,Z2171,Z2171⟩,⟨(R u124 Z3032 124),Z7326,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4605 u56 56) u120 120),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1529 93),(R (R Z5704 u56 56) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2334 45),Z6612,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3341,Z7576,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3691,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1133,Z5072,Z1133,Z1133⟩,⟨Z1834,Z6030,Z1834,Z1834⟩,⟨(R u113 Z2556 113),Z6839,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u103 Z342 103),(R Z3978 u72 72),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1299 93),Z5276,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2011 103),Z6238,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R (R Z2812 u39 39) u56 56),Z7110,(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨(R Z561 u76 76),Z4386,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u12 Z1416 12),Z5579,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u108 Z2217 108),Z6474,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z7372,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨Z926,(R (R Z4694 u56 56) u120 120),Z926,Z926⟩,⟨(R u29 Z1567 29),Z5754,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2381,Z6696,Z2381,Z2381⟩,⟨Z3436,Z7661,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3501,Z7746,(R u65 Z19 65)⟩,⟨(R u20 Z991 20),(R Z4773 u72 72),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u80 Z1649 80),(R (R Z5843 u56 56) u120 120),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6748,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3763,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1172,(R (R Z5134 u56 56) u120 120),Z1172,Z1172⟩,⟨(R u108 Z1862 108),Z6090,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2614 113),Z6887,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z379 u16 16),Z4134,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1344,Z5434,Z1344,Z1344⟩,⟨(R (R Z2053 u39 39) u56 56),Z6360,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R Z2967 u60 60),Z7238,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R Z692 u16 16),Z4466,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1484 93),Z5633,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2298 45),Z6526,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3211,Z7514,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3579,Z7810,(R u1 Z36 1)⟩,⟨(R u20 Z1007 20),(R Z4838 u72 72),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1751,Z5962,Z1751,Z1751⟩,⟨(R u113 Z2509 113),Z6774,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z267,Z3818,Z267,Z267⟩,⟨Z1198,(R (R Z5183 u56 56) u120 120),Z1198,Z1198⟩,⟨Z1937,Z6150,Z1937,Z1937⟩,⟨(R u113 Z2714 113),Z6959,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z478,Z4206,Z478,Z478⟩,⟨Z1369,Z5479,Z1369,Z1369⟩,⟨Z2133,Z6410,Z2133,Z2133⟩,⟨Z2999,Z7308,Z2999,Z2999⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4540 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z5668 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2321 109),Z6572,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 (R (R Z3289 u56 56) u60 60) 64),Z7542,(R u64 (R (R Z3289 u56 56) u60 60) 64),(R u64 (R (R Z3289 u56 56) u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1111,(R (R (R Z4872 u56 56) u72 72) u120 120),Z1111,Z1111⟩,⟨(R u103 Z1809 103),Z5998,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2527 49),Z6818,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z298,Z3854,Z298,Z298⟩,⟨(R (R Z1249 u84 84) u120 120),Z5249,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1968,Z6200,Z1968,Z1968⟩,⟨Z2779,Z7083,Z2779,Z2779⟩⟩,⟨⟨(R u12 Z522 12),Z4336,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1402,(R (R Z5538 u56 56) u120 120),Z1402,Z1402⟩,⟨(R u108 Z2176 108),Z6449,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3038,Z7343,Z3038,Z3038⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4618,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1533 93),Z5718,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2338 45),Z6654,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3382,Z7618,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3712,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1138,Z5093,Z1138,Z1138⟩,⟨Z1845,Z6050,Z1845,Z1845⟩,⟨Z2575,Z6845,Z2575,Z2575⟩⟩,⟨⟨(R u103 Z346 103),(R Z3998 u72 72),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1316,Z5283,Z1316,Z1316⟩,⟨(R u103 Z2019 103),Z6254,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2830 103),Z7179,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u12 Z568 12),Z4404,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u20 Z1424 20),Z5593,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u108 Z2223 108),Z6486,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7390,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z930 u84 84),Z4706,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1581 93),Z5772,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2386 45),Z6715,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3452,Z7691,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3536,Z7770,(R u65 Z23 65)⟩,⟨(R u20 Z995 20),(R Z4803 u72 72),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5853 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2491 49),Z6754,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3773,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1178,Z5148,Z1178,Z1178⟩,⟨Z1871,Z6118,Z1871,Z1871⟩,⟨Z2626,Z6893,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z440 65),Z4156,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1349,Z5445,Z1349,Z1349⟩,⟨(R u103 Z2058 103),Z6368,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z2972 u60 60),Z7248,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z696,Z4490,Z696,Z696⟩,⟨(R u93 Z1488 93),(R (R Z5639 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2303 45),Z6538,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3237,Z7522,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1044 29),(R Z4849 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1760,Z5974,Z1760,Z1760⟩,⟨(R u113 Z2513 113),Z6794,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z272,Z3823,Z272,Z272⟩,⟨Z1203,Z5213,Z1203,Z1203⟩,⟨Z1945,Z6158,Z1945,Z1945⟩,⟨Z2734,Z6974,Z2734,Z2734⟩⟩,⟨⟨Z503,Z4234,Z503,Z503⟩,⟨Z1381,(R (R Z5499 u56 56) u120 120),Z1381,Z1381⟩,⟨(R Z2158 u44 44),Z6418,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3022 u60 60),Z7312,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u80 Z758 80),Z4554,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1505 29),Z5679,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2325 109),Z6584,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3320,Z7554,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3649,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1118,(R Z4889 u72 72),Z1118,Z1118⟩,⟨Z1819,Z6010,Z1819,Z1819⟩,⟨(R u49 Z2532 49),Z6823,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z308,Z3866,Z308,Z308⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z5257,(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z1973,Z6212,Z1973,Z1973⟩,⟨(R Z2783 u120 120),Z7087,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z551,(R (R Z4354 u56 56) u120 120),Z551,Z551⟩,⟨Z1408,Z5549,Z1408,Z1408⟩,⟨Z2180,Z6454,Z2180,Z2180⟩,⟨(R u124 Z3080 124),Z7348,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4668,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1553,Z5736,Z1553,Z1553⟩,⟨(R u109 Z2358 109),Z6664,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3393,Z7638,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3718,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1143,Z5110,Z1143,Z1143⟩,⟨(R u108 Z1849 108),Z6058,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u49 Z2579 49),Z6851,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z357,(R Z4016 u72 72),Z357,Z357⟩,⟨Z1327,Z5298,Z1327,Z1327⟩,⟨(R u103 Z2024 103),Z6270,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z2835 u120 120),Z7203,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4418,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1440,Z5599,Z1440,Z1440⟩,⟨Z2241,Z6498,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7492,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z934,(R (R Z4718 u56 56) u120 120),Z934,Z934⟩,⟨(R u93 Z1591 93),(R (R Z5785 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6723,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3458,Z7706,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3564,Z7774,(R u65 Z27 65)⟩,⟨(R u20 Z999 20),(R Z4815 u72 72),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1712,(R (R Z5865 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u49 Z2495 49),Z6759,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3795,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1184,Z5159,Z1184,Z1184⟩,⟨(R u109 Z1906 109),Z6126,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6918,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z455,(R (R Z4176 u56 56) u120 120),Z455,Z455⟩,⟨Z1355,(R (R Z5460 u56 56) u120 120),Z1355,Z1355⟩,⟨(R u45 Z2084 45),Z6382,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2983 124),Z7257,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4500 u56 56) u120 120),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1492 93),Z5652,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2313 109),Z6550,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3261 u128 128),Z7527,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3618,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1082 93),(R Z4859 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1765,Z5982,Z1765,Z1765⟩,⟨(R u113 Z2517 113),Z6800,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z290,Z3842,Z290,Z290⟩,⟨Z1209,Z5230,Z1209,Z1209⟩,⟨Z1956,Z6180,Z1956,Z1956⟩,⟨(R Z2757 u56 56),Z7011,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z508 u76 76),Z4246,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1385,Z5509,Z1385,Z1385⟩,⟨(R u108 Z2164 108),Z6430,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u124 Z3028 124),Z7320,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4576 u56 56) u120 120),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1509 29),(R (R Z5698 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2330 45),Z6596,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3328,Z7568,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3672,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1124,(R (R (R Z4900 u56 56) u72 72) u120 120),Z1124,Z1124⟩,⟨Z1825,Z6018,Z1825,Z1825⟩,⟨(R u113 Z2552 113),Z6833,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z324 u39 39),Z3877,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨(R u93 Z1286 93),Z5266,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2004 103),Z6222,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2787,Z7095,Z2787,Z2787⟩⟩,⟨⟨Z557,Z4370,Z557,Z557⟩,⟨Z1412,(R (R Z5568 u56 56) u120 120),Z1412,Z1412⟩,⟨Z2206,Z6462,Z2206,Z2206⟩,⟨(R u124 Z3087 124),Z7357,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4680 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1557 29),(R (R Z5743 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2362 109),Z6680,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3427,Z7644,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z141,Z3733,Z141,Z141⟩,⟨Z1149,Z5118,Z1149,Z1149⟩,⟨Z1854,Z6066,Z1854,Z1854⟩,⟨(R u49 Z2590 49),Z6858,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z365,(R Z4032 u72 72),Z365,Z365⟩,⟨Z1332,Z5306,Z1332,Z1332⟩,⟨(R u103 Z2028 103),Z6284,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u113 Z2927 113),Z7209,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z618,Z4434,Z618,Z618⟩,⟨(R (R Z1460 u76 76) u84 84),Z5608,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u108 Z2273 108),Z6510,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3183,Z7501,Z3183,Z3183⟩⟩,⟨⟨Z979,(R Z4756 u72 72),Z979,Z979⟩,⟨(R u93 Z1595 93),(R (R Z5798 u56 56) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2420 109),Z6732,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3464,Z7735,Z3464,Z3464⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31850 ok31850)
