import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s16480 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10403086356) (lf 57349) (lf 57349)) (node (lf 59926672416805) (lf 130855037943876) (lf 59926672416805) (lf 59926672416805)) (lf 123709622509781) (lf 107213927350316)) (node (node (lf 9740205143286557491204) (lf 130852286480432) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 93694038668630720082395158) (lf 9076734941847163109446) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 7986798631) (lf 9664593936)) (node (node (lf 79724190736521) (lf 8707754990291166740488) (lf 79724190736521) (lf 79724190736521)) (lf 17114341567) (lf 2089211) (lf 7527136367765052981292)) (node (node (lf 84122774184073) (lf 7305739396888977145876) (lf 84122774184073) (lf 84122774184073)) (lf 130306155323589) (lf 3424567) (lf 116555749425224))) (node (node (node (lf 7158066364012550996100) (lf 936833944711200790) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015105872015) (lf 135256305746036) (lf 105015105872015) (lf 105015105872015)) (lf 1728667) (lf 12886237248)) (node (node (lf 42333143965709) (lf 1107993270875504708) (lf 42333143965709) (lf 42333143965709)) (lf 12416639129) (lf 15906717900) (lf 7084261378811794538524)) (node (node (lf 46732801155093) (lf 107761535320076) (lf 46732801155093) (lf 46732801155093)) (lf 1614019) (lf 3162371) (lf 100067235512366)) (node (node (lf 103914386137229) (lf 118757322850326) (lf 103914386137229) (lf 103914386137229)) (lf 15034097868) (lf 3342663) (lf 738675560167014408))) (node (node (node (lf 10000375941) (lf 16510050422) (lf 10000375941) (lf 10000375941)) (node (lf 62125695672337) (lf 936856480001851440) (lf 62125695672337) (lf 62125695672337)) (lf 15101321431) (lf 15033983072)) (node (node (lf 6346382602072256233604) (lf 78074452492296) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 1564843) (lf 7584211025) (lf 117658213859356)) (node (node (lf 1237015) (lf 114358739402766) (lf 1237015) (lf 1237015)) (lf 98531217821732469624815622) (lf 3162383) (lf 7822338320538517733428)) (node (node (lf 1400995) (lf 9002947939163911618582) (lf 1400995) (lf 1400995)) (lf 119311307530389) (lf 3342703) (lf 1107970729612066824))) (node (node (node (lf 9597689991) (lf 1130511269750145062) (lf 9597689991) (lf 9597689991)) (node (lf 64324987297813) (lf 9076734934150581715000) (lf 64324987297813) (lf 64324987297813)) (lf 106994141370981130044981282) (lf 7527046280379342618640)) (node (node (lf 783705509597364358) (lf 118756383326216) (lf 783705509597364358) (lf 783705509597364358)) (lf 499741) (lf 2023543) (lf 9371864810638310735902)) (node (node (lf 7896026205551489900678) (lf 7305586274501646270484) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12101460469257547055112) (lf 3260709) (lf 7896125303430559924288)) (node (node (lf 11745419399) (lf 13959299120) (lf 11745419399) (lf 11745419399)) (lf 48934106488855) (lf 107212584845336) (lf 1098963530625744908)))) (node (node (node (node (lf 1106053) (lf 882790749048438804) (lf 1106053) (lf 1106053)) (node (lf 103915460010125) (lf 129755660517446) (lf 103915460010125) (lf 103915460010125)) (lf 761931) (lf 95668450951214)) (node (node (lf 10268778631) (lf 972878684984377400) (lf 10268778631) (lf 10268778631)) (node (lf 9076653869361651925142) (lf 8781713147352444665944) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15906726091) (lf 6641539518842936737816)) (node (node (lf 79724123619464) (lf 8781587002582412951560) (lf 79724123619464) (lf 79724123619464)) (lf 12819226783) (lf 1711431637323710524) (lf 918828887084433452)) (node (node (lf 972861642219094152) (lf 7674737328758622568468) (lf 972861642219094152) (lf 972861642219094152)) (lf 130306155323533) (lf 3440955) (lf 123159664394326))) (node (node (node (lf 2483101701) (lf 11141341222) (lf 2483101701) (lf 2483101701)) (node (lf 1071952929991475342) (lf 9002983975657512042532) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 6241820749) (lf 107215269527616)) (node (node (lf 81000834017453136398098436) (lf 1130522267014070342) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (lf 12416622745) (lf 15906472108) (lf 7527046286976412385308)) (node (node (lf 99516339626131) (lf 130851279847436) (lf 99516339626131) (lf 99516339626131)) (lf 1613893) (lf 3350935) (lf 9371810776238875213870)) (node (node (lf 8117414155484147122316) (lf 135249997512726) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 5839167571) (lf 3424597) (lf 137997836484616))) (node (node (node (lf 13221666949) (lf 828752501791981604) (lf 13221666949) (lf 13221666949)) (node (lf 3691421747) (lf 936857579513495600) (lf 3691421747) (lf 3691421747)) (lf 6510288977) (lf 116561319690324)) (node (node (lf 25840603766799) (lf 7305577260705321746440) (lf 25840603766799) (lf 25840603766799)) (lf 1466523) (lf 7584194609) (lf 95668115193886)) (node (node (lf 30238650327059) (lf 6125057700878335901710) (lf 30238650327059) (lf 30238650327059)) (lf 117661100425350) (lf 3408153) (lf 7527136373262611120182)) (node (node (lf 10773348927599370608674) (lf 114360215797796) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 119311307415701) (lf 3252619) (lf 698140415009931276))) (node (node (node (lf 10134610055) (lf 972868789379727398) (lf 10134610055) (lf 10134610055)) (node (lf 134702322458773) (lf 8781541999571487998020) (lf 134702322458773) (lf 134702322458773)) (lf 1990851) (lf 783705504831881232)) (node (node (lf 1187857) (lf 882780298319101960) (lf 1187857) (lf 1187857)) (lf 12685058205) (lf 16577880247) (lf 139648580960286)) (node (node (lf 31337759301653) (lf 9932505108) (lf 31337759301653) (lf 31337759301653)) (lf 1679437) (lf 3211559) (lf 123158187999296)) (node (node (lf 1515687) (lf 16509747248) (lf 1515687) (lf 1515687)) (lf 119311441748167) (lf 878307490923020316) (lf 10403037198)))) (node (node (node (node (lf 1597573) (lf 1071941933398343700) (lf 1597573) (lf 1597573)) (node (lf 1062944631225090188) (lf 129756331606096) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 2056413) (lf 13087653934)) (node (node (lf 684626317392527492) (lf 891820488761327684) (lf 684626317392527492) (lf 684626317392527492)) (lf 1515577) (lf 9224444023324234301610) (lf 7896017195049270280216)) (node (node (lf 1543675923) (lf 8781623031379431981064) (lf 1543675923) (lf 1543675923)) (lf 106115624304824) (lf 1148555359906676926) (lf 112161729380396)) (node (node (lf 253979) (lf 9002947938064399990804) (lf 253979) (lf 253979)) (lf 8707854109071898132620) (lf 3178821) (lf 17046683760))) (node (node (node (lf 4630618117) (lf 13154607172) (lf 4630618117) (lf 4630618117)) (node (lf 35737416622125) (lf 7969822193439333613606) (lf 35737416622125) (lf 35737416622125)) (lf 761885) (lf 116561319460936)) (node (node (lf 95117487743109) (lf 1107994370387132486) (lf 95117487743109) (lf 95117487743109)) (lf 1515673) (lf 13503521126143666995246) (lf 7527082315773431414812)) (node (node (lf 117108257235077) (lf 8781623033578455236620) (lf 117108257235077) (lf 117108257235077)) (lf 97926681115943859833552900) (lf 3211529) (lf 139649654702126)) (node (node (lf 122606218043535) (lf 972859988790083606) (lf 122606218043535) (lf 122606218043535)) (lf 8929188018558074372242) (lf 3318163) (lf 891797947497889800))) (node (node (node (lf 1543577607) (lf 972867689868099620) (lf 1543577607) (lf 1543577607)) (node (lf 12282388627) (lf 1062968266563715120) (lf 12282388627) (lf 12282388627)) (lf 123709958095056) (lf 7822104113566684741648)) (node (node (lf 96216999387275) (lf 7231799291609604079624) (lf 96216999387275) (lf 96216999387275)) (lf 9224227824150015983770) (lf 16443662547) (lf 819742001116659742)) (node (node (lf 87421443301511) (lf 7969822180245194080270) (lf 87421443301511) (lf 87421443301511)) (lf 40136939708425) (lf 3473693) (lf 117659958689846)) (node (node (lf 11611185285) (lf 135250937036836) (lf 11611185285) (lf 11611185285)) (lf 9003002018649834406084) (lf 3416479) (lf 85221546786828))) (node (node (node (lf 13355901063) (lf 101165472088112) (lf 13355901063) (lf 13355901063)) (node (lf 9002839869819446395028) (lf 9002947964452679057476) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 7315693605) (lf 7527082309176361648144)) (node (node (lf 26939175854089) (lf 7231952413996934955016) (lf 26939175854089) (lf 26939175854089)) (lf 4362592287) (lf 2023669) (lf 95669054717996)) (node (node (lf 48932092846103) (lf 114359142055956) (lf 48932092846103) (lf 48932092846103)) (lf 59928551661581) (lf 3326247) (lf 954868681635692608)) (node (node (lf 1515657) (lf 118759604551736) (lf 1515657) (lf 1515657)) (lf 135804250415303) (lf 107212987498526) (lf 828747553117241358)))) (node (node (node (node (lf 1597575) (lf 747682760361295894) (lf 1597575) (lf 1597575)) (node (lf 26941189316623) (lf 130856380121176) (lf 26941189316623) (lf 26941189316623)) (lf 2056415) (lf 1144021519950659638)) (node (node (lf 11476787339) (lf 1130522266879852612) (lf 11476787339) (lf 11476787339)) (lf 1405158271937331224) (lf 62129722466349) (lf 963853888912949272)) (node (node (lf 14161207443) (lf 81373255860236) (lf 14161207443) (lf 14161207443)) (lf 12953567416) (lf 1040449) (lf 11543642156)) (node (node (lf 1269899) (lf 101165136543766) (lf 1269899) (lf 1269899)) (lf 44535388905489) (lf 3162439) (lf 698136016694919176))) (node (node (node (lf 9463472261) (lf 13959913552) (lf 9463472261) (lf 9463472261)) (node (lf 62126769446959) (lf 9002983976757023670310) (lf 62126769446959) (lf 62126769446959)) (lf 14832803997) (lf 13691805772)) (node (node (lf 112711552868493) (lf 1071975468972752984) (lf 112711552868493) (lf 112711552868493)) (lf 1548459) (lf 16040935598) (lf 105563585773596)) (node (node (lf 7822230220957885309074) (lf 91268994875406) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 116561454579844) (lf 3326217) (lf 7822284277342989189172)) (node (node (lf 303139) (lf 7305793441184017317910) (lf 303139) (lf 303139)) (lf 64327135043605) (lf 3244397) (lf 1130522262853320712))) (node (node (node (lf 2617368583) (lf 1098968479434702884) (lf 2617368583) (lf 2617368583)) (node (lf 1482805) (lf 7969876246530466807864) (lf 1482805) (lf 1482805)) (lf 876645) (lf 6420241635954756255760)) (node (node (lf 96217938911371) (lf 101164197019656) (lf 96217938911371) (lf 96217938911371)) (lf 4094074925) (lf 9224480056519836713138) (lf 7896071241543333707806)) (node (node (lf 6715326495144419672198) (lf 8781713106670514438158) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 48933703852101) (lf 3490079) (lf 963870383332311094)) (node (node (lf 10846928735012479320070) (lf 135251071254566) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 9003002017000365523092) (lf 878297594512916496) (lf 936833944040112140))) (node (node (node (lf 40133852274697) (lf 138001997414448) (lf 40133852274697) (lf 40133852274697)) (node (lf 31339772698647) (lf 9002983993249698086980) (lf 31339772698647) (lf 31339772698647)) (lf 7986864231) (lf 9371810759746200797200)) (node (node (lf 44531361882121) (lf 8781532959386884407304) (lf 44531361882121) (lf 44531361882121)) (lf 8523341855) (lf 2007257) (lf 7822230229749414133804)) (node (node (lf 48932092846089) (lf 135249863294996) (lf 48932092846089) (lf 48932092846089)) (lf 130306155323595) (lf 3244337) (lf 9371954901322555981888)) (node (node (lf 15772000427) (lf 108864805060676) (lf 15772000427) (lf 15772000427)) (lf 9076798002144061571222) (lf 918828892922937388) (lf 972862741193359374))))) (node (node (node (node (node (lf 90119) (lf 738675560972320788) (lf 90119) (lf 90119)) (node (lf 59926672416781) (lf 135253084520516) (lf 59926672416781) (lf 59926672416781)) (lf 15101272279) (lf 864786796906020910)) (node (node (lf 9740205143287027277830) (lf 882806692436803640) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 101717107859607) (lf 8707836089169320017990) (lf 101717107859607) (lf 101717107859607)) (lf 6912794663) (lf 139647641436176)) (node (node (lf 114908697059469) (lf 8781541966586139164680) (lf 114908697059469) (lf 114908697059469)) (lf 12819292335) (lf 2056435) (lf 105564659515436)) (node (node (lf 119307280507017) (lf 7674674278363839266836) (lf 119307280507017) (lf 119307280507017)) (lf 114912724033677) (lf 3178809) (lf 13691125836))) (node (node (node (lf 1089541) (lf 972862741730230294) (lf 1089541) (lf 1089541)) (node (lf 131403384938639) (lf 7969822192339821985828) (lf 131403384938639) (lf 131403384938639)) (lf 1663131) (lf 13087801408)) (node (node (lf 42334217707533) (lf 1130538759554515012) (lf 42334217707533) (lf 42334217707533)) (lf 1515703) (lf 15906717868) (lf 7895918118056491204636)) (node (node (lf 46732801187861) (lf 114358605185036) (lf 46732801187861) (lf 46732801187861)) (lf 1630403) (lf 3187075) (lf 9371765740242601426990)) (node (node (lf 990878240020267148) (lf 129752439291926) (lf 990878240020267148) (lf 990878240020267148)) (lf 14027423888) (lf 3457353) (lf 747682759421771784))) (node (node (node (lf 11074117765) (lf 16846340214) (lf 11074117765) (lf 11074117765)) (node (lf 62126769446929) (lf 972885277557686320) (lf 62126769446929) (lf 62126769446929)) (lf 17114603743) (lf 1335408)) (node (node (lf 7526974222789667537028) (lf 81372987424776) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 1564827) (lf 7584210993) (lf 10469900316)) (node (node (lf 30238650343447) (lf 118756785979406) (lf 30238650343447) (lf 30238650343447)) (lf 12027736550504384708614) (lf 3244303) (lf 12080513076)) (node (node (lf 1466531) (lf 9076734915458884042774) (lf 1466531) (lf 1466531)) (lf 117112149942421) (lf 3482023) (lf 1130538755527983112))) (node (node (node (lf 10134560903) (lf 891803996086911014) (lf 10134560903) (lf 10134560903)) (node (lf 93091568025198314593337364) (lf 8707836081472738623544) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1990891) (lf 94567664025616)) (node (node (lf 783713206245908618) (lf 129751499767816) (lf 783713206245908618) (lf 783713206245908618)) (lf 12953559213) (lf 69826975031351) (lf 116558836432926)) (node (node (lf 7896026205551422750854) (lf 7674521155976508391444) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 15772262603) (lf 3309861) (lf 9371864829330008408128)) (node (node (lf 12282290311) (lf 14496235568) (lf 12282290311) (lf 12282290311)) (lf 65426915254295) (lf 918841536568459288) (lf 1107970729880502284)))) (node (node (node (node (lf 1138821) (lf 891797948303196180) (lf 1138821) (lf 1138821)) (node (lf 130303739076749) (lf 130855172161606) (lf 130303739076749) (lf 130303739076749)) (lf 1827037) (lf 95662344003630)) (node (node (lf 9731907717) (lf 1130522266074546232) (lf 9731907717) (lf 9731907717)) (node (lf 9076626847213796245654) (lf 9003074076237361938520) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15906726059) (lf 95667712540696)) (node (node (lf 936828446616682632) (lf 9002947931467330224136) (lf 936828446616682632) (lf 936828446616682632)) (lf 17114325167) (lf 8523800687) (lf 11543314476)) (node (node (lf 972878684850667656) (lf 8707754996888236507156) (lf 972878684850667656) (lf 972878684850667656)) (lf 130305886822541) (lf 3473723) (lf 14362214486))) (node (node (node (lf 4630585349) (lf 1269808) (lf 4630585349) (lf 4630585349)) (node (lf 1071961176664260750) (lf 8781713118765142343716) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 761941) (lf 112163272884296)) (node (node (lf 86321394720907) (lf 1062958374113345606) (lf 86321394720907) (lf 86321394720907)) (lf 12953526425) (lf 1957999) (lf 94568469331996)) (node (node (lf 86321931657349) (lf 135249326424076) (lf 86321931657349) (lf 86321931657349)) (lf 46734412161093) (lf 3449251) (lf 95665028399150)) (node (node (lf 10551960982613777399830) (lf 882787994900496406) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 14295916691) (lf 3473749) (lf 828747552714588168))) (node (node (node (lf 13221798021) (lf 882795697320525860) (lf 13221798021) (lf 13221798021)) (node (lf 12282405043) (lf 972886377069330480) (lf 12282405043) (lf 12282405043)) (lf 123710025179345) (lf 5756068777307456864272)) (node (node (lf 81604190059559036492267526) (lf 7674512142180183867400) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 2056371) (lf 7583965233) (lf 7084369466302363254814)) (node (node (lf 47832447049751) (lf 7969732108252646506510) (lf 47832447049751) (lf 47832447049751)) (lf 117661100425350) (lf 3424537) (lf 7822284278442500816950)) (node (node (lf 10773348923200854310916) (lf 118758262374436) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 134704738771093) (lf 3449251) (lf 10403020812))) (node (node (node (lf 11208351879) (lf 1062940781927301158) (lf 11208351879) (lf 11208351879)) (node (lf 6936804533563976614036) (lf 9002902928456405270596) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1597603) (lf 7527055287578597376016)) (node (node (lf 9346855575561) (lf 891787497708060680) (lf 9346855575561) (lf 9346855575561)) (lf 12684992669) (lf 17114783959) (lf 1144001175227334686)) (node (node (lf 48929945346069) (lf 101165002326036) (lf 48929945346069) (lf 48929945346069)) (lf 59928820162629) (lf 3227943) (lf 12885819456)) (node (node (lf 1368201) (lf 107764488110136) (lf 1368201) (lf 1368201)) (lf 135804250415315) (lf 107212853280796) (lf 738675560569667598)))) (node (node (node (node (lf 1138823) (lf 1098963531162615828) (lf 1138823) (lf 1138823)) (node (lf 1062952877763674252) (lf 130855843250256) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1810587) (lf 107214463893556)) (node (node (lf 1006739467) (lf 1130512371275055172) (lf 1006739467) (lf 1006739467)) (lf 31339772813337) (lf 1941613) (lf 7896026202248525037592)) (node (node (lf 10134659219) (lf 8781713103371979554824) (lf 10134659219) (lf 10134659219)) (lf 106115624304824) (lf 9408965512754617893054) (lf 7822338316140471222316)) (node (node (lf 1286299) (lf 9076734914359372414996) (lf 1286299) (lf 1286299)) (lf 8707854107422429315212) (lf 3195205) (lf 963886876006727764))) (node (node (node (lf 2483200005) (lf 16845930564) (lf 2483200005) (lf 2483200005)) (node (lf 26941189365777) (lf 7969876236634862157862) (lf 26941189365777) (lf 26941189365777)) (lf 15101305045) (lf 117660831105096)) (node (node (lf 112709673787525) (lf 1130538759688732742) (lf 112709673787525) (lf 112709673787525)) (lf 11584834534455200006170) (lf 140203773485231) (lf 7896017197248293535772)) (node (node (lf 117110136348821) (lf 8781713105571002810380) (lf 117110136348821) (lf 117110136348821)) (lf 117111747289221) (lf 3227913) (lf 963865985285799982)) (node (node (lf 999886538786652302) (lf 7231952421693516349462) (lf 999886538786652302) (lf 999886538786652302)) (lf 1744981) (lf 3514795) (lf 1130512367248523272))) (node (node (node (lf 2617319431) (lf 1130522264732368932) (lf 2617319431) (lf 2617319431)) (node (lf 16308953267) (lf 1071975465952673840) (lf 16308953267) (lf 16308953267)) (lf 123709958062288) (lf 6641530507245635469328)) (node (node (lf 87420906365063) (lf 7305586267904576503816) (lf 87420906365063) (lf 87420906365063)) (lf 4362575917) (lf 16577880275) (lf 9371765731446508404766)) (node (node (lf 100615985504407) (lf 7969876223440722624526) (lf 100615985504407) (lf 100615985504407)) (lf 48933703852103) (lf 3490077) (lf 12214730806)) (node (node (lf 12148056197) (lf 11140464678) (lf 12148056197) (lf 12148056197)) (lf 8117540287063797563540) (lf 3441021) (lf 828747552983023628))) (node (node (node (lf 13356032135) (lf 107762541953072) (lf 13356032135) (lf 13356032135)) (node (lf 9002857884217955877012) (lf 9076734940747651481668) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 7852564549) (lf 7822230214356251344912)) (node (node (lf 44531361898505) (lf 7305739390291907379208) (lf 44531361898505) (lf 44531361898505)) (lf 4228309023) (lf 16577896633) (lf 783720900679024684)) (node (node (lf 31337759285257) (lf 118757188632596) (lf 31337759285257) (lf 31337759285257)) (lf 100344827885064449117683724) (lf 3457325) (lf 963875880890449984)) (node (node (lf 101166211170440) (lf 129754720993336) (lf 101166211170440) (lf 101166211170440)) (lf 119311441649815) (lf 783720904101576748) (lf 882790748645785614)))) (node (node (node (node (lf 1204363) (lf 85222217875478) (lf 1204363) (lf 1204363)) (node (lf 61026184060967) (lf 135254426697816) (lf 61026184060967) (lf 61026184060967)) (lf 1826971) (lf 105564055601216)) (node (node (lf 13624270987) (lf 1062957274601717828) (lf 13624270987) (lf 13624270987)) (lf 1405158271937314840) (lf 7315497005) (lf 117657945423896)) (node (node (lf 1220629) (lf 7674512144379207122956) (lf 1220629) (lf 1220629)) (lf 12953551032) (lf 925793) (lf 954857686519414828)) (node (node (lf 10478164998020038606868) (lf 107762206408726) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 62127843385361) (lf 3211591) (lf 698139315229851656))) (node (node (node (lf 10000343173) (lf 14496784472) (lf 10000343173) (lf 10000343173)) (node (lf 62125695688721) (lf 8781713119864653971494) (lf 62125695688721) (lf 62125695688721)) (lf 14832738461) (lf 954875284275494988)) (node (node (lf 95118293049477) (lf 1098997066737025112) (lf 95118293049477) (lf 95118293049477)) (lf 1548443) (lf 17047609518) (lf 7822284264148849655836)) (node (node (lf 7822230218758660702340) (lf 9529851918) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 954875284410613892) (lf 3195149) (lf 7896071253637961613364)) (node (node (lf 319523) (lf 7674728322658879438870) (lf 319523) (lf 319523)) (lf 102762089264516544363790356) (lf 3309933) (lf 1062934733338279944))) (node (node (node (lf 4764852231) (lf 91269867372582) (lf 4764852231) (lf 4764852231)) (node (lf 31339638464533) (lf 9076680890955053170744) (lf 31339638464533) (lf 31339638464533)) (lf 827427) (lf 6641602564839673528336)) (node (node (lf 96217938911367) (lf 107761266884616) (lf 96217938911367) (lf 96217938911367)) (lf 499765) (lf 7852433461) (lf 864777997390446622)) (node (node (lf 7895918115861830975622) (lf 82473304375316) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 44535120437257) (lf 3178789) (lf 12885491776)) (node (node (lf 10847144907794593103878) (lf 12348489776) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 9003002018649834291348) (lf 918813493921341456) (lf 972862741059141644))) (node (node (node (lf 9739988966106397196292) (lf 114359611818032) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 65424767508519) (lf 8781713136357328388164) (lf 65424767508519) (lf 65424767508519)) (lf 7449927751) (lf 112159850332176)) (node (node (lf 44533509398541) (lf 9002893888271801679880) (lf 44533509398541) (lf 44533509398541)) (lf 12953575607) (lf 2007225) (lf 810742498443296812)) (node (node (lf 10330573011789929414664) (lf 882786895388868628) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 114912724082829) (lf 3309873) (lf 1144019866925006912)) (node (node (lf 15772016811) (lf 114362363281476) (lf 15772016811) (lf 15772016811)) (lf 1777753) (lf 918841537910636588) (lf 1062934733740933134))))) (node (node (node (node (node (lf 155659) (lf 747682760227078164) (lf 155659) (lf 155659)) (node (lf 59926403915789) (lf 114362497499206) (lf 59926403915789) (lf 59926403915789)) (lf 15101272277) (lf 878307492130979886)) (node (node (lf 9740205143287027277828) (lf 891813891691561016) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 7010591510958326464662) (lf 8781623065464292442182) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7449976939) (lf 7084252369413516525592)) (node (node (lf 114908697059465) (lf 9002902895471056437256) (lf 114908697059465) (lf 114908697059465)) (lf 12819292319) (lf 2056427) (lf 7896071249239915102252)) (node (node (lf 119307280490633) (lf 7305793440084505690132) (lf 119307280490633) (lf 119307280490633)) (lf 130306960662733) (lf 3211577) (lf 954875278705459276))) (node (node (node (lf 872488965) (lf 1071941933532561430) (lf 872488965) (lf 872488965)) (node (lf 855780147877691534) (lf 8707836070477622345764) (lf 855780147877691534) (lf 855780147877691534)) (lf 9224371956932425629850) (lf 954870336271843392)) (node (node (lf 42334217805837) (lf 936857584546742342) (lf 42334217805837) (lf 42334217805837)) (lf 12953526453) (lf 130307833036972) (lf 9371657643955939688476)) (node (node (lf 83418980840614172431630340) (lf 118756651761676) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 1663171) (lf 3195139) (lf 105564793733166)) (node (node (lf 990895282651873428) (lf 130851950936086) (lf 990895282651873428) (lf 990895282651873428)) (lf 15034097808) (lf 3457357) (lf 1130494775062216712))) (node (node (node (lf 13221601413) (lf 747687708499165220) (lf 13221601413) (lf 13221601413)) (node (lf 11216124826914795126800) (lf 1062957271447273520) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 15101321375) (lf 1597552)) (node (node (lf 7527046286980775231620) (lf 666607514862911496) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 2056383) (lf 62129856716849) (lf 7896161312436369653788)) (node (node (lf 47830836387863) (lf 130851414065166) (lf 47830836387863) (lf 47830836387863)) (lf 14362927298) (lf 3457297) (lf 7896161325630509187124)) (node (node (lf 1351717) (lf 9002983967960930648086) (lf 1351717) (lf 1351717)) (lf 121510599237781) (lf 3195253) (lf 698136016963354636))) (node (node (node (lf 11208302727) (lf 1130512369261789222) (lf 11208302727) (lf 11208302727)) (node (lf 99517816152213) (lf 8781623057767711047736) (lf 99517816152213) (lf 99517816152213)) (lf 1925315) (lf 774698308261478416)) (node (node (lf 783713206245908614) (lf 130851011411976) (lf 783713206245908614) (lf 783713206245908614)) (lf 12953559197) (lf 17114783987) (lf 117658348077086)) (node (node (lf 1253401) (lf 8707538824106122330132) (lf 1253401) (lf 1253401)) (lf 13758980235) (lf 3326245) (lf 116561118134336)) (node (node (lf 819750800901554310) (lf 15838576688) (lf 819750800901554310) (lf 819750800901554310)) (lf 65426780905495) (lf 13087473688) (lf 698139315632504846)))) (node (node (node (node (lf 1204357) (lf 936833944576983060) (lf 1204357) (lf 1204357)) (node (lf 846771849111306380) (lf 135253218738246) (lf 846771849111306380) (lf 846771849111306380)) (lf 1810643) (lf 918841538044854318)) (node (node (lf 10268778629) (lf 1071957876786708536) (lf 10268778629) (lf 10268778629)) (lf 9076653869361651826838) (lf 16040943819) (lf 6715425574329711493144)) (node (node (lf 114358941237384) (lf 9076734907762302648328) (lf 114358941237384) (lf 114358941237384)) (lf 17114325151) (lf 1148555360443678942) (lf 954857684640268332)) (node (node (lf 972878684850651272) (lf 8781541973183208931348) (lf 972878684850651272) (lf 972878684850651272)) (lf 8707854109071898132676) (lf 3506491) (lf 139652339056726))) (node (node (node (lf 1409392645) (lf 12349300792) (lf 1409392645) (lf 1409392645)) (node (lf 1071961176664227982) (lf 972868784883105830) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 6241820701) (lf 1335368)) (node (node (lf 95117487743115) (lf 1071965573368102982) (lf 95117487743115) (lf 95117487743115)) (lf 1581241) (lf 69826572574767) (lf 774704905331245084)) (node (node (lf 117108525703317) (lf 7305739392490930634764) (lf 117108525703317) (lf 117108525703317)) (lf 97926681079912863791333380) (lf 3514795) (lf 117659421818926)) (node (node (lf 86441664369572064459407374) (lf 891795194289455126) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 16309215443) (lf 3424599) (lf 882790748243132424))) (node (node (node (lf 1105927) (lf 891802896575283236) (lf 1105927) (lf 1105927)) (node (lf 12148170899) (lf 1062958370958917680) (lf 12148170899) (lf 12148170899)) (lf 123709890961617) (lf 6641512492847125954576)) (node (node (lf 9961448974183116652550) (lf 82472499068936) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 1400987) (lf 1990771) (lf 7527091324072197799966)) (node (node (lf 87421443301523) (lf 7969741115451901263886) (lf 87421443301523) (lf 87421443301523)) (lf 44535120453701) (lf 3391773) (lf 7896071254737473241142)) (node (node (lf 10773348927598900822020) (lf 129753378816036) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 121510330671253) (lf 3187075) (lf 738675560435449868))) (node (node (node (lf 13355835527) (lf 1071947981182058534) (lf 13355835527) (lf 13355835527)) (node (lf 9002857885867424759972) (lf 9076689904751377694788) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 133056612024482) (lf 95667175669776)) (node (node (lf 26939175854093) (lf 936823494652854280) (lf 26939175854093) (lf 26939175854093)) (lf 864795044384964764) (lf 17114783927) (lf 6641611587432091074604)) (node (node (lf 31337759301641) (lf 107762072190996) (lf 31337759301641) (lf 31337759301641)) (lf 44535388872717) (lf 3260711) (lf 139650862661696)) (node (node (lf 1515685) (lf 108863999754296) (lf 1515685) (lf 1515685)) (lf 119311441748119) (lf 13087506460) (lf 747682759824424974)))) (node (node (node (node (lf 1204359) (lf 10403102742) (lf 1204359) (lf 1204359)) (node (lf 1062952877763625100) (lf 135253889826896) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 1827027) (lf 878307492667850806)) (node (node (lf 9597722763) (lf 936856485035114564) (lf 9597722763) (lf 9597722763)) (lf 35737953558553) (lf 7584194637) (lf 105563317338136)) (node (node (lf 14161191059) (lf 78074720927756) (lf 14161191059) (lf 14161191059)) (lf 106115624304824) (lf 1040497) (lf 7896125292435443646508)) (node (node (lf 1302683) (lf 9002983966861419020308) (lf 1302683) (lf 1302683)) (lf 1712209) (lf 3293509) (lf 1144037459111051360))) (node (node (node (lf 4630683653) (lf 13288824902) (lf 4630683653) (lf 4630683653)) (node (lf 62125695688749) (lf 8707836071577133973542) (lf 62125695688749) (lf 62125695688749)) (lf 15101305037) (lf 13087146056)) (node (node (lf 95118293082253) (lf 972891879123910736) (lf 95118293082253) (lf 95118293082253)) (lf 1564861) (lf 17047609578) (lf 7084369465202851627036)) (node (node (lf 6641530511650192507012) (lf 81373390077966) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 116561924366530) (lf 3260681) (lf 1144009971320356910)) (node (node (lf 999903581552459926) (lf 7305739397988488773654) (lf 999903581552459926) (lf 999903581552459926)) (lf 48933972254741) (lf 3162467) (lf 936833943771676680))) (node (node (node (lf 4764803079) (lf 1062939682415673380) (lf 4764803079) (lf 4764803079)) (node (lf 16308920467) (lf 7305793459875714990136) (lf 16308920467) (lf 16308920467)) (lf 123709823844560) (lf 7822122127965194256400)) (node (node (lf 96216999387271) (lf 7674521149379438624776) (lf 96216999387271) (lf 96216999387271)) (lf 4362575901) (lf 16577880243) (lf 7527136360068471586846)) (node (node (lf 100615985488019) (lf 8707836058382994440206) (lf 100615985488019) (lf 100615985488019)) (lf 44535120453641) (lf 3408159) (lf 139650191573046)) (node (node (lf 810742502000967812) (lf 118758396592166) (lf 810742502000967812) (lf 810742502000967812)) (lf 9003002018649834406036) (lf 3473789) (lf 882790748511567884))) (node (node (node (lf 7305658333200028598407) (lf 138001863180336) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9002857885867424645268) (lf 8707836088069808390212) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 7852564517) (lf 7527091316375616405520)) (node (node (lf 44533509398543) (lf 7674674271766769500168) (lf 44533509398543) (lf 44533509398543)) (lf 8523341879) (lf 2023641) (lf 7084360466799689891884)) (node (node (lf 48929945329673) (lf 129752305074196) (lf 48929945329673) (lf 48929945329673)) (lf 100344827939109294114897932) (lf 3178801) (lf 9371909865326282195008)) (node (node (lf 3154485291) (lf 130854232637496) (lf 3154485291) (lf 3154485291)) (lf 9076798002144061571270) (lf 810742495423397932) (lf 891797947900542990)))) (node (node (node (node (lf 1597579) (lf 882790749182656534) (lf 1597579) (lf 1597579)) (node (lf 61026184060943) (lf 135255768875116) (lf 61026184060943) (lf 61026184060943)) (lf 1728715) (lf 107215269199936)) (node (node (lf 1155085) (lf 1071964473856475204) (lf 1155085) (lf 1155085)) (lf 12416639157) (lf 110016382146554406048989228) (lf 10201464856)) (node (node (lf 29139004497941) (lf 90169349013516) (lf 29139004497941) (lf 29139004497941)) (lf 565315) (lf 925761) (lf 963864885774172204)) (node (node (lf 10478164998020038606860) (lf 108861718052886) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 12396716465226405969936) (lf 3227975) (lf 10402988040))) (node (node (node (lf 11074084997) (lf 15838961772) (lf 11074084997) (lf 11074084997)) (node (lf 35737416605713) (lf 891813885987192880) (lf 35737416605713) (lf 35737416605713)) (lf 6376054815) (lf 112163273179212)) (node (node (lf 112711552835717) (lf 76974940848136) (lf 112711552835717) (lf 112711552835717)) (lf 2056381) (lf 7584211053) (lf 7822338307344378200092)) (node (node (lf 7822230220957683957892) (lf 107761669537806) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1630279) (lf 3244301) (lf 864790092018352180)) (node (node (lf 1351843) (lf 8707745990788493377558) (lf 1351843) (lf 1351843)) (lf 119311307530437) (lf 3162479) (lf 1071941932593037320))) (node (node (node (lf 2617434119) (lf 828753601303609382) (lf 2617434119) (lf 2617434119)) (node (lf 64325255864357) (lf 7674737348549831868472) (lf 64325255864357) (lf 64325255864357)) (lf 942183) (lf 7084324422609508073488)) (node (node (lf 6420178585566483398790) (lf 108860778528776) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 4094009373) (lf 13724904574675183108148) (lf 9371810767442782191646)) (node (node (lf 7896026205551489900690) (lf 675621311187435540) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 48933166948361) (lf 3195173) (lf 105560633049152)) (node (node (lf 10847144912192639614982) (lf 13153894448) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 1761367) (lf 13087408144) (lf 1062934733606715404))) (node (node (node (lf 79791760533807327459983364) (lf 118757658394672) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 65424767508503) (lf 8781587036667273412678) (lf 65424767508503) (lf 65424767508503)) (lf 7449927719) (lf 8265060158517142978576)) (node (node (lf 44533509398537) (lf 9076680864566774104072) (lf 44533509398537) (lf 44533509398537)) (lf 12953575599) (lf 16443449529) (lf 9371756731943835041836)) (node (node (lf 10330573028832560988168) (lf 972858889278455828) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 130305886871693) (lf 3424565) (lf 14362001480)) (node (node (lf 1417261) (lf 118760409858116) (lf 1417261) (lf 1417261)) (lf 48934106603545) (lf 11544059948) (lf 1071941932995690510))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 85222083657748) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238059478307651596) (lf 118760544075846) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 15101272217) (lf 95662343831587)) (node (node (lf 9731907719) (lf 936849887965347896) (lf 9731907719) (lf 9731907719)) (node (lf 9076653869361651925158) (lf 8781713137456840015942) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16040960235) (lf 7895909108658213191704)) (node (node (lf 114908697043081) (lf 9076689871766028861448) (lf 114908697043081) (lf 114908697043081)) (lf 17114325175) (lf 958573) (lf 864785693971841068)) (node (node (lf 828746454143238280) (lf 9076680871163843870740) (lf 828746454143238280) (lf 828746454143238280)) (lf 121510062301325) (lf 3277113) (lf 14227996756))) (node (node (node (lf 1409359877) (lf 11007123492) (lf 1409359877) (lf 1409359877)) (node (lf 1071961176664260774) (lf 8781623046772594769956) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1810525) (lf 963877535526600768)) (node (node (lf 81000834017446539126980612) (lf 972886381565771846) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 1515701) (lf 130307833036972) (lf 774704902646890524)) (node (node (lf 99516071190675) (lf 129751768203276) (lf 99516071190675) (lf 99516071190675)) (lf 1728707) (lf 3219847) (lf 864786793483468846)) (node (node (lf 990895282651873420) (lf 134150485868566) (lf 990895282651873420) (lf 990895282651873420)) (lf 123159329734800) (lf 3244369) (lf 85221278351368))) (node (node (node (lf 11074183301) (lf 90170355744804) (lf 11074183301) (lf 11074183301)) (node (lf 11216124835161333661712) (lf 1071964470836232240) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 17114587295) (lf 17047249022)) (node (node (lf 1171471) (lf 7231790284410349322248) (lf 1171471) (lf 1171471)) (lf 1466539) (lf 7584194641) (lf 954848890426392604)) (node (node (lf 47832447000599) (lf 135249460641806) (lf 47832447000599) (lf 47832447000599)) (lf 13356253318) (lf 3277077) (lf 864791188845625398)) (node (node (lf 10773132750418740527108) (lf 11006246948) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 134704738771141) (lf 3277173) (lf 698139315498287116))) (node (node (node (lf 13355786375) (lf 936839992360697894) (lf 13355786375) (lf 13355786375)) (node (lf 103915996881045) (lf 8707755023276515573828) (lf 103915996881045) (lf 103915996881045)) (lf 1925283) (lf 7084333429808762830864)) (node (node (lf 783713206178758790) (lf 135249057988616) (lf 783713206178758790) (lf 783713206178758790)) (lf 12685058221) (lf 16577880279) (lf 10604118046)) (node (node (lf 13745439023113) (lf 91269397528596) (lf 13745439023113) (lf 13745439023113)) (lf 1053954476615417994) (lf 3162407) (lf 117660629778496)) (node (node (lf 1368229) (lf 15972810800) (lf 1368229) (lf 1368229)) (lf 103367511432038939215151126) (lf 107212585173016) (lf 698140415144149006)))) (node (node (node (node (lf 1335429) (lf 972862741596012564) (lf 1335429) (lf 1335429)) (node (lf 1062952877763674276) (lf 118761215164496) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1810635) (lf 11678277678)) (node (node (lf 10268844169) (lf 1098979474550980664) (lf 10268844169) (lf 10268844169)) (lf 9076653868811560468630) (lf 16040943787) (lf 7084360455804573614104)) (node (node (lf 114358941221000) (lf 8707836055084459556872) (lf 114358941221000) (lf 114358941221000)) (lf 4362543153) (lf 1148555360443547838) (lf 94565516771372)) (node (node (lf 237595) (lf 9076689878363098628116) (lf 237595) (lf 237595)) (lf 8117504253868195217548) (lf 3350935) (lf 15033303136))) (node (node (node (lf 2483134469) (lf 16845832248) (lf 2483134469) (lf 2483134469)) (node (lf 8781505959233624260750) (lf 7231952430489609371686) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 761933) (lf 1597512)) (node (node (lf 86321394720901) (lf 1098987171132375110) (lf 86321394720901) (lf 86321394720901)) (lf 12953526425) (lf 69826438291503) (lf 7084360458003596869660)) (node (node (lf 99516071190661) (lf 8707836057283482812428) (lf 99516071190661) (lf 99516071190661)) (lf 97926681115941660810297348) (lf 3178761) (lf 11677859886)) (node (node (lf 105014031999119) (lf 936831191234248726) (lf 105014031999119) (lf 105014031999119)) (lf 16309182611) (lf 3277145) (lf 1130511267736879112))) (node (node (node (lf 1006706695) (lf 1130512369127571492) (lf 1006706695) (lf 1006706695)) (node (lf 16308936883) (lf 1071965570347876400) (lf 16308936883) (lf 16308936883)) (lf 123709958095064) (lf 684626313029550096)) (node (node (lf 87420906365067) (lf 675614714117668872) (lf 87420906365067) (lf 87420906365067)) (lf 2056363) (lf 7986913395) (lf 100066161770526)) (node (node (lf 100615582834835) (lf 972855590743572494) (lf 100615582834835) (lf 100615582834835)) (lf 48933166964805) (lf 3440925) (lf 7896125297933001785398)) (node (node (lf 12148121765) (lf 130852890460196) (lf 12148121765) (lf 12148121765)) (lf 134704470204565) (lf 3219847) (lf 747682759690207244))) (node (node (node (lf 11208417415) (lf 1107976778201088038) (lf 11208417415) (lf 11208417415)) (node (lf 9002857885867424759956) (lf 8781587035567761784900) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 7315693637) (lf 783705507516235792)) (node (node (lf 44531361898509) (lf 972852292208689160) (lf 44531361898509) (lf 44531361898509)) (lf 1564735) (lf 140204310421687) (lf 7527055302971760164908)) (node (node (lf 48929945346057) (lf 108861583835156) (lf 48929945346057) (lf 48929945346057)) (lf 59928820162573) (lf 3309863) (lf 7896161332227578953792)) (node (node (lf 1351817) (lf 114361557975096) (lf 1351817) (lf 1351817)) (lf 122610110881991) (lf 878307491057238046) (lf 85221681004558)))) (node (node (node (node (lf 1335431) (lf 738675561106538518) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 129756868477016) (lf 1433647) (lf 1433647)) (lf 1827019) (lf 107214598438966)) (node (node (lf 13624254603) (lf 972885282054144068) (lf 13624254603) (lf 13624254603)) (lf 1405154423445291032) (lf 7584194605) (lf 7822284261949826400280)) (node (node (lf 12013723795) (lf 7969633027961332547596) (lf 12013723795) (lf 12013723795)) (lf 12953567420) (lf 1040481) (lf 117659287601196)) (node (node (lf 1269907) (lf 10066722838) (lf 1269907) (lf 1269907)) (lf 62127843418185) (lf 3342661) (lf 698134917183275016))) (node (node (node (lf 4630814725) (lf 16845946950) (lf 4630814725) (lf 4630814725)) (node (lf 35737416622097) (lf 8781623047872106397734) (lf 35737416622097) (lf 35737416622097)) (lf 15101304989) (lf 139651063988296)) (node (node (lf 112710479126669) (lf 1071971070926241872) (lf 112710479126669) (lf 112710479126669)) (lf 1548467) (lf 139654017663150) (lf 7896026204447548293148)) (node (node (lf 7822122132367603810436) (lf 82472901722126) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 112163408068740) (lf 3293449) (lf 9371765743541136310324)) (node (node (lf 999903581552459918) (lf 7674674279463350894614) (lf 999903581552459918) (lf 999903581552459918)) (lf 64327403610133) (lf 3195245) (lf 972862740790706184))) (node (node (node (lf 1543626759) (lf 1071946881670430756) (lf 1543626759) (lf 1543626759)) (node (lf 8929043885775664726162) (lf 7674728341350577111096) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 843877) (lf 7526983229984559317008)) (node (node (lf 96217938927759) (lf 9127198728) (lf 96217938927759) (lf 96217938927759)) (lf 532541) (lf 16309182643) (lf 105563719991326)) (node (node (lf 100615985488007) (lf 8781623034677966864398) (lf 100615985488007) (lf 100615985488007)) (lf 48933166964745) (lf 3440927) (lf 7896161326730020814902)) (node (node (lf 1368103) (lf 130853024677926) (lf 1368103) (lf 1368103)) (lf 9002984002601856041108) (lf 774708755769425936) (lf 891797947766325260))) (node (node (node (lf 1122313) (lf 108862053597232) (lf 1122313) (lf 1122313)) (node (lf 1499191) (lf 8781623064364780814404) (lf 1499191) (lf 1499191)) (lf 6778560549) (lf 864770300809052176)) (node (node (lf 26939175837705) (lf 8707745983091911983112) (lf 26939175837705) (lf 26939175837705)) (lf 4228243487) (lf 2023609) (lf 7527082324569524437036)) (node (node (lf 48932092846101) (lf 130851816718356) (lf 48932092846101) (lf 48932092846101)) (lf 114912724082885) (lf 3211569) (lf 1008911877164236864)) (node (node (lf 11745468587) (lf 135252279214136) (lf 11745468587) (lf 11745468587)) (lf 8191327264458147414166) (lf 878307491996762156) (lf 936833944174329870)))) (node (node (node (node (lf 1597587) (lf 891797948437413910) (lf 1597587) (lf 1597587)) (node (lf 61026049777679) (lf 135255903092846) (lf 61026049777679) (lf 61026049777679)) (lf 2056403) (lf 918841539252813888)) (node (node (lf 24740957921293) (lf 1098986071620747332) (lf 24740957921293) (lf 24740957921293)) (lf 12953526455) (lf 130307900154029) (lf 6715326497336932417564)) (node (node (lf 46731190542357) (lf 9395634188) (lf 46731190542357) (lf 46731190542357)) (lf 581699) (lf 794689) (lf 1144008871808729132)) (node (node (lf 85837127663780156267462668) (lf 114359276273686) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 123709085556881) (lf 3293511) (lf 16845438984))) (node (node (node (lf 13221568645) (lf 15973179502) (lf 13221568645) (lf 13221568645)) (node (lf 62126769446957) (lf 891820483057057840) (lf 62126769446957) (lf 62126769446957)) (lf 8523603999) (lf 14228676692)) (node (node (lf 112711552966797) (lf 6789032397843495747592) (lf 112711552966797) (lf 112711552966797)) (lf 1564851) (lf 62129856946225) (lf 918820093407363100)) (node (node (lf 7822230220957885309060) (lf 108861181181966) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12027736542807803314182) (lf 3293453) (lf 9371810779537410097204)) (node (node (lf 1368227) (lf 7674737329858134196246) (lf 1368227) (lf 1368227)) (lf 134704738771155) (lf 3285391) (lf 1098963530357309448))) (node (node (node (lf 4765048839) (lf 882796796832153638) (lf 4765048839) (lf 4765048839)) (node (lf 64325255864341) (lf 9002947957855609290808) (lf 64325255864341) (lf 64325255864341)) (lf 843843) (lf 774698305577123856)) (node (node (lf 711647915559436422) (lf 114358336749576) (lf 711647915559436422) (lf 711647915559436422)) (lf 499757) (lf 16443662517) (lf 7896125284738862252062)) (node (node (lf 7896026202252887867526) (lf 7231799298206673846292) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 48933703852041) (lf 3227941) (lf 112163071557696)) (node (node (lf 12282355879) (lf 13288128560) (lf 12282355879) (lf 12282355879)) (lf 65426915254343) (lf 878307490654584856) (lf 1071941932861472780))) (node (node (node (lf 9740205138888510980100) (lf 129752774836272) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 65424633159703) (lf 9002947965552190685254) (lf 65424633159703) (lf 65424633159703)) (lf 7986798663) (lf 117657408552976)) (node (node (lf 10035389090457605734408) (lf 7674737322161552801800) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 12953575583) (lf 1777849) (lf 864785691287486508)) (node (node (lf 10330573028832560971784) (lf 7231952420594004721684) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 121510062301381) (lf 3506485) (lf 917576)) (node (node (lf 26941055082509) (lf 129755526299716) (lf 26941055082509) (lf 26941055082509)) (lf 12691792317210304249880) (lf 13087637548) (lf 1130534357884059662))))))
set_option maxRecDepth 524288 in
private def p16480 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc342238558965b10d41c64b2b84ee057a594c473065d2c9e01f8336964b105c22840cd84320332585c2e515212a4e13c8a9296071cb40a5872095ef11140d943cf879e2b9a577c0670695213e426884f08492b961b6832c95272b0c5778ad48b87016c2e145718ae22b0a546c4f509f2136423640ab815600822e7c3050b9b11142ac45cb886e0ba40d345c9886e068a066c0cd15ca076a2e1cac3090608642b8c5a10ae2076a1e6ca97079916c60c98a928b4f11ec57b459d80be16722d2c5051519163e1908b2488ff12fc585445b80a62bea1edc05d08b50c7e18f847e8337017c1ed418f831e066a0e4c1b90391071e0dc81c6839b06e40e6419d831e06720cfc18f033d0cc618e8330835b06440d641ab832206aa0ecc1bb03b10d0618f834083b706ec0ed41b7861206da1a1c31f068514e62c785388b3f16c42cf453f8b6214fa2d1c5c30b4916362e185a28a8b170c2a2457d8b9615f22c5c5c90b4d14ee2e7853a800f173400342b38b1a0aca2c4c589056514862c582b2800f14840034afd80b62c0a56ac05f15f909d6191827483cb06fc0f241cb88e2072a1f6c32707d92b0e02f8ad48a230c9456144d98a061362286c5010a19143e280850e892314042884367864a0d9a0d1c193034506a60c981a883ab06f40ea433b86420cea12bc5050921070e0e1825687630c9c1d841b3832a06ca19bc321066d0cd61908334881314042044ab786422ada4a4c05b00be2522592c383066d2c8e16382c1050d08560a680208423084415c82149643006c0604b1f84b204ea2b8c58f0ae12c7620683f489a3002c07043cd89a2109408c83b087870f341e1432f863a0cba0eec1bb03b92bde0dd8b03043e2bda58dc0eb00fd2c66024802095db06ec5764b17890e128258acacf00f50fce03883f287830f0421243478646019c1a345b78b9e16da2a0c5cd0a812c2e101846f06e22c2a589c5670489170625885710b1e17021e4c44308a10ce61e4833896230c0418b4afb83762bea2cec3e10b392c3e23184b88b3b0c7c241859d07b709e457e4185830a00ec04843d787ae10341ed459d95de0d022bac33f0a8703342a1859c8acf15d42b34b0d8572089222dc45b08ae09e40ee4b0586422c1257fc05515fe0202042c1bb01092c2e242849c9613085c0704aef95de167a583c323160b01141c5833686930c8c1a44b0388f60cfa56bc4b509031394236408589022b5a041c48709490006041800101092c0618e802b065d2bfe29c858f0b422b52565c48709710ce619083388b272b2c2c9433980920ce257ec1bb09060772568c1bb02da09e4568808295f708640ed4af9842e039a57bc59f15de076a57ac30d088e06d2579c00900320f1c19c4af1879204da577c5b10add2bb610d81da95d701cc55a4ae9878e2b1a573c321067111fe23f83e5068114de040828d8b6214da145c28b057e0a32572c56b0a8717242a149f1801a00240ac46f58012056a1a2c323068909d6036834684e309d415b827087e30fc41a242df85ae0b7c37a416182c225ac0ba89f082c305cc0bc897282bb058400a815c95c72b8c4b989f102d22682571cae312d605c44ad4ae382ee05ac4cc4ae1822604d22b9c5c30ae50f0e1e1842483cb0c1418481e495bf0c0c14244558226056a0e5c1b9005e08140e542ad855a0c62229c4550816114a2c0c5cb0b01069e0c981a695bb0ab41884adb8332064c06145c58b9e171256cc09501bd2b2602a8ac895af09ec0ee4ad589060cfe18f833e8b8f0c7c02f83408b7f15842df85c695a70aec166820c95a30774567c0e50a5d0fb608c83ed07612b3603f855d8aba2b2e2e785308af317242bc45758b9a15d2564c31f067e01fc2ccc5990b9a14ba2d4c5cb0b512b1e190803f06710cb618e832c958b17342cc47958826108c1c747798006029a3bbc1b9039514ae03180908a4f089425c44d18a0613442124409888e0c3428842f383220bcc0a181aa87cf1404272850e836b06540da437588860f9a1b9c37308120dd21f3c5010602144218dc3e70a56155a09fc13f0ef214543bb413f8a3a14643ca41398272003409f431986360ad418c4525800e149c2924ac3891a0d9a2a5c5cb0a950d261f883489583094c1684abf84960a1a289c5010a25161e2df8586957b2aec07b805513bd0fce19183f29577013455a4ab9864206f402580208b7b17342de47ff8ffe1ff42124ab780960cda2cac5b10b2915962e7855c87e70fcc1a44269808e09a409d45298a5215922d7c5bf0b5d2ad61918346956707440104ab1890e12d2557c1bf03c904b621c812c825704ac010434b86460d2a556c2e5062d14f62e4853c9553064c55445478b7e151a2dcc5c90b712aae21a838e8b5b173c2c9452b8a5616b2554c2e5034d2a9e2ca85b10ac514b621d852c954b06540cc80de954715f42e585d2954307dc1134a9f88c612d20e0c1c103860b4254ec1f704252a6e2b385cd0b210d961b284248ba301a406f454d8ba2153254cc1cf05ce08320dbc0db036d2a5e192832708492a561918071068d2a4e0d381a305d204ea2dac2a10315148e2ad80e58b9a159a071c0e300260392230c5230b6a11822d9c113004115660ca81b68aa716cc2ac452d832602fc17581a6834b14b42a9412d832604b40d24a9183260692547c36307192a3624882cd0849) (q (ReplayFast.packedGroup 6 0x3c00882bb059201243e3826b08da096c26685f50dda118423c84af0fc613bc37e449d893a1f2a217c199032a10ba24ec4130846109c01f839305760b341098331107e12fc2428401033206542a684710396157c2dc857908fe12742908567085e1fca2b3c21d01da09122a6c03f0332065442583710dde087404580dd0fd513ce07387fe866320fc20984230332065c55c8393084e0aec1668213097e011c01e8199032e2ae401181d309e6080c19887ad01ee079c42f821b08fa014c122856703b50cc6101819306e211bc23f86ef0d521bdc2dd821b0b2a0cc409181e7100913ce25f8485007a1e5c27981e70f9d13ce10d847d00a617040ed440189e610043ee44f383fe080c42a44e389c6087410c886c89c7108c20d841308421fb410d87fe887f06640ca80e6884f0aec16682130846065c2098199084e21fc3e8843f108e081427984e3072513ce42382050a9a0dc419b8872887f1f4443f8423032e104c0cc81bd157200841c9887306460dc443b862b06a207bc3d34427887e0aec1668213084e108c0cb8413033213cc10082030f9a06f455c8021072615cc29086388ae7080c19187d70332065c10087cd15721f54209842307261f3c16682c30ae608943e28219093618322b9c05f0906134c3cb802b06a215560cc819501ce2a9410b80e91675154e567807e89e70aec166821309e515360cb81990bf217ec01045218a420dbc1b587d48a431f641b8889489e7065c0cc85fd0bfe0082271c3210bfa0082269c105154910fe15d82cd0426065c0cc87dd087e00840de885503fe17f221fc2bb059a084c213886b0fba06640ca83210646226c45580310906017c269885503fe11dc3bb843f0ab5134e43583231156017c2418321113600c40cc819503de1eec07b835100fe14bc21fc0e515f6076c57c87fa885f041406e4427832e06640df8021084e1f7421781e710a910be190889b08ee00c419188ab03d61eec1a8842e884f104c21183210726109c209842306420e4c10085fb092a1802217c05516b5109e1908427040617ec1b881e71095109e0f387cc880308043e643eb81d22a921c6c505091a109216ec321064a0e320cec2dd013e06721b9c34d06b623ca18ac087021908b61f58424845308b4160822885fb077c14542fb83be2c8c11342f588860c2c24841a3816e068a179c11509a60ec2177c2e5033d0b662198400855f110c227412b811e0ac40c58109031a044c03480d1025502b605880ad00410a7e125826e84c710dc548420785d610dc5b941a58746114a0cfc2fb053e0c52096c30916f5027609682e316da0abc2138433086e0c6418b82c1040e1d4c14882e30e860924361878705b6136c09182630afe15f40d285d3033e142404e849304250abe103812d05c62dcc5888b6d073e2ccc3c8831905b20abc34e42d985c60c5c17782d903ea1b9c21f82f30aaa15343a182db0d8604740c742f385e606ac0a2875885b310bc21886be85672a8c13142a58582083a140c44316f104ce0998a90825b04b4103c2a5063107d62208403089d06b617e8316825b0e7c0968782832310dc585412d8e320e7c1ca877f0e860b64217849b025a1e1c19584db0a1217542d18373013a2aa45b4412d96da1d4c556879105ea1c6424d874305b209241cf84a9072a10cc27182e5034e04b404e869d05260c5c17e82ff0e5e1b9c0fa8191087e050c2c482b30a4216042a98573050206b410c820689c71d0c16c86c316d210cc271840188821002271c4330ea61e4424d842f0f16138c50e8b79080a10545ba84f306312dd61e883d50652046c5bb8372955b1c641cf839508862ab43bf87830d862da43a1849b16ea2de43c34b7586562df45ba837296fb0b6421480a50246067a5bcc40516f12dee06b85cc96f310cc22742ab85560c62556c30115592dde5ba819e880310042274b758b4615425b9c0b5034d15262a6854896e307e42504b6f88c612825b6c29f06312dae0ef8224955310dc5544b698e321e0c05286c28b3310dc0d3434180a60d5c24180810b320d025b3c477166d2d960c0845496c7013c078807a96c305cc01a855d000116ce03485b296bf03f40004b5d8906076a5adcb3701ee2b325acc28d00010f2e035854284d30f2c1344abd81022af40004b5781d22b225aac4430a1d2ca61dc8b2896a7024c0ec80cb0a4b05242924b5184b6071a5a7c47504c201ec5a6c55d03992c7e23b8b1e96970c3c14d433b808a0cea5a4c0f115912d1e04b8510968b109408a83b0963700940278b1a87df012c57343e987de0fa42124125824a07321e7c049079d163e022858e95db11f45764b3f84ba2cfa5a1c369168311dc1964b3f88ea0732572c47715c92cf623d802501f22b222a3c36304ad04962a38124967701fc56781da80fb013c57e859900f92ce62c5839c8a57060c29545c3869a170a066c05901992cde01781ff0eed00d601a856184b6073202ec05d04f20772066c09301da0332205c40b07f10cbe01b8477065e096c294c5970a520732197c3b5065d151e2a38560963f00dc19781cd07662c7a595c0e516122b5400d8b2a8ae3120c02f821b0ae12c26241805f01ca2c240ed454384462aba1e2c30505110f061e283c080b7016c57e821d0a8507ee0fd846c966b08743364b3385fe0c5a598c41507a51d460a18750965f) (ReplayFast.packedGroup 6 0x169459e85b90b83215c2ddc487094516e659e85ad03fa009421181970826066455c838f010622742dbc593065916960ff81fd0846065c2098199109a2ae41c78083115a2bb40f388628b472ad42d14595905607fc55a85950b470154029886303ce21322cac82b004a0334242807e8b27115c564434986b60d222c4c589112e0d6c45a458986ba0d7c44a457f910605e444b457d8f3607a43d58b510abe15e418782468a9b012440644cd901a05cc443447990ce0d6c42f442780a62c54576434996ce2a9c57240cd87b220ac16682bb0586033410683490f7a079c0f687a3044e086c266405b8f9e21b4431805b0fd90d2615d82cd019a08341ec882b0692079c2718427058608ac0de81970332074401081090bb110fe113843e88df009401587d486930aec16680cd041a0f640cc82cd058606541a480e6819b20ac066847907b2003c23780cd10560b34161857d044e08ac0f3827508fe07a42bf85810a9a209c3e581ff061e1bfa2c0c83106a220d22bfc2bb05860c422bec57d05760b0c56e457d887e20ac11fc109046b08fc11c865d046a19da11cc2310472199211fc6590cde08fc333457388f62b222a6c7d3110a220c42480550a4311dc5ad446f870212a2066c3d90f7a1e5c41582cd058611bc3d1822708fa10fc066879888df0f643de81e90f2e20ac0f387a103fe11ba277c52315d913363d582bb05860c4c261830f0e4d11be3d582bb05860c4c261846e87b3003c24383d9094512fe25f835706a2225a25fc89106ba229a23fc029004a1f321ecc47f09ea0f6223fc00f090e106c161840087b320ac007848705760b3410684bf0332065c55c81bd08260b24210819509ee13c41e884cd004211fc13783d9096a062c27584ed02c511fe0cb8193027a18c4309847f0bd513360de801115ad12fe0cc8197157206f415d82c30592108455a84cd0f621eb41a781e70f6e07b427a8a8d0f461eac1438313097e1f02266c1bd05760b0c1648421099a0d441ae88a703ce07b427a8a8d10c622141438313097e22c2266c1bd05760b0c164842111220d5c0f3889703da13d4546885f11060a1c18988a1097f09ec1878614893b0a0c406448581fa03dc3ec447981ee1f2a213c0f101ee1f1202dc09301da016a200c50f09690f660cb8193008e04da1eac381066d0ed602a839182f20202198c22701cd0ca62ae807a801f20ac007883c850701440b3807a801f109c15d82cd0426003c19883910842104c01f803b07a6108c1c9828304060f541b88713076a203c1948ab510150ed61da883a87ab00fc41843b7812603b405343298846104c194834f07261c221c8c00f0f390cc615d82cd0426109c007879d050600fc01d803d04060aec16484f904e613fc23c42838f2e00fc01e803b08020a0c3e387d50826108455a87d709f21f6c1e984c9069e0ed43c042838f8e1f343ea82bb08260b2421087e104e60f64141400f8f960cc42388b370ac60a340078427004606640ca8ab5076e2d6c58d805500a61fd41c88862876f12742388b370ac60a3407b8023076e01541a8835700f60f5428388ba87ab141c44f8049102613fc0b9888e876f0aec10182cd04260b0c1db84ff0626121444243b7915e071415d841305921084453835d11220124139880b07aa09841db86f8895f12bc452835f114d12be1aa83571169127615d82cd0426080c15d841b058613ec27883130a1e132438385190e3d1216264846f861e1c1a198c0f70406109c01182bb059a084c211819708260664198846f1572011c0e981ed072611e424283711106217c404817300a601ec29780e5010a13c4450448583261aa437b841308421214091871309f20f4a242c80909f21c241ae880e88f3104c2118393032610841ec84790dee1aa4389847f89b6048c409447986e2220c44f880904be125437d446f80ee07cc27d850710b1118619683eb8b2601fa198c00f03ce0cc40cc81950723088c0734331872203dc1018077084e008c3f5833101261184298853b07d6029a230c04f004601fc2308b6287d701dc1b4810907450e460f381e910910cc615d82cd0426108c2098391021627241b7866085070ee413086f8801f0b34161800f0456085c21382bb042606640ca82830662008c1f584bf08f21e5c01f803d0faa10043e6846f048a1ddc2b2857688f312fc10182450aee16dc2b2847f039611e4025803f0f4111e63d6803d10950fae21184130fbe1ef4101803f072622741b8808b0cc10a0e16682c3001e089c1158217084e008c23c8401050611c43bb855f0af20fac264824487d70b3416183eb045511e616682c3001e0d260f38226866303a406f42838046108c20d8413084210043e6885701ee12fc12285770af616dc146847f10960124401828300f601541a44283832e06540b2817302ce212440b828302b1003e198800f104d11860b9817902da200c428881700920fcc425835110990d2613a884e801f003c198883f080212fc0e5855f0af2159c0cc819501ce1fa2007c49d05760b341098427066220fc20084130836108c21085a500461f343cb84710eee156c072800f0f9e06e60298aec801f12143e6847100461ddc2b1828d0ab606e4007801103d22abc3e984af0faa0c741a48461099a11b21a4c47908f61f8c3eb834904ea1f6c3e2817916c512be3e987cd0372))) (q (ReplayFast.packedGroup 6 0x17f22fcc1d70bf117f60eb8023001210fc2fe87f50ae21ff22fec05301e201fc29780e5158a2bb456188ac8baf002400180430bad17e60048003008601dc2eb45f3816217ca2fac5f506a20d6c45245f591220d5444a45f387120e8a05ec487094202f4251403588ee00d22ecc5d90c9a047c32945d98246048432545d789fe07ca2eac0091569174e078807e8b8303c43fb45b9900e03c43f245b7871620c22d2c1fd0189168e1c4838b1129167610580c488b7120c22d45958fd62bf442b457d88fa2bb40ed821f0fdd07663fb88210fb2219c2be8025012608640ec457d96361f2a2bdc381156d016e02d885a89a70124269457782e20f84349869904f20d4c433457587122b6a233c21f16061b2222fc197033211942338020824b11d4130812483b3001c29741bb843205b413c8b63159e0762052c65b014a19c2039c197033206fc0398020829311dc01b80cb959a1dda003c1bb0a8203940ed81d90196117c0a480068acf0864335455d8012039a2a6c87b116e2bb4433452189c619b2269c19703262bc2217c21b16262bb2066c3570b3902a60b783e1068100c6001882b0f9603b407b87e900c21e72007c1ef0419000e00181ef001e000c06684cd106220ac00180cd01521f2c1b48031104e07fc5b3855f0a7a0edc26987e886230c4411a40a9819a003c15d82cd000602a401e820d010620ac16187cb107e10bc0f58226885f00f441381ff085e1fa4076821d0a9902a60078003059a065c15d81990a42008423281ef015114ee187861c8a43003c16682bb037a119c05444cd807e0f52066c00303d603321ecc11f10010d26187882c819b1334166882b001e0b0c11280cd1596138a066c82b0a420b0c166822507b20aec1a4820d019a17cc0ff8ab51099033641c882b0a4203ec16182cd044a0f6400181970332033429d454d811619622a1c19703320c8401f80208a430f6455a87d687b320e4001882b059a065c161819907b2133411285210f9e1f1407a82190c1e14ee336808b0041148616182cd099a089421183d905760d241068839000620ac209853b0a860e3c290836d0a9a07fc384454d81f621144a487eb0906024c10c85748a870b0c16682250a76065c0cc803f0c5a008229dc19703320d34290803f0042119c25c84e30c1d148642587f310be07fc10c86f0899b10fc007848705760b341a48485841a128a21fc2cd058610fa1ecc2bb059a0d24106800f0846104c1908465071e12921a4c8390332065c55c842308260e3c0de8003007a008406687cb0332065c0de803d00422ae4418836d069a18aa066c323106902a610684a4800720ac16682c30332065406680030f6a12141ec88b70152089c43380e704360cce085866c8153033400187b5156a229402a80a9105612143ec8197033206fc0f389c903fe07a4443834906660084190889506a21482199c055066601241a888948693221c40684cd06530ca45a8433383fe01fc5ad853108ee159444a8b510a990cc616682bb0b76079c106424589062b22001c245000602a60cb819908fe2ae42374003848a2ad405487d706aa20ac066848500060da40078ac908f62c5c3ef40a9956a000c1b680a90662091444883550efd0cc61b4800f1056131458b889c8153091441580cd00062ad400782cd032e0aec0cc8ab9041a0da40418199032e2ae424284230836104c2108331109e22b40ff80a90e1615dc2578565066a2cdc1e38542866306640cb8ab906aa1c2c0ff85a2848b000c41582cd032e0aec0cc879706da1eb41908ab9041a1e840ff85fd00420124122879a800720ac0668423032e104c0cc800306621e8455c838f09961e0a198c2bb059a071410680030f2e20ac0ff80cd048a1e6c0cb81990e2217f42ff8b190f29091615d82cd038a08343cb882b03fe00bc07d80cd058606640ca811b048a1ef426286630afa0cc4085424585760b340e2820d0b76003a001c00f1056033455a8423059a065c15d841b082610840cc848506660d541ad84af0fae224419c8ab91016083442781ff000602a42dd88ac815306640ca84c50ace091457c87f4800700942bb857b0a76159414680a70152071c001811d00f50cce41580cd090a2ad419987d700aa065c0cc83490f9a2ae423787d509e701fc29885ad0b6d0d2602a800f10560b3415d81c50052083403f85330b160e742dd87de866720ac0668ab5001e108c16682bb0826009427981c506920834199838f1122020c59e889c8667165427982bb059a0714106870906420aec16681c5041a20ac0668485032e06641998021021e175a2a1c475115d0cce15d82cd038a08344158025019a121455a819300920ccc32f86a70e1a042c2a1880b023e048c000855d038d150e0128199032a015459e8b5b00fe115c2988565038e039c2aa8123100a20440ef854289e72ad40078423059a0aec20d8413084213cc106884f0b472cf42e044f38b2a009441580cd090a003c55a8423032e104c0cc8ab9071e168c0f3886300a601fc298852f0a7603941db8aed09e5168e02a8423019a104c0cc819715720e3c2ca802510561214007807f167a14c429d83b709e7079c0de8197033213cc04181d10c560082279c423059a106c1618413084206640ca822709e50e76262839c8b2b165429780e50a6220ac0ff81fd019a12140078ab50b46) (q (ReplayFast.packedGroup 6 0x1a40a4856f051a01f401280270f8d0526576854d06aa218a03ec07d06aa202c141881e80fb12744104073907a008c000801707aa160202dc8ad06a20d5444e83d5116d005e415802300ee20f416682c3064601cc00b8003006201b41128acb09c60ccc191802300e6005c001806d105620f416182cd044a2b2c27180710002106c16483d500b6217c40c886d06ba21a427a84ff0a260a3c437885d04fa142c391405b90560004191802300e6005c018800300e201b441e82c3059a089456583d5063e016c271804d0836108403e814909ee0fe41a2414982920d7444e857f084d052641181bb111101f6018807705760b0c27f831302120d24333405b8fe61fb43fe87e706ba109c0b687f909fe1fc200bc023105620f402d8abb002d016e07480fd01e215d43fb806d1549005e13a883d0646008c03982cd058608945658a950646008c039882b09c60b0c1668225000220f458282c9002e11e42c483f1051e20e41ad881d114209fc3904017800220f45828323004601cc4158077032606641c480c503fa082c0f984ff10620d7443488b9085e130c45c40019056008c41e82cd032e064c1618199002e0f5418f8001064601cc13a82251596138c304872b00420134038805b071215d406280e903fa082c2c9405b85860b3411284e30c0e182c018807f0a6214bc07285410986108c20d841308421f7c43687ff16a6209200bc0170003000441a4017802e008c41e832300e62c1c115805b154a03a40a48831064601cc0cc8197004206f403e8193005601fc29885ad0aaa115c1968369018a07f4293407d80fa217a0a4c0531051016e191802300e6016c029804f0fd9016e1618323004601cc1668225105606640cb822b004206f422f8017107a2c1c25c805a80fb064c0cc884503b201f40a4422b802e20f45838323004601cc41582cd03260b0c0cc804d00e201b42d282251596138c02d820b03da03141b4822b005601fc298852f0b5a03942de832d0a9a115c0ed886d08b2132c258422b903a217c44e888308fa2b4202dc5a50456016c44a854d0056154a115c1930332215c44e8029029201fc0fe8531018a16b45a1405b83260664262805b03fa03141b481d915da2ce42b541d9908a217c01483eb1681016e21788450292217a00bc0011056008c41e8077059a0b0c00180310032016c00b822b00e601b40ec822502162b4c04185208457008c4158001000600c402d8017009a20f403b87d7004a01fc29780e5045601ac4318aed162e22b2115c031059a0b0c3fa810b066222b41158b3483b3008c4158001000600c402d8017009a006403b82cd058601cc038806d066e0894085846f00fe14c40f681d90f9e1f243e281bb0fa5076616482c3050a06540ec885f10321fb418e836d0126176c32b85250ce9076619f81d9103a0a443f3433f91061fc4148c36d0acd076616182c9052209e40dd82850fe60db433a405b809a0064452807300e201b40ec401786d2000c00b8019006220ac011883d00ee0b34161805b00e601b4112810b0cd2138c24384b707ce11b202dc003009a00c4000882b107a1f5c29b802500fe14cc2c5839d115900064158023032e064c02d8025004e0cfc018846f08fe1f1c19c81ed0fb61f4c0bc80010a6a161c1c5813d04b22d2a1c5c33f00b6009401387c708de0ce43ed803108fe07b43e98179000214d42d7883d00460c7c3ec83b308920ffa19fc05b0052209c41e802300b600ac0c98199041616dc062431f805200ac0c9819907aa11bc42583890b39016e02a8023107a064c0cc805b063e0cfc1ea83890aea040c06280e903fa082c03f852f158a16540a487f315fa227219fc31f00b60154415802309e6079c2e085a500fe14bc562859500aa01fc29885ad107a064c0cc8ac9067e11ec0fe80c506d20e2c5a0889c8b8306fc0cb819900d6168e317802089e70b341618195044e16e42798b5701c513ce2dc85a515910c7e02d882b107a121c25084a306d20e241c581fd041613cc41e8389090e12e410b85a304460c7c2d2c0fd0b81168e41e838b07120da402a85a501fa219c2d18b5d15362d022d2c05500fe0524297885f01ca2d72279c0551392212c07e84f28b2720c4293c149104d0c7e02a807f0a6215942c9877680b7000c41e805b066201a403580170032121c2368055006201fc2978ac501ca12e425a821716ba206418f84e510dd0cc624382cd05860cc4293405b80aa00c403f852f158a039441585a500b62b2422b847b0fbe2d6c0f385948b4b00c4001806b0b4916e623d848310d9016e19e805b09c62d722d2c245159211ec4364537802e0064243846d096a0f9e20d82c307cd02f627f820b03e501f61b485a4804720ac0048003008601040228023107a17542fc80bd0be617f40f485ff00aa18342dc817300fa020429b852f158a165203ec89d0fe603c403e45b98012000c0208023102216e42b9460d911a1fc423d8b488a6f00d40b985370ac517fe448880b109a1fd4442847701e22d8219fc5310a5e1594562833f08ae11ec3bb88568bfb20f42ea80bd0be600240118aa501d220d42b9883e8be7002400180450bea0e242f984a8817b002400180bd107917e62fc85d50012000c41e80bd0012000c022885f10c60d44011886d087e11ec5a487ec8bf3002400180450baa17e425f883d017a) (ReplayFast.packedGroup 6 0x139e2828503064611b2271c4e30f7222a41a8889889c7138c3d783571125138e1a7835d0f6513762828503037a0c8423644d5890601642918072898b08043bb445d8a2210921edc44d07d10c06180850e85ff111417f81b4852f080438c427984f20a5c2c1845d01ca0f6a22ec5850b061714072845c897f0b241618284896f00bc0ff83b7096614fc22b8563166d12ce02c83b70a7a15aa258c77900f512be0308090893b00a403f44878906171a22ec4dd08ba017223fc037167d11f628e85150ed911ee4e48a5f08f309844c1446f8a321e4220ac71b09361e121fbc50714510f462838a3885c700541fb42a585c60a921d7c43307a2105422742e180520b820a7c2a1029d003e019800e84ab09541d7445f859a000424982bb0425015e0348b2a800f015c003421f88be087c5164289856a0a221a1c01300120302198c2bf056a09b2126c371124503ee08a81368133026416840f981f60cc2077c24d0596093c1a140eb81f203bc49180eb11bd03be07780f3117903e64a0891501f2230207dc0fb124603dc46f40fb81f603f445e433193c20cc446b421d843a08644eb445f843a086451b421f843e294a02dc0b700b511664d888ef02ce25f20acc5071345037606e81588177074405d43e780160f9a224c00b0012037a06ec01b002a0372223c4d503850ffe158818a829f053c1ff40bf85d602fa21fc25103550ace159843e87eb139c1d683f4887f0b6c28441ab854606aa21ec00b003604ea21cc363084910c61718b1084a7094c143442f83be0c0c55043af875e1362213c01b001a030a211c0390185106e2ad80e5047d10061518286858f0b1c03e431d863a0ab43b442c7858e06aa1ffc25103550fe6259846c87ef002409b422f80de08ba1f8c1ef04e10fae037822882af055c0aa8020865b140c19643e7801203820acc06902b103fe1cd80fe87ab153c2a5817a878b075c0f940bd887a02f20bfc54902fd063e216818e876b10b416a818f823e063a152c2a506250e7623284b48723004400f81368717274c49d821f13cd0d66163820c869300e404843438762109219fc06302bd0cce01d8270817702ec10642158b7e13720d4c447152e11b20a8c151042902fe05f81a885730b1c15c82cd038107ee16382b904d906a621d81a8838307040fd82d0866303e448f432d849e0b4218fc4b908110c7628e878e83f307e42a3413385d204ca0cec43103390c6e274846c8497092c1e2431785d22a4218ac1f7041d0c460198b4e8377014c0dd430780a60e42170c357076908e60298ad0801f11d40074237846e08e2148c0d506290a3e0128abc80b3016457d4283806e2d0211fc05f16b908ae0318b64844f0bac5b94133887204ca105c2ff0b9906de0ca81b68097012c0ea41d98856047c170818e8357077c56f414988860c1c28740bd863606aa044c43d028a06aa03ec30316d50196223830d0a1d016e21d81a6806316b42b28b1e8047018c089818102bd003e13081cc800300043ce8023001e20f4018808700b6000c05e8b05156a019445388a506b22242032c065112e0d4c44a4065869e0d3445a40318046016c04381d8804701f4001883d0a6e00c41618065059a0184112806710ee216c2dc80228063000c03082c300ca0b3411280310a4101f602d883d0332064c06081fd160a02f4007841b05860b2421081eb03e20d1c03e804d0a6e0184031808902920fdc1428877103621c42bb887c80fb003c41e805b017a06641a381f1032e01f401082bb05860c4c41a882b107620e41a483530c3901f600782bb05860c4c41a882b107620e41a483530c35005e23b8037002d003e03e8347001d07660cb81990c5a168a02dc0090072000a00bcb2904c214a2007c0010576106c16182c9001e079c27c81eb03d213d413687a70f7e1e843d5850f06260974187873d0a2a1cfa007c83d08360b0c007848709ea1002007c001059a0b0c113805b002e01f403084e303b2082c0438031059a0aec0078658841700c415d82c303fa021c0f8831083b3005c004807d032606640ec81fd010e03020ecc83d002e0024000805b009a01f405e8b0500c2021c0a4c1d9107a064c0cc80c1041605220ecc4230836104c210886d113a22dc45685c30ffd052627182cd0586089c336814903b201cc2ad80e515da153407a87ec83b3225407a87f28293272407a87ea817b041c2ba407d80021e72039c03708ee1dda00bc003002e00e42eb4017907a000c582800108be12841c4801680b70b341618227059210843d388771102216c2dc8023000610fc01c87ef08be087c30786111519008e43b805f1102065403080630fde15f440d821f0ade1b242cf8089068605143454017887e005c43b887b1102216c43987ef00be0d342d34017887e0b3416182270006065c15d8199002e138c01c831703e20d2430186050041005e3d887b50f7a1eb43d1834d0ae1000641e80230002005c02d882b00ee0aec16181e703d20c4c039806b03c201f40188ad3047d01f6582858080e7000c22f84a1160a0e242fa405b907a008c000801700fa01dc02d85370b7602f4001405b907a008c000801700fa0524415805b043601ca0a4c86306a20d5442f83d510cd01f625f83d5095d01ce41e80230002005c02d82cd0586089c415807700e617d45828339000600c4026866d0216)))) (q (q (ReplayFast.packedGroup 6 0xec018414b82d21a34344814b0d210726029849c81970d5406540c18f1a1cb4256878a817b041c1a440af8076018c0c0809081570044109820f012a2aca042c011015e02aa00fc99911b2059c4b5401d801a1bd200cc3e5140d00461528469010a0064008801d0a02104420c80910626142200ec0c1017a10cc21a8437003e004409b8085003a030c2ee85ed0c7e179414c863881830ab422183850c4502f60428a9703260e3c1b58313072218c429b83d90bc1021623480c1010a10241c283b6810b02f4042840508060ab400f801902b607242ef86270c4a17bc0a2821d072210ec2f4421d855a07242ef80bd010a100c31385ef028a007c00c815b080a11940088321086e081c2d885f7016e187c10f84a7093626f20e4c0bd070a0214060844309ea143205ec2ad0182007c00c83f70c820724201840507f618742f086330c620ea410e85f102b60bc40a280bd134a138428586370537110c286421d855a187406084090535031e063821d07150e3e00c801101210c8e167846a86270c8c190831307ae2a5a05cc0b9071d0e460e4801f0022101c2028136870b1464323436d860a06d21b5c40503910c9627f831885bb279418789f2854b0fdc32084070391087e10f861c818b0db41b58926818311a40608395073a0a9406283250bd9031606282dc864b07241ce80c1064a101c1528323064218bc1cb8405070a0e444b6834d12dd0c9631e8635080a101c2f382a5064219241c8811f074d0a66050811f123103162328493094210d400083e08183121423f839d039200441928321003a11a41528299018203141cf8b2c890b11fc23284a28533119425185010886121421a844d05322842242c46509460c941908a9707260a6441e447f8c8a0e74218851d0c4509364fd824d142111ae162820e87af0c8c19083d688d30fdc32042fd85460bf221dc11f12b5106e27a806482ff063c08f817e87ef147c1db43d78b021e721e8c4fb09fe0f5a1dbc2ad0c450e9e195896c834710ec0d143858c76047c2f143278992247a152c193086e0f8214dc5190c6d0a6614c863d0936180214cc495092e17ea13dc3df134107263178085810a188c18c81f10a7506a618789de834b27ac18789dc810b14ec0f8808481bf10dc2274085810a0c8c06f89ed06420d3c4f540df861e0c8406f834f13b9037e19189de810b0c844fe8541010a0d3450740858a8214ec19080df03de07ac0f889e3010a2964444888b1462298c5118385064e017c2ad895101ca041457681a914c902164f1853b03e207bc06f8085144a1324187829a810b278c29d81f103de037c18780850402132431482a50c0102164f1830f0a820e9c02f81c90a76037c00c8011064229d42788a1d010a09ec2b4856d0aca161c5b38299125e05940d243a793c614ec0f580df146a132418781f105370c6431441c98a7607ac06f81c907a228d20e4c9e30a76037c0e48569053507260f881ef064215941db841b074e11d410083850392097452c43b787ee28921d3ca7508fe298a14dc5410906278c02c805f15da14ec0f8829b1112222c4a88a65020a06a214dc5410906278c02c805f15da14ec0f881ef01be00640088321061e066c1d380910536214c428894b0352289a14dc165076e0a6c2c28565083611d459f81c9006e080453a441b94f20e1454543b784b609744ca818113890e9e082831912aa13243144385840201ca193c20109a90696083809081bf14ec06f81070712069210fc61f0656189206fc3a7070a0da424980010a7600641928321064e00742358425043e106c292839d126207bc0f58a53144e0edc4ab80df088a0e9220dc3a70a76041410f83690a820c840f781eb08d2106a1dbc02f03fe0edc29f85630eee01cc22b84b3146511a64f1892513aa12dc4e5441b92a6253c4ab8917129625345658b67042e106a10fc5410a760c842558469020a07bc0f58229043e254c4a78917129625345b3805f09dd087e255821f0c2111a619283a7070a0c9c249800108d6109423483a488d7119415e82cf058a1212234c9e3124a007400c844501be250c07685dc874f069429d83a703de272a1d3c9e30a761194252810503fa150419089fd128607ac26a89d4834b06941d341a988d6119400c8469003a0e941d180df096a10d40d445418646281a29dc3210a7615041a7835711b5150619188dd0a760c84191835d13f114ee191832113fa281c1a888e085bb10d416e4537832617aa299c1ff09a914a618481b48a4f073c10843e38a9e16a41dd436f86de27fa1f0c50108862a5a028c05107c1032e02a802901950f86014816d010106b617281ac87bf0f7c4ce83e314190f7e1f083df1351131623884c48473120c1aa80fd0471149622183a48a47142c3c8452181ee014c59d45138a0a140425a44f384ee0f7401144e780aa009c0b9808089c70c3c3bd44dd8a0a1282189c8370f3e0d4441942c583ce07b40de84e70a2620bc0f785050a060b1428082cb09ba11b418988650a42138c27a8287116609ec27945218a4221e2189c31306a21404284c6350a2a18da189c509114621d415e82c509ea0c4c271853a8a1314244304513905e07bc0de84dd09ce1414281846d0a261f0c29184f509c5148e3d48521857a0b14189853a8a271e94284c2c50596138413d82870a0213ce30c85150c2d) (q (ReplayFast.packedGroup 6 0x3340f389d88053001419c801713a207b403b81410316286c4fb817900922ad45758337079e2b9c00a89d914420ecc13c8259009614b409a4017802e2834575802c802f005c4ec80050672286c0f489f700520f4a02ec049066d00a623a802905c209745a6404d93520d2c4a34031802e2742016c01713b1009e07081af0131001e56189d8800b25e4003894713d200b4506834711ce009c57589d9000a274455a8071135206ec0f689f6805b27a4003894712f200c450a858f125600b402689d900ba2adc05389d080bb01344ec858f1256024c0768369070228741b5853f0ac6079c0e589d0809b163c4958483000a27442bd8ab7143a0da410184b2806327a401881eb13b200140f789d0806325e44f48007128e03d4473802706aa09144ec805d09fe27dc27380310a62115c2b2804c80bb001c1ca810d11ce27a44bc80cb143501360f481e713ee15844e8403186aa03ca003c979000e01a4030806d00d626a44738a0d13b227a4013804d0152286c5798a210062009c12f823900f62852003c97900ba27440f389d9156a2834088805f14360fbc1e38a2113d207bc0f688e713ee009c003825f00f6285409282b880f7001c2c7892b01ee01ec092c5350b0e2d2a088cab5141a01744e881ef11ce079c4ec897902ea009c1ab8afe80bb25e400b89d913d2017450a858f04ea24ac50680a783fe00cc0f588e701ee01540f489f7000e0ca202ec979002e27644f4803300ba029c50d81eb11ce03f40f489f7000e096c08883c7066a2b9c1b48045125607fc0e3855f0ac614f414684b0822325e44fb825b11ce071451082710622193402a818707e62832053c979002e276402e89e9014e032e1fd807701fa0d7c0ba864f03d20632053c1eb11cd0176074839513d207ac473810f160a2bac50e8a0d08e208040654017800a27a2007cac31419001e0bc817314360ce44bc4005800a2834003834711cd001e0028a0d0052003c501805d06ba286c1f982751352251c00b80f1000e24aa02ec00f140611dc0148053000a2834167892b006e005e0788016801f00a4029800f00ba251c10c804f0a6214bc2b280e5098a076c50e8457160a2cdc495405d800a016613a8a0c801f0014506800f006f09d44a3400f806e286c1af800f142900de0028a0d00520fcc4d481bb006313fc4fb4017800a283423b8017098a01cc50e81fd006201dc0e281d70106287c0dc81f306ba13fc50d403186d20e241c28a14802f014c42088430ab6158c072828d15da013c50f835d06b6286c50a8097068a0fa41ed83870741001e01b821916ce024c003855a801f00145068275068e163c0848ab500120e941a282d915cd00160e28017000a239c1ab8a1b09fe0f12002c0170906017c0028a03006e0d341a78a15143600c40f889f7001e15a4017c565167e13e4510400f83b6016402e8217128e26a403084d10a55001600b848300be00fc5938ae706d20ecc01780e9006228541a98a1b15d20ce451089790066003c2ad855f01ca14f42bc805903ba251c080892b03fe029c002812503e227dc14a84cb048d00be00b803f15ce0ecc0178a1506a6286c29581f115d20ce44d489f7144225e4019811102d20492017cb2706d2120c02f81c5099a163c50e892b040a072c01784b30ab6251c0728aed03b6287c10b80e300ca12ea00bc48300be07140e488e7065e28540188017140613342c78a1d042224ac10281cb0cbe156c07281db04761c3a00bc1c911ce0cf41de801703e227da0e4c48300be00a40e48a1507b224ac16780f70a4211c40dc8217143a2b2c50f41c98052120c02f857101fa287c0e485310a5e159407284c503b6287410b8aca87b300a42c78a0308ee0f642ad8591098a1ddc1418a1d03fa0da425443d98906017c0728aed03b6016450f8217128e12ec081809501c62c240348af487a70f3c510432f899607c41bd40318906041c082892b128e07fc01784b309aa0da45938a02802f00c44bc8017065e288427c8a1a8063120c02f80310ad2166c0ee84f3090d0ef650681f113522a4c4fb41b983922b3c0dc437b93ee27a418c830f0eb9025e04b837b0a210dfe19b8ae706fe0ddc1de842487570034004815e8717065c056845e85330b0414c431386fa0c4a191c2bd064507e624f81f881df0b2407742cf805e2d6a14cc2cf0531086e1d583d2818f031c1c58945043624e2139c27309fa09aa1dbc3b7124e0816102891d0402247a1ebc2ad0c421474321439d85620e721dbc205139a07fc4f24205840a080c4e34285856a0a12046c08d03a207ca061c0c311aa26dc0b989628187030c465816d1305030e0b4816711e9004e009800901850546009800902a10c6e222831a874f101c1c84151888a054406981b284170b9421b859904162a4217fc33f001a14aa105c2ff0696082a180c443060106de22281b6873b023c0c64391886e0aba1c7c4430975052e12d814a870b00ac1ad805308c10dae10180a6869702540208010829313b40a4404f809e174a190c06d06950c6e21a839f08a10c4e244809706cd0ae61aa8b5e802300442d941578022055a0a8c01102a10a9600883f8838300440e0429980220ae210fc01109010876008831a815b0044056412b802204aa109c0111519083e008846c804300440104181956a002419b40f381e62b22018c1130302) (ReplayFast.packedGroup 6 0x4c06a8055005e09441688b170645004e0098427162e013a055cb171539023628a86da80ff140c282802880cb0194039c30b16a9019605582f480a70374039807f0866104c0a4850101fa04b41868af500ca102418f814d088e123c168805305d901ce28e846e80a704b4029840702560e740a982b100e6053409e8aaf011903f6203839d01fa054a039c44500a6101c095839d02a6044c098802f00e500661ef8019000902e621a80b883770e0c19d41b98a2a1d0a0d8c415092e125438941af8a3a146437541ad892e125438041a781e60c720c8c0df0d7104ee08a813a827f0adc14440fd827e064206fc0df01fa067e08e81210d7501b6036810881eb03d43b6419b81ea1c920b7c0d502dd015e178819a806700cc02b419d838607020a8c1510d91066e17c82f70e510646089813c82a7023c1ff412b82a604aa054c0a90e39061e03483ea830729741f28a6082f3079c0b04177951e12d20b7c08703c201d20b1c4f904e1058614c822481cb05a4072415783a60cca079c2ad01e5054637484ad0dcd02861f28004813f028404f86f6829f0f9c25740f38a3e03ca09fc00d0012058a09ac97312b605bc461400b80161572013c459004e25740b788c4825f0adc142412b811e16d2094c1df029e01f415080d501a202340104127824e04bc01040358606077c151803504a5049622484ae82470ba418b8129009a069a06fc6850d2e048c3474097855a0442038c30108860dd42808193086e2aa403880df0792025c11641118d2a147434e405788ea015a07fc147028a1b3207bc0f70d62048435e40f7823a047c3a040f38a361daa074c147028a1b2a039c07301e502ee07482348127024c35981210d89003e05d800f00f903ce0d980230211028e05080a30d550326064868281d303dc07480f281bb037409f407d83ee01f207ec11f0e7103de381823304821c9a07ac4ad0ed503ce1218237047a1bca078c2db05bd03b612e847881931ba4064873081cb05b446140e182c2230c46c817711c1037628f85170a361dea06dc74b0e920cac3a340d98bb21954328811d0ce5034e246809b06cd033e206840a817707dc05d40cd854607ca065c3ad09b102ee17580ba818b08345b88210815b0054004813a81571394025405180a20aac040c0810ecd02a624a84970e29029e2818ac080a30144040c51d0f15014634d805101021d9a04ccb2102b502063608081010b02143c540818f161df433f843101021c5a008c0110499024e08e811f0e8902060ce809f048215442a2807901fd014633f80510ece0b940d680e30dca02040cf815d0ea224da042c5150f190206064872c80a30204028876681071d9c28c878c81031e2428d878a80ff101c157407183222aa421b81930a02110c1ba830107920e4404b807105e6109203dc55900e7034c067802080e3112c21b8b0b1552064c2808375012e0f02035c3630051018614e829e80bf10b408f83e30769016e1f181d880b3111421b8450802f0c0c17d40118022005a02bc261042a0732007c3d7001d01561eb838a80a70f5c0a8405187ae082a027c3d7015501361eb808480970f5c152403787ae087a01ac3d7043900c61eb8542805f0f5c056402d87ae04aa015c3d7042500a61eb820e80430f5c010402782d605d4467402585d2016a00bc0c51241004612680c506dd003e06d80d90042055c21f400783060bfa002c00511ce005c00889d8800b00144fb802903da2742002c01713b2014c0028a0300560094003856f051a167c1838081143605b44d483f3001d00960028a030056005c4ec835106ba283450d83f304ea00944d44007802e27640298005140600ac00385910b2e2b1429c8307010201fc50d816502da03a401689a907e6283424383dd00ad001e0038a0d004e2a544d44027800e283400b89d9000a280c0158275004b27a40dd8946800f00a44e8801713b2014c0028a0300562104421819b047e2b544d4821704ee001c2d08539060e0094040807f143625e40b280e9008e044c1348a2108e62c041d9813b04ca099c013802d928e03c44f4402780d2009c06e4007802e001a014c02d002f001450181eb03ce07a447389d113d227dc015801706a20d745068a1b07e609d44d4894702da2d8c0178530802f00a44bc80051406079c4e8847703d6239c01581e913ee27a40df8031141a0154167892b006e14c42d6856505061314039803506d228740fe8017010615cc50f4037800a280c015804f00a2013201ac0051406079c4e8847713d207ac4738031141a0154167892b005613140398a1d03fa0e242544031800a280c0f588e7005607a44f481e713a200c429885ad0aca0a0c262807306d228740fe8083143e130c1bd4031800a280c0f588e7005627a402780368053001450181eb11ce00ac0f489f713d2079c4e88173006a158c1468b63128e0164012c35109cd005e50a88e701fa27a2002c00511ce005c0f589d8802f0014473801183de00c2002c0291352001454a8a0c800b001400b89d103da27dc4208049005226a40f389d902260ce450d8179037a210c1ab804b128e01a41a580111256026c012828f068214bc1ee80e515aa09dc0b181b107860fba025c01713a200140f389d90672286c1ab81ed13ee05e44f4845b01e22d642b74029800a0ce450d801713a207b44fb8029141a))) (q (q (ReplayFast.packedGroup 6 0x16640d342518b9a069a0fac1f5034d093e16c81a6849b2de40d3409d813a069a103c207034d092657b81a6848f17240d342458882069a121c44b034d090620181a6847f10cc0d3423d8886069a11dc445034d08e61cf81a6846f114c0d3423588a2069a119c44f034d08c622681a6845b10dc0d34227886a069a10fc407034d029e053876a8137122404d421995d609d41144201880a069a0ffc1a7086a2b2c54784b88157069c21a80aa83ab0b1416584ff09f209b20e4c5050596107c015413b884a0f0409d41af84c6069a09ac391034d02360d7808d0db901b60e481350cf5019e55a806700d904ce09981d503fe28fa0f6c1ed11c2281c0df89fc83ab04cc0ff81cb11d5043e274825281172b9c045810e83a706ac469419b932e066c4b4407d828e074c03e416183e6011c0ea405f87520ff402f4135826a0724340410f808a043a078c2e3030903a646c84ff11c1037e18780df034a06fc46b40df835228f2067c1c3037a235c59389dc809f069c10c81ef068e041c082808f03e207ac04b8201080a100c156851315ee20f402784b5153e12ec2468161058e07f415f8599029a09cc16e808301be03a44b2404f855a144c0328b0f0972123402784f50401013e14080cf02920e7c108883d143a2d5415f82b50b3208040a6827301e20b7406f804f12ca0f944c542018402080a10cc1a70a260e7c0f581ef068e041c082883d011e279400d8201876e0864100401b8806112c226818d0036046422e41c9838e07243c1421d917e06fc496421993fe06f45044217824227ea0d1c1a31211048e0918a40842b2a2454381bd14f5080e5228a4d037a2942100ca75144a2a0c4aa84d5146907b60f681cb038627e20ddca4f148e06f452941a3834629ba064c50b019104ce1008a4a824723b40df8a488243237c0df8a04810b236c0e089f8804b0094042404f8e0a1d843b7874d0e760484214804e80e31b640a1874c804b0094038851d0ecd00960388437044e1dcc38e82030e86009409985cb02461e0c254849b13ca08c43998291010e06ec1a2820e840701c43b98437044e1c741698281079205241d38793012e0e7c3ac812108561e0c027c49b009d060650b88e30396070c4ff81811411068e0df81c514f9048e21b812282c713fc0b1413d837e26fa05bc39f034602dc10140e781ce04f201cc03914fe242c0df8a70842729dc53481c311f1083e47189ff037e2822066c497019908361068901121e06f447b420d841a29d40e18a66841b072c0df8a82807300e453581c111f500e60e280388417239450581c3037e28640e88a00814f04d43af4095812a1aac24c80a6835b06b4383849709361e0a08ec11d0d55082615a8abe840703e42298aab00920742100c8ef037e290a0ffc1c3037a23a20fec2b5161907de12d899083db23740de88da83d323f40d5890683c329cc54081bf121900e648281ab121500be01c803d005d076e0ed876483bb0f9446e41db83161d7a0ebc28b01b5043657783210219074e28a86d283a310145734099803a0d0c04c41cf80f223320acc159134d07364a1893f037a24f20bac40f02e903961b080e483970d7407241c9873203920e3c39b01c907161ad80e483870d5c07241c186aa03920dfc35101c906f61a780e483570d340724171880a05c201ac4630069067e21b85c9007616c20cdc01d15c1033e06781a68017002c0738136819f100c27581f501462a540674019803209ea0a6c405089a112c5a240a38882053203cc07901c9027e04f80a2831f037c0b4830f132d0636031833f0b9e056a070c18d01c2025a05ac2e3016906260c480b481370c4c1b3809b0211054650984c313c1037606e80e4818305440a280c081cf006c00a80e6826b0e5c072412d8db605143b940df82ca037a08ec11d023e1be206ec13506e623c41aa8a5481af0ab406b8b2f025a03720c5c32b01c905ce04b833713e203f2072c2ad02e61d6a052c3fd023e0f540c740a38ca6028c358409f813e029205ac0fd012d007e00f80e5016905de4b3895b126a119c4bb4175882e113a0b9c51d0efd04c60e78130820307ac11440ff820203fc3a7417188662cc45bc416b8982132c26389e715622792065c0cb04aa056a0b3c6810a3a059a06fc0df033e1aba079c743023a03ca0b3c5150cf1053658e844e826b295c52e835111e904c6173824f09be09b2095c8e5068e282a05cc39f017104a64d28a1902e227d2080c0ff02861b7a07ec13501fa059c0ba89a081fb23840b588cc80132ad454a80150012062c0c482a9027903d60cd80f50e5103e62078b2481e71d0c09086c681ab041459740cd892a1c4205ac01f119a05cc4ad40ab956205da053c4970d510256356849b0d7d01f60a281470da10156400879d02ce2052027c2930492136c159404b93e6238c0b98974805f0adc1ac4013818e08a4394400f801e004c2178b17005e0cdc05582b703be0c0c20084f5042207bc079801101f2043c229867c805f10bc007802e8027003c2178013005f074458b8210802701f421783a30252025c082800f01560bac15b81f71532077c18182a30356100427a8ae101c1003e009802f001e02d403e8ad900d20bf427a83a305de114c06e402f86060bac0fb8193014e012c217401380fa077c0098209019a02540808422802710bc03e81f70606) (ReplayFast.packedGroup 6 0xc11c8b270002003c00c8013003200041278003001208e4142809b0052023c0f880750402099c0b8848b012e008c254811b04562a64094809d0182066a00cc0190002000c027826715610066001801b00de124c000824f001208e4043808f03de08040b883b704220964054845509e2006200dc4930002003c009c2010085000e0008239000608041ce80e100a60f42001c02d000208e402e820103d900060078239066a00040108003043e023c01680268007000400482390006064c116824704a609dc21e8511002604140f5819f03fa045412e828c80270004016800904ee091c103802104720cd400781090026058427f802680270f2c11181490975000e00080210012004c09c82e30a4e0a9c0018ab50035009e01b8132803700040108239066a003c00d80cd009d006e0008513004208e419a80090212034c00d820d09ea0904049814c80370ab411c8335001e06b406f84c913b5004e04b8001055a008411c8335001e002401680130a4e0a9c00d810901c2012c0698231048613e427a8241035a03bc1378047056a143c13c401b8036050400082a700120084293802d055a08e419a8077009e07bc0d6809502c609c410282d7014602a405281b080370a9c01381ef02c62b8a009c001012e008411c8335001e00240338013004e013c19389dd12d20dc407b40138002025c0338239066a002400d81090026034c0348231048613fc27a80030161019e0008097005a008411c8335001e0024033801b0212034c0348003006e08c412184ff09ea02c61468199012701cc54f401b8002025c0168513004208e419a8009020a013c0f780870422000c00d8205023a25b44b781bd12e5019e000802104720cd400780270992013a013c0fd09fe007a009c133152a009a000c0670472026c0148489055a124c00084dd00120a1401680130462090c27a821f048213fc04b828d029a06641f6810503de01d40f58283049204bc0b18177000a063c04989ed07ca266204dc23916dd004e11c802d013608e40078335005a004c0f581ef020a01dc004809d0256073449489cf13ae14cc500409d8986003a04dc9df019e278a033c239066a003c016804300ce026c52284ff06320b740ed409b80ce003c25e89e680cf003c264800f098600b411c833500122a1c53d8933037e244c082895903d607bc51d85331455010e0dd84c90986085201bc4c90419008611c8b16801f003c11c8b27066a0174100839d00a5003e007804304721e0c0048037005a0084033406f81ae035425d406789fe011e06f82dd034a0dc410e4037801e002401b802183de008201bc02d03d9003e11c8b17001d00861088020805b00240334023847e08ec11c81050366008c0c6800d066e086a007c0090472003c11e840904c6097c24884f709ea00dc15a82c1026a099c0ba825709520a0c54c80c50212038402380e680430edc38c400f801e008408281eb018e1cba010c0090472042413a802d012e087c010402d813a1dac0b28009021209d411c802d03da014e19a805d066e0624070824f0501003e11c8219008601d4007802d87f6080427f833501be27b40d281bf01d1003e03a821901ae08e4016800f00a607b402e817280a708e4010402d8012010c03f80750212034410c806f0006035c04e82390136025c016839d02a60ac4093811302c2014c176822103be09141fa819c813705940f6833500ba0cdc0c4824f003901d6082810080df061c0b74021873a01740f64009820e163c004824504860d140f6401389860082004c58f020e004c116823f046207b455a8a95001202d2021c09d0ed5004e00981750086013612083448087004c0ba8239168e041c04d858f041e0ab427a8263008612f426489e680871e44020c5190ed500860e58213037a09ea009c1f50042163c0838103068a07b402680410162080427f84f507da001423184d700e612d4009806f0086087c065404383ca0942009c1f30452010c009850b034d01062c78107068a07b410f8040809b163c0838345064a07b2020c58f020e0d140f680210842107c0818097049a13fc27c801f0332010408a81370276068426b804d04da079c03a40b18842107c058407384c601cc587419984020904210841f029a0fb400f40b1877e0f32010c233051a000401080b1008620ac41384c9052d0086126828d0332064c0cb8021020e087c04b813700aa01bc16182c9032a090427a840102b90a3621281c9046505564cf81551339050e0a381430d450a260c586cc82ab06ac4cd407b855a059423e82370292106c0ae403b840208da011c22b004600ec182815500f50a1610384a8850712a40f780c485030a8c1d5427b837e24420e5ca850426072c48141f7844e08ca051c4f10145004e06380130a3a1cd2076c0ed03ed09e628e85150ec5080e113819906c906ee0dd84bd0405082e3b8818b0f05069e10581a6804b00940d342778b96069a00dc01b034d02de05b81a683a307440d3419f833e069a0c6c18d034d05360a681a684e72aac0d34269965a069a0bac175034d028e05181a682e305c40d342678502069a07cc0f9034d019603281a680e701cc0d340b98172069a132c3c9034d016602c81a684c70a6c0d3426196aa069a12fc2f5034d05260a481a684bb0e3c0d341b7836e069a12dc31b034d09661d781a684a7)) (q (ReplayFast.packedGroup 6 0xd8c1c98a9f048200040e4821f040210841f683b1029a00541a4801e801f0024005802109ea090c11380230482087c100806504c201cc04b84b905860d8c1c6839303320ec400a80bc8017087c04b80750012089c120800b043e003c025815c802701fc11d8195044e046408b84390055003e0118241068a002c00780dd00120c640a480ab005a0c3c034876a801f00240118241043e018c29580070692007418281eb04e6043c035400b84820d1427a802300ea0144005800f0076060a005c0230016087c03a800909ea00bc0558201004a009c0f5828b03de0904028834509f2004c0198169028e011401b898907ca264a01bc1ab0eaa2634285898e8027008c005821f00ea002427a802f01560804012802703d609041a2831900b2049405f8229002500be03281ff04c5009e0568184804b13d4005821f00ea07ac0f78241068a13e40048023063208040ab816303f60cc425780f104c20894124819305d202ac196802903f2004e05d80110049002e12083450012008c10f820100a603740b68013016e00bc09c804f001600dc3ce8026806f0af40ea400b84820c6400480b7043e080412d810b00160194008402f81ba014c0b68169018623240d588c6804f00240598023016e13e401c8227043e080407d84250a0e0df400c4013804609041a280dd00a605b427a801303ba0142008c07b01050026026802f0022008c0048154804b26bc4d681ab1355003e4db89b5035626ca004c4f509f200bc008821f012e008c18c824104020fec01e8025004e003c01b8051007e01dc023828b0012010c09c81ef06620984041404385aa010c0248169061e25ea024ca2f02fe09fc3ab40478046090402881eb007f03741878046806f08040a281470dc6017c34f81490a321a92007c027004a13d4008821f012e008c1008037008a003c1258138806f0c641208080804f0c641208081043e025c1008145028e00dc00782890dc5003e011821f012e00bc27a803d001e0374009816d061e0f94023806d11fd003e20d821f012e051c01284f9005e0c6410081ef001e03c403683f11392009c0dc8736806f087c04b8145007a004401b823b06d900de10f80970482080401b86e2804b00f4017821f012e09041008059004a0514371803f006f062c01b403f805e0164100821f012e090401281450dc613d40088023009203fc215803e8093008c27a8241004a016410081450dc6051c214803f0d9d011602183e514aa05a44c2404394b605a44c3403f87520fec145813f007e0eec2d5858d03d60374009816d07ca039201fc11b035d00f6017821f012e0c64120803d00b200940a286d6804b0094028403d863209043b3821f012e0044017803d00860c64100803e808713e40118319043e080408d816903220fc406e403f812e051c11d83fb06da036c3a587490d6a0ea4214805a807b087c04b831904020fec01f81450dc61a8408f803c807f087c04b8319048201c40a487750a2a04b201ec1450dc61a8436a83a9085607640c583e2806f03fc0a485190dc10046008802f80020e8a008c21f012e008c120803f00c601d42958007015e0d2401e801d060a091c02184f909ea00dc0f5806d050e2724008802f01da027c48d4011843e025c10080f700222c5c0a880f28087087c0118201008600dc03389ee8087260c4bf81ab130100fe01180430046085a01bc4f509f2058c03081e7041100c61878190804f03b423d40238062090410f8201004e008c01b8055158e007e00f8096806f009c1218031006e0c140da8251039208c4121800104022b9c19a837707ce109401a83ec806f009c12180010482087c1008ae7075606cc0da830907cd009e013823b040200dc19a40278402009c57380450092091a013c21f00ea013410083ef03a2011401f8049089203ac013896f118607044b8407b8222051404640758632003a018c031043e134c10083ef048206540ae82bb059209ac40a8801104e052c416406f8002014440a80a1106900c60ca82010482087c0188055803a2b9a018c21f09a612fc0f1803100aa025a029c053137604f446a405380a607040e289b880d3132c26181a2806701a403789c112c626ec4e489c3099e0ee4019406f80ce06ac4af4069937e2584033c0f3038e036202ec14500f9014e0e988d0809f090c46f83450085012e11d8234808f0004016c02d0245010e04281ab038a237201dc9eb035627b201bc227046900b601681ab038a23aa016c8e9038228fa013c16301b1008e0e4824300920dfa00cc0230032083a011c0230672087c27f804b012d008e50b801911c6070c504401b8eda14743c84019868a09140268233044e0602009c1e103d207140e08a6c801f0064007800100060904086803b09fe006c01180a700260692011c00113f627844f7830f0415006e0018001003213d400284ff001e03e41138269017216ec132801b142627844f7850b09c5003e000803b0116003a010cacb00ca2ac2007c003043e025c120800100f6043427f84f5001e008426580a700262772010c0050002055401d89fb13c227bc090830f04fa07ac0eb400f800203e413480b90b76003c0a8401b8ed600040018241021a004c00c84ff03490066000803b0115004e00181ab035213fc4f6400f8002089c132816a80131a1c0a186b6800708dc000c003068e) (ReplayFast.packedGroup 4 0xc00083a300090006003800103ed001e156823d0036145402040038002000a002c237000313fc000800f04820d140118005141628040df88e4800b13d4003800f04c60c6407a851d0029000600280070016000410f814f04920014003800900160004120821f029e004c0c640058632087c088800b09ea003c1318007000a0004006821f06320024005800f09ea098c00382410002014410083fb017607e42968167011a004403c8057011200a42ab81310a9605f4018817a801b038c49d80c913cd001e10f800b0002003c0038243048213e427a8255006a0034294801704c60c640288001012e059c02e81ce802f07ac0928228801b05740db815e800f13d400782630482002400583450632000410f800d003a0de400f80070032025c0b3807911ca12f400a4007802e001a00fc4f90016002410f8241063213d41a2800f001a00741bc8263048614a40088158802b148c002400d8482002c0e48001043e080420e842107da0ec40a6800d002a024400f401d8392090c0008227051a080c0ca82c3032e0b3403785d1045e056a007c2410012002c1a284f50392090c00082270046087c010800f09762a7c25a8363072600741468203032a0b0c0c982bb00de17440bc83150131007600482270046002c010800f096a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16480 : (runProg 6 (evenMask 217) (s16480,get4 s16480 0) p16480).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h16 h39 h62 h64 h80 h84 h88 h100 h103 h116 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u115 := (R u124 (R u116 (R u84 Z2663 84) 116) 124)
  have u114 := (R u124 (R u116 (R u84 Z2669 84) 116) 124)
  have u120 := (R u124 (R u116 (R u84 Z2672 84) 116) 124)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s16480 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z6174 u16 16) u80 80),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1108,(R (R Z7449 u16 16) u80 80),Z1108,Z1108⟩,Z2269,(R Z4356 u120 120)⟩,⟨⟨(R Z165 u20 20),(R Z6478 u88 88),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1381,Z7774,Z1381,Z1381⟩,(R u49 Z2590 49),(R (R (R Z4879 u39 39) u103 103) u120 120)⟩,⟨⟨Z380,Z6851,Z380,Z380⟩,(R u93 Z1583 93),(R u109 (R u93 Z3147 93) 109),Z5455⟩,⟨⟨Z593,Z7239,Z593,Z593⟩,Z1962,Z3575,(R (R Z5770 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6262,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1191,(R (R Z7486 u16 16) u80 80),Z1191,Z1191⟩,(R u109 Z2324 109),(R (R Z4522 u39 39) u103 103)⟩,⟨⟨Z262,Z6562,Z262,Z262⟩,(R u84 Z1447 84),(R (R (R Z2781 u114 114) u120 120) u126 126),Z5062⟩,⟨⟨Z475,(R (R Z6936 u16 16) u80 80),Z475,Z475⟩,(R u113 (R u65 Z1695 65) 113),Z3317,(R (R Z5524 u39 39) u103 103)⟩,⟨⟨Z714,(R (R Z7300 u16 16) u80 80),Z714,Z714⟩,(R (R (R Z2077 u100 100) u103 103) u120 120),Z3651,Z5974⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6342 u16 16) u80 80),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1217,(R Z7644 u88 88),Z1217,Z1217⟩,(R u109 Z2409 109),(R (R Z4632 u39 39) u103 103)⟩,⟨⟨Z294,(R (R Z6733 u16 16) u80 80),Z294,Z294⟩,(R u93 Z1490 93),(R u64 Z2848 64),(R (R Z5166 u39 39) u103 103)⟩,⟨⟨Z512,(R (R Z7074 u16 16) u80 80),Z512,Z512⟩,Z1789,Z3382,Z5618⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z7374,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2166,Z3825,Z6022⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6412,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1327,Z7710,Z1327,Z1327⟩,(R u49 Z2505 49),Z4804⟩,⟨⟨(R Z349 u103 103),(R (R Z6786 u16 16) u80 80),(R Z349 u103 103),(R Z349 u103 103)⟩,(R u62 (R u29 Z1510 29) 62),Z2999,Z5284⟩,⟨⟨Z563,Z7179,Z563,Z563⟩,(R Z1842 u52 52),Z3493,Z5719⟩,⟨⟨(R u84 Z968 84),(R (R (R Z7426 u16 16) u80 80) u88 88),(R u84 Z968 84),(R u84 Z968 84)⟩,Z2198,(R Z4084 u100 100),Z6090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6194,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1138,(R (R Z7456 u16 16) u80 80),Z1138,Z1138⟩,(R u45 Z2299 45),(R Z4382 u100 100)⟩,⟨⟨(R u84 Z175 84),Z6506,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1409,Z7823,Z1409,Z1409⟩,(R u113 Z2713 113),Z4924⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z6859,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,(R u93 Z1593 93),(R u62 (R Z3183 u61 61) 62),(R Z5464 u100 100)⟩,⟨⟨(R Z613 u80 80),Z7257,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1966,Z3593,(R (R Z5823 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z6298 u16 16) u80 80),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1197 u88 88),Z7549,(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u45 Z2334 45),(R Z4540 u120 120)⟩,⟨⟨Z273,Z6576,Z273,Z273⟩,(R u124 Z1455 124),(R (R (R Z2786 u114 114) u120 120) u126 126),Z5093⟩,⟨⟨Z491,(R (R Z6942 u16 16) u80 80),Z491,Z491⟩,Z1712,Z3328,Z5541⟩,⟨⟨Z722,(R (R Z7305 u16 16) u80 80),Z722,Z722⟩,(R u45 Z2084 45),Z3710,(R Z5984 u88 88)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6358,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1255 29),(R Z7652 u88 88),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u64 Z2452 64),(R Z4660 u120 120)⟩,⟨⟨Z308,Z6755,Z308,Z308⟩,(R u93 Z1494 93),(R u64 Z2855 64),(R (R Z5227 u39 39) u103 103)⟩,⟨⟨Z524,Z7082,Z524,Z524⟩,(R (R Z1815 u100 100) u115 115),Z3433,Z5654⟩,⟨⟨(R Z905 u20 20),(R (R Z7403 u16 16) u80 80),(R Z905 u20 20),(R Z905 u20 20)⟩,Z2177,Z3854,Z6038⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6422,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1353,Z7737,Z1353,Z1353⟩,(R u113 Z2518 113),(R Z4816 u100 100)⟩,⟨⟨Z353,(R Z6819 u88 88),Z353,Z353⟩,(R u93 Z1532 93),(R u124 Z3029 124),(R (R Z5291 u39 39) u103 103)⟩,⟨⟨Z568,(R (R (R Z7190 u16 16) u80 80) u88 88),Z568,Z568⟩,Z1924,Z3500,(R (R Z5727 u39 39) u103 103)⟩,⟨⟨(R u116 (R u84 Z1024 84) 116),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u116 (R u84 Z1024 84) 116),(R u116 (R u84 Z1024 84) 116)⟩,Z2217,Z4148,(R (R Z6110 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6218,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1144 u88 88),(R (R Z7463 u16 16) u80 80),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u109 Z2316 109),(R (R Z4392 u39 39) u103 103)⟩,⟨⟨(R Z189 u100 100),Z6534,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1413,Z2731,Z4985⟩,⟨⟨(R u1 Z408 1),Z6865,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1653 u80 80) u88 88),(R Z3261 u128 128),(R (R Z5473 u39 39) u103 103)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z7269,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z1974,Z3632,(R (R (R Z5834 u39 39) u103 103) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z6310 u16 16) u80 80),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1203,Z7581,Z1203,Z1203⟩,(R u62 (R u45 Z2339 45) 62),(R Z4564 u100 100)⟩,⟨⟨Z285,Z6594,Z285,Z285⟩,(R u124 (R u84 Z1459 84) 124),(R Z2810 u39 39),Z5118⟩,⟨⟨Z500,Z7018,Z500,Z500⟩,Z1737,Z3352,(R (R Z5565 u39 39) u103 103)⟩,⟨⟨Z768,(R Z7336 u88 88),Z768,Z768⟩,Z2133,Z3756,Z5994⟩⟩,⟨⟨⟨(R u1 Z90 1),Z6374,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1292 93),(R Z7668 u88 88),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R (R Z2485 u80 80) u128 128),Z4744⟩,⟨⟨Z329,Z6769,Z329,Z329⟩,(R u93 Z1499 93),(R u113 Z2927 113),(R Z5254 u120 120)⟩,⟨⟨Z543,Z7121,Z543,Z543⟩,Z1822,Z3455,(R (R Z5681 u39 39) u103 103)⟩,⟨⟨(R u84 Z921 84),(R (R Z7409 u16 16) u80 80),(R u84 Z921 84),(R u84 Z921 84)⟩,Z2183,Z3875,(R Z6054 u88 88)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6450 u88 88),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1357,Z7745,Z1357,Z1357⟩,(R u49 Z2529 49),Z4829⟩,⟨⟨Z359,Z6829,Z359,Z359⟩,(R u29 Z1556 29),(R u124 (R u116 Z3080 116) 124),(R (R Z5423 u39 39) u103 103)⟩,⟨⟨Z575,(R (R Z7194 u16 16) u80 80),Z575,Z575⟩,Z1943,Z3506,(R Z5734 u120 120)⟩,⟨⟨(R u116 (R u84 Z1035 84) 116),(R (R Z7437 u16 16) u80 80),(R u116 (R u84 Z1035 84) 116),(R u116 (R u84 Z1035 84) 116)⟩,Z2223,(R Z4216 u100 100),Z6126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6242,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1154,(R (R Z7470 u16 16) u80 80),Z1154,Z1154⟩,(R u109 Z2320 109),Z4512⟩,⟨⟨(R u65 Z232 65),Z6544,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1438 u20 20) u60 60),Z2750,(R Z5015 u100 100)⟩,⟨⟨(R u65 Z447 65),(R (R Z6902 u16 16) u80 80),(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R (R Z1657 u80 80) u88 88) u128 128),(R u64 (R u62 Z3268 62) 64),(R (R (R Z5484 u39 39) u103 103) u120 120)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z7296 u16 16) u80 80),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z2043,Z3642,Z5958⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z6318 u16 16) u80 80),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1210,Z7615,Z1210,Z1210⟩,(R u109 Z2362 109),(R (R Z4592 u39 39) u103 103)⟩,⟨⟨Z289,Z6638,Z289,Z289⟩,(R u93 Z1486 93),(R (R (R Z2836 u103 103) u115 115) u120 120),(R (R Z5140 u39 39) u103 103)⟩,⟨⟨Z508,(R (R Z7069 u16 16) u80 80),Z508,Z508⟩,(R (R Z1762 u100 100) u114 114),Z3359,Z5601⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z7353,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2156,Z3813,Z6004⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6390,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1307,Z7690,Z1307,Z1307⟩,(R u49 Z2491 49),Z4799⟩,⟨⟨Z340,(R (R Z6782 u16 16) u80 80),Z340,Z340⟩,(R u29 Z1505 29),Z2942,Z5262⟩,⟨⟨Z559,Z7163,Z559,Z559⟩,Z1829,Z3465,(R Z5694 u120 120)⟩,⟨⟨(R Z957 u20 20),(R (R Z7421 u16 16) u80 80),(R Z957 u20 20),(R Z957 u20 20)⟩,Z2187,Z3996,Z6070⟩⟩,⟨⟨⟨Z159,(R Z6460 u88 88),Z159,Z159⟩,⟨Z1368,Z7751,Z1368,Z1368⟩,(R u49 Z2586 49),Z4858⟩,⟨⟨Z366,Z6844,Z366,Z366⟩,(R u29 Z1569 29),(R u124 (R u116 Z3092 116) 124),Z5436⟩,⟨⟨Z585,(R (R Z7200 u16 16) u80 80),Z585,Z585⟩,Z1953,Z3547,Z5746⟩,⟨⟨(R u93 Z1077 93),(R (R Z7444 u16 16) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2238,Z4334,Z6142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z6178,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1111,(R (R Z7451 u16 16) u80 80),Z1111,Z1111⟩,(R u124 Z2274 124),Z4378⟩,⟨⟨(R Z166 u20 20),Z6494,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1394,Z7777,Z1394,Z1394⟩,(R u49 Z2591 49),(R (R Z4882 u39 39) u103 103)⟩,⟨⟨Z383,Z6852,Z383,Z383⟩,(R u93 Z1590 93),(R u109 (R u93 Z3150 93) 109),(R (R Z5456 u39 39) u103 103)⟩,⟨⟨Z600,Z7240,Z600,Z600⟩,Z1963,Z3581,(R (R (R Z5792 u39 39) u103 103) u120 120)⟩⟩,⟨⟨⟨Z35,Z6266,Z35,Z35⟩,⟨Z1193,Z7515,Z1193,Z1193⟩,(R u109 Z2326 109),(R (R Z4524 u39 39) u103 103)⟩,⟨⟨Z263,Z6564,Z263,Z263⟩,(R u124 (R u84 Z1448 84) 124),(R (R (R Z2782 u114 114) u120 120) u126 126),Z5067⟩,⟨⟨Z478,(R (R Z6938 u16 16) u80 80),Z478,Z478⟩,(R u113 (R u65 Z1701 65) 113),Z3318,Z5531⟩,⟨⟨(R Z719 u80 80),(R (R Z7302 u16 16) u80 80),(R Z719 u80 80),(R Z719 u80 80)⟩,(R (R (R Z2079 u100 100) u103 103) u120 120),Z3656,Z5978⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6344 u16 16) u80 80),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1221,(R Z7645 u88 88),Z1221,Z1221⟩,(R u109 Z2411 109),(R (R (R Z4634 u39 39) u103 103) u120 120)⟩,⟨⟨Z295,(R (R Z6749 u16 16) u80 80),Z295,Z295⟩,(R u93 Z1491 93),(R u64 Z2849 64),(R (R (R Z5168 u39 39) u103 103) u120 120)⟩,⟨⟨Z518,(R (R Z7075 u16 16) u80 80),Z518,Z518⟩,(R Z1791 u39 39),Z3385,(R (R (R Z5628 u39 39) u103 103) u120 120)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z7375,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2171,Z3830,Z6024⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6414,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1330,Z7713,Z1330,Z1330⟩,(R u113 Z2515 113),(R (R Z4805 u39 39) u103 103)⟩,⟨⟨(R Z350 u103 103),(R (R Z6788 u16 16) u80 80),(R Z350 u103 103),(R Z350 u103 103)⟩,(R u93 Z1528 93),Z3018,(R (R Z5285 u39 39) u103 103)⟩,⟨⟨Z564,Z7180,Z564,Z564⟩,(R u109 Z1905 109),Z3495,Z5724⟩,⟨⟨(R u84 Z970 84),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u84 Z970 84),(R u84 Z970 84)⟩,Z2199,Z4088,Z6094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6198,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1140,(R (R Z7457 u16 16) u80 80),Z1140,Z1140⟩,(R u109 Z2313 109),(R Z4383 u100 100)⟩,⟨⟨(R u84 Z179 84),Z6508,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1410,Z7824,Z1410,Z1410⟩,(R u113 Z2714 113),(R (R Z4971 u39 39) u103 103)⟩,⟨⟨(R Z402 u88 88),Z6860,(R Z402 u88 88),(R Z402 u88 88)⟩,(R u93 Z1594 93),(R u64 Z3216 64),(R (R (R Z5465 u39 39) u100 100) u103 103)⟩,⟨⟨(R Z616 u80 80),Z7260,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1969,Z3594,(R (R (R Z5824 u39 39) u103 103) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1198 u88 88),Z7557,(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u62 (R u45 Z2335 45) 62),(R Z4556 u100 100)⟩,⟨⟨Z275,Z6582,Z275,Z275⟩,(R u84 Z1456 84),Z2787,(R (R Z5094 u39 39) u103 103)⟩,⟨⟨Z496,(R (R Z6944 u16 16) u80 80),Z496,Z496⟩,Z1723,Z3333,(R (R Z5547 u100 100) u120 120)⟩,⟨⟨(R Z747 u16 16),(R Z7333 u88 88),(R Z747 u16 16),(R Z747 u16 16)⟩,(R u109 Z2116 109),Z3712,Z5986⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6362,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1281 93),(R Z7653 u88 88),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2466,Z4733⟩,⟨⟨Z321,Z6756,Z321,Z321⟩,(R u93 Z1495 93),(R u64 Z2860 64),Z5247⟩,⟨⟨Z531,Z7088,Z531,Z531⟩,(R (R Z1817 u103 103) u115 115),Z3434,Z5656⟩,⟨⟨(R Z906 u20 20),(R (R Z7404 u16 16) u80 80),(R Z906 u20 20),(R Z906 u20 20)⟩,Z2178,Z3861,(R (R Z6042 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6430,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1354,Z7738,Z1354,Z1354⟩,(R u113 Z2520 113),Z4817⟩,⟨⟨Z354,(R Z6820 u88 88),Z354,Z354⟩,(R u93 Z1534 93),(R u124 Z3031 124),(R Z5309 u120 120)⟩,⟨⟨Z569,(R (R Z7191 u16 16) u80 80),Z569,Z569⟩,Z1936,Z3501,(R (R (R Z5728 u39 39) u103 103) u120 120)⟩,⟨⟨(R u116 (R u84 Z1025 84) 116),(R (R Z7434 u16 16) u80 80),(R u116 (R u84 Z1025 84) 116),(R u116 (R u84 Z1025 84) 116)⟩,Z2218,(R Z4152 u100 100),Z6114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6222,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1145 u88 88),(R (R Z7464 u16 16) u80 80),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u109 Z2317 109),(R Z4432 u100 100)⟩,⟨⟨(R u1 Z195 1),Z6536,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1416,Z2734,Z4996⟩,⟨⟨(R u65 Z434 65),Z6874,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1654 u88 88) u128 128),Z3263,Z5474⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z7270,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,Z1975,Z3633,(R Z5839 u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z6312 u16 16) u80 80),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1204,Z7590,Z1204,Z1204⟩,(R u109 Z2356 109),(R Z4568 u100 100)⟩,⟨⟨Z286,Z6596,Z286,Z286⟩,(R (R u29 Z1483 29) u61 61),Z2828,Z5121⟩,⟨⟨Z504,Z7027,Z504,Z504⟩,Z1756,Z3353,(R Z5573 u120 120)⟩,⟨⟨(R Z772 u80 80),Z7343,(R Z772 u80 80),(R Z772 u80 80)⟩,Z2136,Z3763,Z5996⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6376,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1293 93),(R Z7669 u88 88),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R (R Z2486 u80 80) u128 128),Z4755⟩,⟨⟨Z331,Z6770,Z331,Z331⟩,(R u29 Z1502 29),(R u113 Z2933 113),Z5257⟩,⟨⟨Z544,Z7130,Z544,Z544⟩,Z1823,Z3456,(R (R (R Z5683 u39 39) u103 103) u120 120)⟩,⟨⟨(R u84 Z923 84),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u84 Z923 84),(R u84 Z923 84)⟩,Z2184,Z3876,Z6058⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6454 u88 88),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1358,Z7746,Z1358,Z1358⟩,(R u49 Z2530 49),Z4831⟩,⟨⟨Z360,Z6830,Z360,Z360⟩,(R u29 Z1565 29),(R u124 Z3082 124),(R Z5427 u120 120)⟩,⟨⟨Z579,(R (R Z7195 u16 16) u80 80),Z579,Z579⟩,Z1947,Z3531,(R Z5739 u120 120)⟩,⟨⟨(R (R u84 Z1036 84) u88 88),(R (R Z7439 u16 16) u80 80),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,Z2224,Z4314,Z6130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6246 u88 88),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1155,(R (R Z7472 u16 16) u80 80),Z1155,Z1155⟩,(R u109 Z2321 109),(R Z4514 u100 100)⟩,⟨⟨(R u65 Z233 65),Z6550,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1439 u20 20) u60 60),(R u62 Z2754 62),(R (R Z5030 u39 39) u103 103)⟩,⟨⟨Z459,Z6909,Z459,Z459⟩,(R (R (R Z1658 u80 80) u88 88) u128 128),(R u64 (R u62 Z3278 62) 64),(R Z5490 u120 120)⟩,⟨⟨(R Z694 u16 16),(R (R Z7297 u16 16) u80 80),(R Z694 u16 16),(R Z694 u16 16)⟩,Z2049,Z3644,Z5962⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z6322 u16 16) u80 80),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1211,Z7623,Z1211,Z1211⟩,(R u109 Z2364 109),Z4596⟩,⟨⟨Z290,Z6642,Z290,Z290⟩,(R u93 Z1487 93),(R (R (R Z2838 u103 103) u115 115) u120 120),Z5141⟩,⟨⟨Z509,(R (R (R Z7070 u16 16) u80 80) u88 88),Z509,Z509⟩,(R Z1763 u114 114),Z3373,Z5602⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z7354,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2158,Z3816,Z6010⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6402 u88 88),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1321,Z7695,Z1321,Z1321⟩,(R u49 Z2494 49),Z4800⟩,⟨⟨Z343,(R (R Z6783 u16 16) u80 80),Z343,Z343⟩,(R u62 (R u29 Z1507 29) 62),(R u62 Z2965 62),(R Z5264 u120 120)⟩,⟨⟨Z560,(R (R Z7173 u16 16) u80 80),Z560,Z560⟩,Z1831,Z3488,(R (R (R Z5709 u39 39) u100 100) u103 103)⟩,⟨⟨(R Z959 u20 20),(R (R (R Z7423 u16 16) u80 80) u88 88),(R Z959 u20 20),(R Z959 u20 20)⟩,Z2188,Z4013,Z6074⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z6462 u88 88),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1369,Z7759,Z1369,Z1369⟩,(R u49 Z2587 49),(R (R Z4868 u39 39) u103 103)⟩,⟨⟨Z369,Z6845,Z369,Z369⟩,(R u93 Z1580 93),(R u124 (R u116 Z3093 116) 124),(R Z5439 u120 120)⟩,⟨⟨(R Z587 u16 16),(R Z7228 u88 88),(R Z587 u16 16),(R Z587 u16 16)⟩,Z1954,Z3550,(R Z5749 u120 120)⟩,⟨⟨(R u93 Z1083 93),(R (R Z7445 u16 16) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2242,Z4336,Z6150⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z6182,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1114,(R (R Z7453 u16 16) u80 80),Z1114,Z1114⟩,(R u124 Z2280 124),Z4380⟩,⟨⟨(R Z167 u20 20),Z6498,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1407,Z7778,Z1407,Z1407⟩,(R u49 Z2682 49),Z4910⟩,⟨⟨Z386,Z6853,Z386,Z386⟩,(R u93 Z1591 93),(R u109 (R u93 Z3151 93) 109),Z5458⟩,⟨⟨Z606,Z7248,Z606,Z606⟩,Z1964,Z3582,(R Z5798 u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6278,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1195 u88 88),Z7547,(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u109 Z2328 109),Z4528⟩,⟨⟨Z267,Z6570,Z267,Z267⟩,(R u124 Z1452 124),(R (R Z2783 u114 114) u120 120),Z5072⟩,⟨⟨Z483,(R (R Z6939 u16 16) u80 80),Z483,Z483⟩,(R u113 (R u65 Z1704 65) 113),Z3319,(R (R Z5534 u39 39) u103 103)⟩,⟨⟨(R Z720 u80 80),(R (R Z7303 u16 16) u80 80),(R Z720 u80 80),(R Z720 u80 80)⟩,(R (R (R Z2081 u100 100) u103 103) u120 120),Z3675,Z5980⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6350,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1224 u20 20),(R Z7647 u88 88),(R Z1224 u20 20),(R Z1224 u20 20)⟩,(R u109 Z2412 109),(R (R (R Z4636 u39 39) u103 103) u120 120)⟩,⟨⟨Z298,(R Z6752 u88 88),Z298,Z298⟩,(R u93 Z1492 93),Z2850,Z5172⟩,⟨⟨Z519,(R (R Z7078 u16 16) u80 80),Z519,Z519⟩,(R (R (R Z1812 u100 100) u103 103) u115 115),Z3395,Z5632⟩,⟨⟨Z883,Z7380,Z883,Z883⟩,Z2175,Z3843,Z6030⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6416,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1341,Z7714,Z1341,Z1341⟩,(R u113 Z2516 113),(R Z4809 u120 120)⟩,⟨⟨(R Z351 u103 103),(R (R Z6789 u16 16) u80 80),(R Z351 u103 103),(R Z351 u103 103)⟩,(R u93 Z1529 93),(R u124 Z3026 124),(R (R Z5286 u39 39) u103 103)⟩,⟨⟨Z565,Z7183,Z565,Z565⟩,(R u109 Z1906 109),Z3496,(R (R Z5725 u39 39) u103 103)⟩,⟨⟨(R Z988 u115 115),(R (R (R Z7429 u16 16) u80 80) u88 88),(R Z988 u115 115),(R Z988 u115 115)⟩,Z2209,(R (R Z4092 u39 39) u103 103),Z6102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6202,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1142 u88 88),(R (R Z7459 u16 16) u80 80),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u109 Z2314 109),Z4388⟩,⟨⟨(R u84 Z181 84),Z6518,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1411,(R u113 Z2719 113),Z4979⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z6861,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,(R u93 Z1595 93),(R Z3258 u128 128),(R Z5466 u100 100)⟩,⟨⟨(R Z617 u80 80),Z7261,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1971,Z3595,(R (R Z5827 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z6306 u16 16) u80 80),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1199 u88 88),(R Z7571 u88 88),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u45 Z2336 45),(R (R (R Z4558 u39 39) u100 100) u103 103)⟩,⟨⟨Z276,Z6586,Z276,Z276⟩,(R u124 (R u84 Z1457 84) 124),Z2796,(R Z5098 u120 120)⟩,⟨⟨Z498,Z6983,Z498,Z498⟩,Z1735,Z3337,(R (R Z5560 u39 39) u103 103)⟩,⟨⟨Z750,(R Z7334 u88 88),Z750,Z750⟩,(R u109 Z2121 109),Z3719,Z5990⟩⟩,⟨⟨⟨Z88,Z6366,Z88,Z88⟩,⟨(R u93 Z1286 93),(R Z7655 u88 88),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2472,Z4738⟩,⟨⟨(R Z323 u39 39),(R (R Z6764 u16 16) u80 80),(R Z323 u39 39),(R Z323 u39 39)⟩,(R u93 Z1496 93),Z2893,Z5249⟩,⟨⟨Z539,Z7100,Z539,Z539⟩,Z1819,Z3452,Z5657⟩,⟨⟨(R Z907 u20 20),(R (R Z7406 u16 16) u80 80),(R Z907 u20 20),(R Z907 u20 20)⟩,Z2180,Z3866,Z6046⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6434,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1355,Z7739,Z1355,Z1355⟩,(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R Z4818 u39 39) u103 103)⟩,⟨⟨Z356,(R Z6821 u88 88),Z356,Z356⟩,(R Z1552 u126 126),(R u124 Z3032 124),Z5418⟩,⟨⟨Z573,(R (R Z7192 u16 16) u80 80),Z573,Z573⟩,Z1937,Z3503,(R (R Z5731 u39 39) u103 103)⟩,⟨⟨(R u116 (R u84 Z1030 84) 116),(R (R Z7435 u16 16) u80 80),(R u116 (R u84 Z1030 84) 116),(R u116 (R u84 Z1030 84) 116)⟩,Z2219,(R (R Z4160 u39 39) u103 103),Z6118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6234 u16 16) u80 80),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1147 u88 88),(R (R Z7466 u16 16) u80 80),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u109 Z2318 109),Z4472⟩,⟨⟨(R u65 Z221 65),Z6538,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1419,(R u62 Z2748 62),(R (R Z5004 u39 39) u103 103)⟩,⟨⟨(R u65 Z441 65),(R (R Z6886 u16 16) u80 80),(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1655 u80 80) u128 128),(R u64 (R u62 Z3266 62) 64),Z5475⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z7275,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z2030,Z3639,(R Z5865 u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z6314 u16 16) u80 80),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1205,Z7613,Z1205,Z1205⟩,(R u109 Z2357 109),(R (R Z4576 u100 100) u120 120)⟩,⟨⟨Z287,Z6602,Z287,Z287⟩,(R u93 Z1484 93),(R (R (R Z2834 u103 103) u115 115) u120 120),Z5127⟩,⟨⟨Z506,(R (R Z7038 u16 16) u80 80),Z506,Z506⟩,(R (R Z1759 u100 100) u114 114),Z3355,(R Z5583 u120 120)⟩,⟨⟨(R Z773 u80 80),Z7344,(R Z773 u80 80),(R Z773 u80 80)⟩,Z2151,Z3765,Z5998⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6382,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1299 93),Z7688,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R (R Z2487 u80 80) u128 128),Z4761⟩,⟨⟨Z332,Z6771,Z332,Z332⟩,(R u29 Z1503 29),(R u113 Z2934 113),Z5259⟩,⟨⟨Z550,Z7153,Z550,Z550⟩,Z1825,Z3462,(R (R Z5686 u39 39) u103 103)⟩,⟨⟨(R Z934 u114 114),(R (R Z7416 u16 16) u80 80),(R Z934 u114 114),(R Z934 u114 114)⟩,Z2185,Z3877,Z6062⟩⟩,⟨⟨⟨Z139,(R Z6456 u88 88),Z139,Z139⟩,⟨Z1359,Z7749,Z1359,Z1359⟩,(R u49 Z2531 49),Z4840⟩,⟨⟨Z363,Z6831,Z363,Z363⟩,(R u29 Z1566 29),(R u124 (R u116 Z3086 116) 124),Z5432⟩,⟨⟨Z580,(R (R Z7197 u16 16) u80 80),Z580,Z580⟩,Z1950,Z3545,Z5742⟩,⟨⟨(R u29 Z1044 29),(R (R Z7440 u16 16) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2236,Z4319,Z6134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6254,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1158,(R (R Z7481 u16 16) u80 80),Z1158,Z1158⟩,(R u109 Z2322 109),(R Z4516 u100 100)⟩,⟨⟨Z247,Z6554,Z247,Z247⟩,(R u124 Z1443 124),Z2757,(R (R (R Z5032 u39 39) u103 103) u120 120)⟩,⟨⟨Z471,(R (R Z6932 u16 16) u80 80),Z471,Z471⟩,(R u49 (R u1 Z1669 1) 49),(R u64 (R u62 Z3279 62) 64),(R Z5495 u120 120)⟩,⟨⟨(R Z695 u16 16),(R (R Z7298 u16 16) u80 80),(R Z695 u16 16),(R Z695 u16 16)⟩,(R Z2053 u39 39),Z3645,(R (R Z5970 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z6330 u16 16) u80 80),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1215,(R Z7634 u88 88),Z1215,Z1215⟩,(R u45 Z2395 45),(R Z4608 u120 120)⟩,⟨⟨Z292,(R (R Z6716 u16 16) u80 80),Z292,Z292⟩,(R u93 Z1488 93),(R u64 Z2842 64),Z5158⟩,⟨⟨Z510,(R (R Z7072 u16 16) u80 80),Z510,Z510⟩,Z1765,Z3375,(R Z5604 u120 120)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7357,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2164,Z3818,Z6014⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6406,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1322,Z7697,Z1322,Z1322⟩,(R u49 Z2496 49),Z4802⟩,⟨⟨Z347,(R (R Z6784 u16 16) u80 80),Z347,Z347⟩,(R u29 Z1508 29),(R Z2970 u60 60),Z5267⟩,⟨⟨Z561,(R Z7176 u88 88),Z561,Z561⟩,Z1833,Z3489,(R (R Z5713 u100 100) u120 120)⟩,⟨⟨(R Z960 u20 20),(R (R (R Z7424 u16 16) u80 80) u88 88),(R Z960 u20 20),(R Z960 u20 20)⟩,Z2189,(R (R Z4020 u39 39) u103 103),Z6082⟩⟩,⟨⟨⟨Z163,(R Z6466 u88 88),Z163,Z163⟩,⟨Z1370,Z7772,Z1370,Z1370⟩,(R u49 Z2588 49),Z4871⟩,⟨⟨Z372,Z6846,Z372,Z372⟩,(R u93 Z1581 93),(R u124 Z3094 124),Z5442⟩,⟨⟨(R Z590 u16 16),(R Z7231 u88 88),(R Z590 u16 16),(R Z590 u16 16)⟩,Z1960,Z3566,(R (R (R Z5762 u39 39) u100 100) u103 103)⟩,⟨⟨Z1095,(R (R Z7446 u16 16) u80 80),Z1095,Z1095⟩,Z2246,(R (R Z4338 u39 39) u103 103),Z6154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z6186 u88 88),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1119,(R (R Z7454 u16 16) u80 80),Z1119,Z1119⟩,(R u124 Z2287 124),(R Z4381 u100 100)⟩,⟨⟨(R u84 Z173 84),Z6502,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1408,Z7787,Z1408,Z1408⟩,(R u113 Z2708 113),Z4915⟩,⟨⟨Z392,Z6854,Z392,Z392⟩,(R u93 Z1592 93),(R u64 (R u62 Z3169 62) 64),(R Z5460 u120 120)⟩,⟨⟨(R Z612 u80 80),Z7255,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1965,Z3585,(R (R (R Z5819 u39 39) u103 103) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z6294 u16 16) u80 80),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1196 u88 88),Z7548,(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2329,Z4532⟩,⟨⟨Z270,Z6574,Z270,Z270⟩,(R u124 (R u84 Z1454 84) 124),(R (R Z2785 u114 114) u126 126),(R Z5092 u100 100)⟩,⟨⟨Z488,(R (R Z6941 u16 16) u80 80),Z488,Z488⟩,(R u113 (R u65 Z1705 65) 113),Z3320,(R Z5538 u120 120)⟩,⟨⟨(R Z721 u80 80),(R (R Z7304 u16 16) u80 80),(R Z721 u80 80),(R Z721 u80 80)⟩,(R (R Z2082 u100 100) u120 120),Z3691,(R Z5982 u88 88)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6354 u88 88),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1227 u20 20),(R Z7648 u88 88),(R Z1227 u20 20),(R Z1227 u20 20)⟩,(R u109 Z2424 109),(R (R Z4648 u39 39) u103 103)⟩,⟨⟨Z300,Z6754,Z300,Z300⟩,(R u93 Z1493 93),(R u64 Z2854 64),(R Z5174 u120 120)⟩,⟨⟨Z522,(R (R Z7080 u16 16) u80 80),Z522,Z522⟩,(R (R (R Z1814 u100 100) u103 103) u115 115),Z3417,(R Z5653 u100 100)⟩,⟨⟨(R Z904 u20 20),(R (R (R Z7399 u16 16) u80 80) u88 88),(R Z904 u20 20),(R Z904 u20 20)⟩,Z2176,Z3847,Z6034⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6418,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1350,Z7736,Z1350,Z1350⟩,(R u113 Z2517 113),Z4815⟩,⟨⟨(R Z352 u103 103),(R (R Z6791 u16 16) u80 80),(R Z352 u103 103),(R Z352 u103 103)⟩,(R u93 Z1531 93),(R u124 Z3028 124),(R (R (R Z5288 u39 39) u103 103) u120 120)⟩,⟨⟨Z567,(R (R Z7189 u16 16) u80 80),Z567,Z567⟩,(R Z1920 u103 103),Z3498,(R (R Z5726 u39 39) u103 103)⟩,⟨⟨(R u116 (R u84 Z1019 84) 116),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u116 (R u84 Z1019 84) 116),(R u116 (R u84 Z1019 84) 116)⟩,Z2212,(R Z4108 u120 120),Z6106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6206,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1143 u88 88),(R (R Z7461 u16 16) u80 80),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u109 Z2315 109),(R (R Z4390 u39 39) u103 103)⟩,⟨⟨(R u84 Z184 84),Z6522,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1412,(R u113 Z2720 113),Z4980⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z6864,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,(R u64 Z1624 64),(R Z3260 u128 128),(R (R Z5469 u100 100) u120 120)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z7263,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z1972,Z3613,(R (R (R Z5828 u39 39) u103 103) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z6308 u16 16) u80 80),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1200,Z7578,Z1200,Z1200⟩,(R u62 (R u45 Z2337 45) 62),(R (R (R Z4560 u39 39) u100 100) u103 103)⟩,⟨⟨Z284,Z6590,Z284,Z284⟩,(R u124 Z1458 124),Z2805,Z5116⟩,⟨⟨Z499,Z7017,Z499,Z499⟩,Z1736,Z3351,(R (R (R Z5562 u39 39) u103 103) u120 120)⟩,⟨⟨Z767,(R Z7335 u88 88),Z767,Z767⟩,(R u109 Z2128 109),Z3729,Z5992⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6368,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1287 93),(R Z7656 u88 88),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R (R Z2484 u80 80) u128 128),(R Z4741 u100 100)⟩,⟨⟨Z328,(R Z6767 u88 88),Z328,Z328⟩,(R u93 Z1497 93),(R u49 Z2895 49),(R (R Z5250 u39 39) u103 103)⟩,⟨⟨Z541,(R Z7111 u88 88),Z541,Z541⟩,Z1820,Z3454,Z5674⟩,⟨⟨(R u84 Z920 84),(R (R Z7407 u16 16) u80 80),(R u84 Z920 84),(R u84 Z920 84)⟩,Z2182,Z3868,Z6050⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6442,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1356,Z7744,Z1356,Z1356⟩,(R u49 Z2528 49),(R Z4822 u120 120)⟩,⟨⟨Z357,(R Z6822 u88 88),Z357,Z357⟩,Z1553,Z3038,Z5422⟩,⟨⟨Z574,(R (R Z7193 u16 16) u80 80),Z574,Z574⟩,Z1940,Z3505,Z5732⟩,⟨⟨(R u116 (R u84 Z1031 84) 116),(R (R Z7436 u16 16) u80 80),(R u116 (R u84 Z1031 84) 116),(R u116 (R u84 Z1031 84) 116)⟩,Z2220,Z4212,(R Z6122 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6238,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1148,(R (R Z7469 u16 16) u80 80),Z1148,Z1148⟩,(R u109 Z2319 109),(R Z4500 u120 120)⟩,⟨⟨(R u65 Z227 65),Z6542,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1437 u20 20) u60 60),(R u62 Z2749 62),Z5005⟩,⟨⟨(R u65 Z446 65),Z6894,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R (R Z1656 u80 80) u88 88) u128 128),(R u64 (R u62 Z3267 62) 64),(R (R Z5482 u39 39) u103 103)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z2042,Z3641,Z5954⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6316 u16 16) u80 80),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1209,Z7614,Z1209,Z1209⟩,(R u109 Z2359 109),(R Z4588 u100 100)⟩,⟨⟨Z288,Z6614,Z288,Z288⟩,(R u93 Z1485 93),(R (R Z2835 u115 115) u120 120),Z5132⟩,⟨⟨Z507,(R (R Z7053 u16 16) u80 80),Z507,Z507⟩,(R (R Z1761 u100 100) u114 114),Z3357,Z5597⟩,⟨⟨(R Z774 u80 80),Z7345,(R Z774 u80 80),(R Z774 u80 80)⟩,Z2152,Z3811,Z6002⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6386,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1304,Z7689,Z1304,Z1304⟩,(R u49 Z2490 49),Z4775⟩,⟨⟨Z334,(R (R (R Z6781 u16 16) u80 80) u88 88),Z334,Z334⟩,(R u62 (R u29 Z1504 29) 62),(R u113 Z2939 113),(R (R Z5260 u39 39) u103 103)⟩,⟨⟨Z555,Z7154,Z555,Z555⟩,Z1827,Z3463,Z5687⟩,⟨⟨Z936,(R (R Z7419 u16 16) u80 80),Z936,Z936⟩,Z2186,Z3990,Z6066⟩⟩,⟨⟨⟨Z141,(R Z6458 u88 88),Z141,Z141⟩,⟨Z1360,Z7750,Z1360,Z1360⟩,(R u49 Z2532 49),(R Z4855 u120 120)⟩,⟨⟨Z365,Z6843,Z365,Z365⟩,(R u29 Z1567 29),(R u124 (R u116 Z3087 116) 124),Z5434⟩,⟨⟨Z581,(R (R Z7198 u16 16) u80 80),Z581,Z581⟩,Z1951,Z3546,(R Z5743 u120 120)⟩,⟨⟨(R u93 Z1070 93),(R (R Z7442 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2237,Z4328,Z6138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6258,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1167,(R (R Z7484 u16 16) u80 80),Z1167,Z1167⟩,(R u109 Z2323 109),Z4520⟩,⟨⟨Z261,Z6558,Z261,Z261⟩,(R u124 Z1446 124),Z2770,Z5061⟩,⟨⟨Z472,(R (R (R Z6934 u16 16) u80 80) u88 88),Z472,Z472⟩,(R u49 (R u1 Z1675 1) 49),(R u64 (R u62 Z3280 62) 64),(R Z5505 u120 120)⟩,⟨⟨Z696,(R (R Z7299 u16 16) u80 80),Z696,Z696⟩,Z2071,Z3649,(R (R Z5972 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z6334 u16 16) u80 80),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1216,(R Z7643 u88 88),Z1216,Z1216⟩,(R u45 Z2398 45),(R (R Z4624 u39 39) u103 103)⟩,⟨⟨Z293,Z6720,Z293,Z293⟩,(R u93 Z1489 93),Z2844,(R Z5161 u120 120)⟩,⟨⟨Z511,(R (R Z7073 u16 16) u80 80),Z511,Z511⟩,(R Z1788 u39 39),Z3378,Z5607⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7362,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2165,Z3823,Z6018⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6410,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1323,Z7709,Z1323,Z1323⟩,(R u49 Z2497 49),(R Z4803 u100 100)⟩,⟨⟨(R Z348 u103 103),(R (R Z6785 u16 16) u80 80),(R Z348 u103 103),(R Z348 u103 103)⟩,(R u62 (R u29 Z1509 29) 62),(R u124 Z2976 124),Z5279⟩,⟨⟨Z562,Z7178,Z562,Z562⟩,Z1836,Z3491,(R (R Z5717 u39 39) u103 103)⟩,⟨⟨(R u84 Z967 84),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u84 Z967 84),(R u84 Z967 84)⟩,Z2197,Z4080,Z6086⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z6474 u88 88),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1380,Z7773,Z1380,Z1380⟩,(R u49 Z2589 49),(R (R Z4877 u39 39) u103 103)⟩,⟨⟨(R Z379 u16 16),Z6848,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u93 Z1582 93),(R u124 (R u116 Z3098 116) 124),(R Z5454 u100 100)⟩,⟨⟨(R Z591 u16 16),Z7238,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1961,Z3569,(R (R (R (R Z5764 u39 39) u100 100) u103 103) u120 120)⟩,⟨⟨Z1107,(R (R Z7448 u16 16) u80 80),Z1107,Z1107⟩,(R Z2268 u60 60),(R (R Z4340 u39 39) u103 103),Z6156⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16480 ok16480)
