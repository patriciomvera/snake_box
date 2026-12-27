import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s28101 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 89620666974236) (lf 57349) (lf 57349)) (node (lf 7046766629) (lf 9298113862040845713436) (lf 7046766629) (lf 7046766629)) (node (lf 114912724082829) (lf 882790749182656534) (lf 114912724082829) (lf 114912724082829)) (node (lf 134706483601589) (lf 8707908119275567382548) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 900799099506311300) (lf 1135012670153392192) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1482805) (lf 1135019264605519912) (lf 1482805) (lf 1482805)) (node (lf 14967038103) (lf 1130534360702631992) (lf 14967038103) (lf 14967038103)) (node (lf 141303956283625) (lf 1153051257985663012) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12013707411) (lf 810742500590780460) (lf 12013707411) (lf 12013707411)) (node (lf 136902151184565) (lf 7896107289032050409536) (lf 136902151184565) (lf 136902151184565)) (node (lf 1892515) (lf 1130537662861443182) (lf 1892515) (lf 1892515)) (node (lf 3227913) (lf 8707908145663846449220) (lf 3227913) (lf 3227913))) (node (node (lf 157234323775510) (lf 117657408553038) (lf 157234323775510) (lf 157234323775510)) (node (lf 1153027620231151800) (lf 1098963530357309448) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8389501005) (lf 8707529812508821061644) (lf 8389501005) (lf 8389501005)) (lf 3293529))) (node (node (node (lf 1409359877) (lf 1134996726765027356) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 9150503881753393463326) (lf 1417261) (lf 1417261)) (node (lf 1504262754050629646) (lf 882795697320525860) (lf 1504262754050629646) (lf 1504262754050629646)) (node (lf 9298276040562678857908) (lf 8707745990788493377558) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 112709673787531) (lf 1135024762163740739) (lf 112709673787531) (lf 112709673787531)) (node (lf 9002857885867424759972) (lf 9297969755648862617644) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691900407449987481672) (lf 1098986071620747332) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 141304224719085) (lf 1062940778773020710) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14295474325) (lf 95667175931950) (lf 14295474325) (lf 14295474325)) (node (lf 1466523) (lf 9372062987713613070400) (lf 1466523) (lf 1466523)) (node (lf 15906709733) (lf 675614716802023432) (lf 15906709733) (lf 15906709733)) (node (lf 3359007) (lf 8781695128555888640080) (lf 3359007) (lf 3359007))) (node (node (lf 1581201) (lf 1144050654458658936) (lf 1581201) (lf 1581201)) (node (lf 125907840311429) (lf 137998105247756) (lf 125907840311429) (lf 125907840311429)) (node (lf 1957999) (lf 1153049057351761932) (lf 1957999) (lf 1957999)) (lf 3482023))) (node (node (node (lf 11074183301) (lf 123151745310760) (lf 11074183301) (lf 11074183301)) (node (lf 7449468967) (lf 918829986595848232) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229187940496) (lf 140754334023716) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 136905775308983) (lf 7231871364596804927524) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 7527046286980976582794) (lf 963856091828633628) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 135802102669479) (lf 7527172397661583638574) (lf 135802102669479) (lf 135802102669479)) (node (lf 1024085) (lf 140751448268880) (lf 1024085) (lf 1024085)) (node (lf 9445881521099734106334) (lf 936849883469054008) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14429642899) (lf 864791193677463606) (lf 14429642899) (lf 14429642899)) (node (lf 16980123837) (lf 9150593983432754987092) (lf 16980123837) (lf 16980123837)) (node (lf 16040927463) (lf 8707610875103090622472) (lf 16040927463) (lf 16040927463)) (node (lf 3244337) (lf 140753326932056) (lf 3244337) (lf 3244337))) (node (node (lf 99517413499013) (lf 1008892084880736284) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933703852101) (lf 936833944174329870) (lf 48933703852101) (lf 48933703852101)) (node (lf 909421) (lf 1062927584633487374) (lf 909421) (lf 909421)) (lf 3359103))) (node (node (node (lf 11208417415) (lf 900815587818102830) (lf 11208417415) (lf 11208417415)) (node (lf 385069) (lf 963870381587218472) (lf 385069) (lf 385069)) (node (lf 117112149942421) (lf 1130537658029604902) (lf 117112149942421) (lf 117112149942421)) (node (lf 66528440393817) (lf 8781532974780047196196) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 783713206245908618) (lf 1134993977180651550) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 66524279136309) (lf 9150593965840568942644) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101321425) (lf 1071984265065775208) (lf 15101321425) (lf 15101321425)) (node (lf 9482770506747171569856) (lf 9076843020541638803512) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 12416376969) (lf 1116998270368809024) (lf 12416376969) (lf 12416376969)) (node (lf 8523341855) (lf 747682759421771784) (lf 8523341855) (lf 8523341855)) (node (lf 136904835915977) (lf 8707800026287440527368) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178821) (lf 1153055660864077932) (lf 3178821) (lf 3178821))) (node (node (lf 1035927981531652258) (lf 7379562406379015110684) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 128107132035269) (lf 936833944576983060) (lf 128107132035269) (lf 128107132035269)) (node (lf 9224480056519836713138) (lf 8560036929110215540756) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 98965710725172)))) (node (node (node (node (lf 1106053) (lf 783712101566103580) (lf 1106053) (lf 1106053)) (node (lf 3825541129) (lf 9372080982320913285148) (lf 3825541129) (lf 3825541129)) (node (lf 130306155323589) (lf 1044920335768289302) (lf 130306155323589) (lf 130306155323589)) (node (lf 136905641205973) (lf 9003074038853966594068) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 11476770955) (lf 963882476215304259) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864341) (lf 1117010363385823272) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106603593) (lf 140749837656120) (lf 48934106603593) (lf 48934106603593)) (node (lf 1153058410315284712) (lf 7674674288259443916838) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1220629) (lf 918828891647868972) (lf 1220629) (lf 1220629)) (node (lf 499763) (lf 7822338327135587500096) (lf 499763) (lf 499763)) (node (lf 1089999768121016482) (lf 140754334629998) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3195149) (lf 9003074065242245660740) (lf 3195149) (lf 3195149))) (node (node (lf 1302685) (lf 1008922874427998292) (lf 1302685) (lf 1302685)) (node (lf 97926681115943860034904130) (lf 140747891343368) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 139104127639725) (lf 7674584201973245181964) (lf 139104127639725) (lf 139104127639725)) (lf 3490145))) (node (node (node (lf 2483134469) (lf 1008893184392585246) (lf 2483134469) (lf 2483134469)) (node (lf 59926403915789) (lf 9298275992726942973982) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465225) (lf 90170356072484) (lf 5436465225) (lf 5436465225)) (node (lf 66528440148023) (lf 1062931982679998486) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 95117487743109) (lf 1144052852273938499) (lf 95117487743109) (lf 95117487743109)) (node (lf 9002857885867424645268) (lf 7527172396562072010796) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1826971) (lf 140754334285892) (lf 1826971) (lf 1826971)) (node (lf 9445872513900345131196) (lf 9076843010646034153510) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 99516339626117) (lf 1116988374764159022) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056347) (lf 8265096220299510841420) (lf 2056347) (lf 2056347)) (node (lf 16443613413) (lf 6125057697579801018376) (lf 16443613413) (lf 16443613413)) (node (lf 3522847) (lf 8781713142954398154832) (lf 3522847) (lf 3522847))) (node (node (lf 303139) (lf 7822131141761518780444) (lf 303139) (lf 303139)) (node (lf 1026937276696404100) (lf 1130533258238197772) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7449731119) (lf 7231862345302922264590) (lf 7449731119) (lf 7449731119)) (lf 3252619))) (node (node (node (lf 1006706695) (lf 819749701120606252) (lf 1006706695) (lf 1006706695)) (node (lf 131403384971407) (lf 1008901980485435432) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309215443) (lf 1130511269750145062) (lf 16309215443) (lf 16309215443)) (node (lf 140204310323415) (lf 8707610890496253411364) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 25840603750411) (lf 1144000076923781148) (lf 25840603750411) (lf 25840603750411)) (node (lf 105015642742935) (lf 8265096203806836424750) (lf 105015642742935) (lf 105015642742935)) (node (lf 1024029) (lf 129752774836312) (lf 1024029) (lf 1024029)) (node (lf 9408965512754617893054) (lf 9002947957855609290808) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14429642887) (lf 954863186225037366) (lf 14429642887) (lf 14429642887)) (node (lf 12684992669) (lf 9372062999808240975958) (lf 12684992669) (lf 12684992669)) (node (lf 16577847527) (lf 828737104132898824) (lf 16577847527) (lf 16577847527)) (node (lf 3178809) (lf 140753998102616) (lf 3178809) (lf 3178809))) (node (node (lf 1026915284114751620) (lf 6715389547731715719196) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166948361) (lf 1062934733740933134) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315726417) (lf 1153055654555844622) (lf 7315726417) (lf 7315726417)) (lf 3473791))) (node (node (node (lf 1188972292462395396) (lf 900818892459933748) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 368681) (lf 954868679756480552) (lf 368681) (lf 368681)) (node (lf 117112082825364) (lf 140754334040102) (lf 117112082825364) (lf 117112082825364)) (node (lf 66528440164409) (lf 8707800041680603316260) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 114908697059469) (lf 100065222246440) (lf 114908697059469) (lf 114908697059469)) (node (lf 35737953542185) (lf 7822284278442500816950) (lf 35737953542185) (lf 35737953542185)) (node (lf 843877) (lf 1108013062084804712) (lf 843877) (lf 843877)) (node (lf 3162371) (lf 1153051259327840312) (lf 3162371) (lf 3162371))) (node (node (lf 1515657) (lf 109960827093064) (lf 1515657) (lf 1515657)) (node (lf 12819292335) (lf 882790748243132424) (lf 12819292335) (lf 12819292335)) (node (lf 128108541542600) (lf 1062924286098604040) (lf 128108541542600) (lf 128108541542600)) (node (lf 3293509) (lf 1153056760912593012) (lf 3293509) (lf 3293509))) (node (node (lf 2751782949) (lf 7896071240443822080028) (lf 2751782949) (lf 2751782949)) (node (lf 1044949476249731208) (lf 1044920335634071572) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68727597867061) (lf 8560117993903508357140) (lf 68727597867061) (lf 68727597867061)) (lf 109960827043907)))) (node (node (node (node (lf 1138823) (lf 864776894858919964) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 7527046288075924013086) (lf 1400875) (lf 1400875)) (node (lf 1062963875027697860) (lf 1130537656955863062) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 139104664461493) (lf 8560027923010472411158) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13624500363) (lf 138546787237955) (lf 13624500363) (lf 13624500363)) (node (lf 134702591025331) (lf 1135043453861691432) (lf 134702591025331) (lf 134702591025331)) (node (lf 66526426882121) (lf 107762542116932) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153058410315186360) (lf 1153022670817132582) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10182981059645083369476) (lf 1008900884195442732) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548459) (lf 7896161332227578953792) (lf 1548459) (lf 1548459)) (node (lf 7047258181) (lf 140754334679156) (lf 7047258181) (lf 7047258181)) (node (lf 3195157) (lf 1153056757691367492) (lf 3195157) (lf 3195157))) (node (node (lf 1581215) (lf 1008923973939626070) (lf 1581215) (lf 1581215)) (node (lf 97926681115943859833552900) (lf 698140415009931276) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 130307497500845) (lf 7231952416195958210572) (lf 130307497500845) (lf 130307497500845)) (lf 3195235))) (node (node (node (lf 4630814725) (lf 98959536488483) (lf 4630814725) (lf 4630814725)) (node (lf 846771849111306380) (lf 918828887084204072) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6510223433) (lf 1062939682415673380) (lf 6510223433) (lf 6510223433)) (node (lf 140204444672243) (lf 8707908120375079010326) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 112711552868493) (lf 783712106733486108) (lf 112711552868493) (lf 112711552868493)) (node (lf 65424767508503) (lf 8265060173910305767468) (lf 65424767508503) (lf 65424767508503)) (node (lf 2056395) (lf 1130531063778312272) (lf 2056395) (lf 2056395)) (node (lf 2089087) (lf 1153052357631524902) (lf 2089087) (lf 2089087))) (node (node (lf 7822230220957683957892) (lf 864790094165835828) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362575901) (lf 9298167931624653324364) (lf 4362575901) (lf 4362575901)) (node (lf 16443547813) (lf 8560027915313891016712) (lf 16443547813) (lf 16443547813)) (node (lf 3260709) (lf 1153056758496673872) (lf 3260709) (lf 3260709))) (node (node (lf 1400995) (lf 810733698323644444) (lf 1400995) (lf 1400995)) (node (lf 15503794311) (lf 1107970729880502284) (lf 15503794311) (lf 15503794311)) (node (lf 139654017663206) (lf 7231952417295469838350) (lf 139654017663206) (lf 139654017663206)) (lf 3424633))) (node (node (node (lf 2617368583) (lf 954857689941966892) (lf 2617368583) (lf 2617368583)) (node (lf 855780147877691534) (lf 900818886352863272) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1744981) (lf 137999850078246) (lf 1744981) (lf 1744981)) (node (lf 9372063017957968363734) (lf 7674674287159932289060) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 9961593105863866925062) (lf 810734804009386014) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 9076653869361651925158) (lf 9371954891426951331886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17114587351) (lf 134150821412952) (lf 17114587351) (lf 17114587351)) (node (lf 141304358969569) (lf 1062950674377670712) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 118208171532423) (lf 1135007171320184886) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362592311) (lf 1130480481410842632) (lf 4362592311) (lf 4362592311)) (node (lf 16577781927) (lf 7674728314962298044424) (lf 16577781927) (lf 16577781927)) (node (lf 3522875) (lf 1153051262549065832) (lf 3522875) (lf 3522875))) (node (node (lf 30239724216359) (lf 9150359765465805717532) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874249) (lf 1107970730014720014) (lf 57729796874249) (lf 57729796874249)) (node (lf 1657385143260479568) (lf 8707538824106122330132) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 85771571191836))) (node (node (node (lf 1188989886728839174) (lf 900819991971561526) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 3691421747) (lf 954873077803057192) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 1130517868027969592) (lf 1761367) (lf 1761367)) (node (lf 66527500640313) (lf 1153035864822644772) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 9731940489) (lf 9664315432) (lf 9731940489) (lf 9731940489)) (node (lf 11511308765289750364200) (lf 9150485880549023481910) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 843843) (lf 1071986464089030764) (lf 843843) (lf 843843)) (node (lf 3227907) (lf 936856480538820676) (lf 3227907) (lf 3227907))) (node (node (lf 1269907) (lf 112159850348620) (lf 1269907) (lf 1269907)) (node (lf 17114325167) (lf 85221278679048) (lf 17114325167) (lf 17114325167)) (node (lf 16040960235) (lf 9076842994153359736840) (lf 16040960235) (lf 16040960235)) (lf 3244369)) (node (node (lf 3825541159) (lf 7822320292945868685340) (lf 3825541159) (lf 3825541159)) (node (lf 128656552321162) (lf 1130534358286712852) (lf 128656552321162) (lf 128656552321162)) (node (lf 112434676557187077582258228) (lf 8707745989688981749780) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 116557896908867)))) (node (node (node (node (lf 1335435) (lf 954848888547205148) (lf 1335435) (lf 1335435)) (node (lf 15772000427) (lf 7527136360068471586846) (lf 15772000427) (lf 15772000427)) (node (lf 1062963875027648652) (lf 747687708499165220) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 9298276040563618513076) (lf 7231952421693516349462) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 9887652997285959254020) (lf 1135023662652096579) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 134702591025301) (lf 7084360466799689891884) (lf 134702591025301) (lf 134702591025301)) (node (lf 12691792317210438565960) (lf 1062957274601717828) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2056435) (lf 936839987864404006) (lf 2056435) (lf 2056435))) (node (node (lf 14295408787) (lf 819750799357165614) (lf 14295408787) (lf 14295408787)) (node (lf 1564843) (lf 9150548936441364922432) (lf 1564843) (lf 1564843)) (node (lf 7315693605) (lf 1152998479547695112) (lf 7315693605) (lf 7315693605)) (node (lf 3277079) (lf 1098992666073038928) (lf 3277079) (lf 3277079))) (node (node (lf 1581213) (lf 1117015862554853472) (lf 1581213) (lf 1581213)) (node (lf 125908377215173) (lf 828747552983023628) (lf 125908377215173) (lf 125908377215173)) (node (lf 1067481769849749676) (lf 936825694213242892) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3309929))) (node (node (node (lf 13221568645) (lf 109955994943523) (lf 13221568645) (lf 13221568645)) (node (lf 8707709974640019669132) (lf 1116987273641295912) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123159329734856) (lf 1130537657895387172) (lf 123159329734856) (lf 123159329734856)) (node (lf 140204444672215) (lf 1153052356557783062) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 112711552966797) (lf 900805697045331996) (lf 112711552966797) (lf 112711552966797)) (node (lf 101717107957927) (lf 7379517380278345973806) (lf 101717107957927) (lf 101717107957927)) (node (lf 794701) (lf 1130534362313244752) (lf 794701) (lf 794701)) (node (lf 1720444884563640382) (lf 8707746009480191049784) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10256632915856606773254) (lf 1008905282241953844) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8389107757) (lf 1008923970718318670) (lf 8389107757) (lf 8389107757)) (node (lf 7986815079) (lf 6789149491433807593480) (lf 7986815079) (lf 7986815079)) (node (lf 3211559) (lf 1108013059601662040) (lf 3211559) (lf 3211559))) (node (node (lf 88253503491431971867082756) (lf 918820090991149084) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15436677254) (lf 738675560569667598) (lf 15436677254) (lf 15436677254)) (node (lf 139654017630382) (lf 1153029266276384782) (lf 139654017630382) (lf 139654017630382)) (lf 3219847))) (node (node (node (lf 1122439) (lf 1144008871808360492) (lf 1122439) (lf 1122439)) (node (lf 1071961176664227982) (lf 1135006070465789992) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327403610133) (lf 1130533259983028262) (lf 64327403610133) (lf 64327403610133)) (node (lf 9372063017957162926262) (lf 1153022670682914852) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 96217938911367) (lf 954849992085504030) (lf 96217938911367) (lf 96217938911367)) (node (lf 9076653868811560468630) (lf 8265060178308352278580) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 17181139032) (lf 1843297) (lf 1843297)) (node (lf 141304224751809) (lf 140749837107256) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1237141) (lf 105562780581952) (lf 1237141) (lf 1237141)) (node (lf 4228309023) (lf 698140414741495816) (lf 4228309023) (lf 4228309023)) (node (lf 8121032777) (lf 9076680864566774104072) (lf 8121032777) (lf 8121032777)) (node (lf 3440961) (lf 1153056760107286632) (lf 3440961) (lf 3440961))) (node (node (lf 88859811120682653817520134) (lf 7084369465202851627036) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490495625) (lf 747682760227078164) (lf 13490495625) (lf 13490495625)) (node (lf 16443662515) (lf 8560027921910960783380) (lf 16443662515) (lf 16443662515)) (lf 94568939913260))) (node (node (node (lf 9731907717) (lf 900825483422752832) (lf 9731907717) (lf 9731907717)) (node (lf 12282388627) (lf 1135017065582231592) (lf 12282388627) (lf 12282388627)) (node (lf 1540295949653041174) (lf 1130531062167699512) (lf 1540295949653041174) (lf 1540295949653041174)) (node (lf 136905775554793) (lf 8707908128071660404772) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 936828446616682632) (lf 136349106503720) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 136901614297269) (lf 9150593966940080570422) (lf 136901614297269) (lf 136901614297269)) (node (lf 1990885) (lf 1108015261108060268) (lf 1990885) (lf 1990885)) (node (lf 3482023) (lf 1153035866970128452) (lf 3482023) (lf 3482023))) (node (node (lf 10537312397) (lf 1117004867438575692) (lf 10537312397) (lf 10537312397)) (node (lf 17248559295) (lf 1062934733338279944) (lf 17248559295) (lf 17248559295)) (node (lf 15772246187) (lf 1153051256106614792) (lf 15772246187) (lf 15772246187)) (lf 3539287)) (node (node (lf 57728185999399) (lf 8265060165114212745244) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928820162573) (lf 738675561106538518) (lf 59928820162573) (lf 59928820162573)) (node (lf 136905641320661) (lf 9002947938064399990804) (lf 136905641320661) (lf 136905641320661)) (lf 138549405024380))))) (node (node (node (node (node (lf 155653) (lf 774708756574732316) (lf 155653) (lf 155653)) (node (lf 31338833158153) (lf 9371900838335818137628) (lf 31338833158153) (lf 31338833158153)) (node (lf 130305886871749) (lf 936833944711200790) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104933028069) (lf 9003056024455457079316) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1138699) (lf 1135012667535679552) (lf 1138699) (lf 1138699)) (node (lf 64325255864371) (lf 123151745400872) (lf 64325255864371) (lf 64325255864371)) (node (lf 16577650839) (lf 1098979474550980664) (lf 16577650839) (lf 16577650839)) (node (lf 141303956283577) (lf 1153052357497307172) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14161191059) (lf 819749699845537836) (lf 14161191059) (lf 14161191059)) (node (lf 16711622837) (lf 8265042170506912530496) (lf 16711622837) (lf 16711622837)) (node (lf 1990891) (lf 1108016360619688046) (lf 1990891) (lf 1990891)) (node (lf 3260681) (lf 9003056050843736145988) (lf 3260681) (lf 3260681))) (node (node (lf 157234323775502) (lf 123154966773838) (lf 157234323775502) (lf 157234323775502)) (node (lf 565315) (lf 1130537656016338952) (lf 565315) (lf 565315)) (node (lf 8389500973) (lf 1153003977374351372) (lf 8389500973) (lf 8389500973)) (lf 3342681))) (node (node (node (lf 2483101701) (lf 1134992876326379548) (lf 2483101701) (lf 2483101701)) (node (lf 3020201997) (lf 7896161313535881281566) (lf 3020201997) (lf 3020201997)) (node (lf 1712209) (lf 1130511269615927332) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 1153029266813255702) (lf 2023543) (lf 2023543))) (node (node (lf 95118293049483) (lf 1117015860944044099) (lf 95118293049483) (lf 95118293049483)) (node (lf 9002857885867424759956) (lf 7379562415175108132908) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827027) (lf 1130537660042870852) (lf 1827027) (lf 1827027)) (node (lf 141304224719037) (lf 1071947978161979430) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12147925125) (lf 954858788178526254) (lf 12147925125) (lf 12147925125)) (node (lf 2056371) (lf 9150593976835685220424) (lf 2056371) (lf 2056371)) (node (lf 16443580645) (lf 8559964864919107715080) (lf 16443580645) (lf 16443580645)) (node (lf 3440927) (lf 9003056057440805912656) (lf 3440927) (lf 3440927))) (node (node (lf 1843345) (lf 1144052853481914492) (lf 1843345) (lf 1843345)) (node (lf 1026937276964864197) (lf 1044920335097200652) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 8523735143) (lf 9076861010750892507148) (lf 8523735143) (lf 8523735143)) (lf 3277173))) (node (node (node (lf 13221666949) (lf 138549404860456) (lf 13221666949) (lf 13221666949)) (node (lf 7449468943) (lf 95662746484776) (lf 7449468943) (lf 7449468943)) (node (lf 14430150867) (lf 828753601303609382) (lf 14430150867) (lf 14430150867)) (node (lf 140204310421719) (lf 7674593222366639472676) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 7527046286980775231620) (lf 1008892088102420508) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 100617327796375) (lf 7822338317239982850094) (lf 100617327796375) (lf 100617327796375)) (node (lf 696349) (lf 140754334384208) (lf 696349) (lf 696349)) (node (lf 9445881521099734106302) (lf 8560226100085774745656) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10671546503) (lf 900819990696493110) (lf 10671546503) (lf 10671546503)) (node (lf 12685058221) (lf 9298167936022699835476) (lf 12685058221) (lf 12685058221)) (node (lf 16577798375) (lf 9002758780282980319240) (lf 16577798375) (lf 16577798375)) (node (lf 3391797) (lf 140753461166168) (lf 3391797) (lf 3391797))) (node (node (lf 125906229502117) (lf 1116978477548240924) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874309) (lf 85221681332238) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944145) (lf 140747018534926) (lf 7449944145) (lf 7449944145)) (lf 3383707))) (node (node (node (lf 1237127) (lf 918829992434565166) (lf 1237127) (lf 1237127)) (node (lf 385065) (lf 1008906378532012072) (lf 385065) (lf 385065)) (node (lf 134704470319253) (lf 1107976778201088038) (lf 134704470319253) (lf 134704470319253)) (node (lf 66528440393785) (lf 1153029267752779812) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 783713206245908614) (lf 94567664025640) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 35737953558569) (lf 9298167918430513791028) (lf 35737953558569) (lf 35737953558569)) (node (lf 17248821471) (lf 1130534363923857512) (lf 17248821471) (lf 17248821471)) (node (lf 1157564759124213952) (lf 1153049060304551992) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1220745) (lf 1135012668878323776) (lf 1220745) (lf 1220745)) (node (lf 12953575607) (lf 1130494775062216712) (lf 12953575607) (lf 12953575607)) (node (lf 136904835899593) (lf 8781587002582412951560) (lf 136904835899593) (lf 136904835899593)) (node (lf 3195205) (lf 1153056760375722092) (lf 3195205) (lf 3195205))) (node (node (lf 1035923583015338118) (lf 7527136358968959959068) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912455598217) (lf 1130517865612050452) (lf 114912455598217) (lf 114912455598217)) (node (lf 2007157) (lf 8707610881700160389140) (lf 2007157) (lf 2007157)) (lf 100066498052150)))) (node (node (node (node (lf 1138821) (lf 810733699330375708) (lf 1138821) (lf 1138821)) (node (lf 7046897705) (lf 774706000279437342) (lf 7046897705) (lf 7046897705)) (node (lf 114912724033677) (lf 1130531059885998102) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905641205941) (lf 9076861015148939018260) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13624254603) (lf 1008918473160097859) (lf 13624254603) (lf 13624254603)) (node (lf 64324987297813) (lf 1117015860944044072) (lf 64324987297813) (lf 64324987297813)) (node (lf 66526426882133) (lf 140754334187576) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445854497302812360888) (lf 828753596807315494) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 46731190509587) (lf 94567664304172) (lf 46731190509587) (lf 46731190509587)) (node (lf 1414164371881738282) (lf 8265060184905422045248) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1876069) (lf 1108019659154571380) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 9076861041537218084932) (lf 3244301) (lf 3244301))) (node (node (lf 10671595665) (lf 1117009265485086804) (lf 10671595665) (lf 10671595665)) (node (lf 97926090784102505085681668) (lf 140754333794312) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130307900154029) (lf 8707601870102859120652) (lf 130307900154029) (lf 130307900154029)) (lf 3514795))) (node (node (node (lf 4630618117) (lf 1134993975838007326) (lf 4630618117) (lf 4630618117)) (node (lf 95119232770189) (lf 783720896249823272) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510223439) (lf 137999715860516) (lf 6510223439) (lf 6510223439)) (node (lf 69826975031351) (lf 1071939182068957206) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 112709673787525) (lf 711654512695427100) (lf 112709673787525) (lf 112709673787525)) (node (lf 1499191) (lf 7822320301741961707564) (lf 1499191) (lf 1499191)) (node (lf 1728715) (lf 114359611883600) (lf 1728715) (lf 1728715)) (node (lf 1153060609606975676) (lf 1153049059096592422) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 117108525670533) (lf 1135002773273673774) (lf 117108525670533) (lf 117108525670533)) (node (lf 9224227824150015983770) (lf 8265105227498765598796) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15906676933) (lf 6789140484234552836104) (lf 15906676933) (lf 15906676933)) (node (lf 3178789) (lf 9076861048134287851600) (lf 3178789) (lf 3178789))) (node (node (lf 319523) (lf 9297870667660967264284) (lf 319523) (lf 319523)) (node (lf 1026937276964839556) (lf 1071941932861472780) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 69826438094895) (lf 7674584203072756809742) (lf 69826438094895) (lf 69826438094895)) (lf 3277175))) (node (node (node (lf 1543577607) (lf 864785697394393132) (lf 1543577607) (lf 1543577607)) (node (lf 131404458746023) (lf 1135002771930857512) (lf 131404458746023) (lf 131404458746023)) (node (lf 14430134419) (lf 936839992360697894) (lf 14430134419) (lf 14430134419)) (node (lf 140204310323383) (lf 9002758795676143108132) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 43432789794827) (lf 86871082598430) (lf 43432789794827) (lf 43432789794827)) (node (lf 135802505322663) (lf 8265105211006091182126) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101321431) (lf 138004547862616) (lf 15101321431) (lf 15101321431)) (node (lf 141304359002361) (lf 9076734934150581715000) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 14429905047) (lf 963870385479794742) (lf 14429905047) (lf 14429905047)) (node (lf 16980091053) (lf 9298276029010826690656) (lf 16980091053) (lf 16980091053)) (node (lf 1958119) (lf 8560117987306438590472) (lf 1958119) (lf 1958119)) (node (lf 3211577) (lf 8781713156148537688168) (lf 3211577) (lf 3211577))) (node (node (lf 1026919682161262724) (lf 7084324429206577840156) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729259970569) (lf 1071941932995690510) (lf 57729259970569) (lf 57729259970569)) (node (lf 893033) (lf 7231799298206673846292) (lf 893033) (lf 893033)) (lf 3506559))) (node (node (node (lf 1188989884648439812) (lf 954862087988478004) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 532525) (lf 1008911876090232872) (lf 532525) (lf 532525)) (node (lf 134154714497172) (lf 882806692436803640) (lf 134154714497172) (lf 134154714497172)) (node (lf 66528306077785) (lf 8781587017975575740452) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 9731956873) (lf 105562780467240) (lf 9731956873) (lf 9731956873)) (node (lf 66524816023605) (lf 9150449851752004452406) (lf 66524816023605) (lf 66524816023605)) (node (lf 942181) (lf 1130538761970434152) (lf 942181) (lf 942181)) (node (lf 3187075) (lf 1153052358839484472) (lf 3187075) (lf 3187075))) (node (node (lf 101165137297544) (lf 954873081829687368) (lf 101165137297544) (lf 101165137297544)) (node (lf 12819292319) (lf 1130511267736879112) (lf 12819292319) (lf 12819292319)) (node (lf 1117020816129425608) (lf 140746615881736) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3342661)) (node (node (lf 31338833174565) (lf 8265006121918684200988) (lf 31338833174565) (lf 31338833174565)) (node (lf 15772262603) (lf 1130531059751780372) (lf 15772262603) (lf 15772262603)) (node (lf 66528305913909) (lf 1153022669609173012) (lf 66528305913909) (lf 66528305913909)) (lf 112159850332195)))) (node (node (node (node (lf 1204359) (lf 900805692213452828) (lf 1204359) (lf 1204359)) (node (lf 7181017131) (lf 7822194193255813709854) (lf 7181017131) (lf 7181017131)) (node (lf 936861435992506508) (lf 1130538756467507222) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 139104664330421) (lf 1153011674626949142) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7453250302387237781643) (lf 963886874261880899) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702322573461) (lf 7527055302971760164908) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332287332425) (lf 138001863344196) (lf 53332287332425) (lf 53332287332425)) (node (lf 1153058410180968632) (lf 8560172046994641551398) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10182981059645553156100) (lf 1116987275252531244) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1548443) (lf 8265096213702441074752) (lf 1548443) (lf 1548443)) (node (lf 7047258149) (lf 140753998405750) (lf 7047258149) (lf 7047258149)) (node (lf 3277077) (lf 1044949469739286608) (lf 3277077) (lf 3277077))) (node (node (lf 1843359) (lf 1117010364996714582) (lf 1843359) (lf 1843359)) (node (lf 117111747322053) (lf 738675560435449868) (lf 117111747322053) (lf 117111747322053)) (node (lf 139104127393965) (lf 1153022669072302092) (lf 139104127393965) (lf 139104127393965)) (lf 3178857))) (node (node (node (lf 9463472261) (lf 98966985670696) (lf 9463472261) (lf 9463472261)) (node (lf 1062952877763674276) (lf 954857684640038952) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12396644407632502292552) (lf 1130533259848810532) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 136905775538391) (lf 1153049058022850582) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 95118293049477) (lf 810733704497758236) (lf 95118293049477) (lf 95118293049477)) (node (lf 65424633159703) (lf 9150503889449974857772) (lf 65424633159703) (lf 65424633159703)) (node (lf 1663131) (lf 1062963871671484496) (lf 1663131) (lf 1663131)) (node (lf 210015244697710) (lf 1153055656166457382) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 1237015) (lf 918833289694380084) (lf 1237015) (lf 1237015)) (node (lf 8389140541) (lf 9371954907919625748556) (lf 8389140541) (lf 8389140541)) (node (lf 15369543845) (lf 8707601867903835865096) (lf 15369543845) (lf 15369543845)) (node (lf 3309861) (lf 1062977062656868440) (lf 3309861) (lf 3309861))) (node (node (lf 1466531) (lf 819740897712603164) (lf 1466531) (lf 1466531)) (node (lf 15503908999) (lf 140747891376140) (lf 15503908999) (lf 15503908999)) (node (lf 1144045712696983726) (lf 828740402667782158) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3449251))) (node (node (node (lf 2617434119) (lf 963864884029186092) (lf 2617434119) (lf 2617434119)) (node (lf 1071961176664260774) (lf 954862082686615592) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5973385237) (lf 1044926383417786406) (lf 5973385237) (lf 5973385237)) (node (lf 9372063017957968363702) (lf 828752497295687716) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 96216999387275) (lf 819742003264143390) (lf 96216999387275) (lf 96216999387275)) (node (lf 9076653869361651925142) (lf 7379562419573154644020) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967038111) (lf 138005084799064) (lf 14967038111) (lf 14967038111)) (node (lf 141304358969537) (lf 1071957873766629432) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 118209782210711) (lf 1144014370574942262) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592303) (lf 698136016694919176) (lf 4362592303) (lf 4362592303)) (node (lf 1892519) (lf 882780299661443080) (lf 1892519) (lf 1892519)) (node (lf 3350935) (lf 1153052362060709992) (lf 3350935) (lf 3350935))) (node (node (lf 56628540153895) (lf 9297933718055750565916) (lf 56628540153895) (lf 56628540153895)) (node (lf 57730333745161) (lf 140747891392526) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986913395) (lf 1153003977911222292) (lf 7986913395) (lf 7986913395)) (lf 86871082819614))) (node (node (node (lf 1188989886728839172) (lf 1008906378532118582) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 12282405043) (lf 963880277192015912) (lf 12282405043) (lf 12282405043)) (node (lf 65426915254295) (lf 101165472350264) (lf 65426915254295) (lf 65426915254295)) (node (lf 13872496543863466033208) (lf 1044925280483475492) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 114908697043081) (lf 116557896908840) (lf 114908697043081) (lf 114908697043081)) (node (lf 11511308769138242388008) (lf 8265060179407863906358) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 106994141370981130044981282) (lf 1130534364192292972) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260675) (lf 8560226106682844512324) (lf 3260675) (lf 3260675))) (node (node (lf 1269899) (lf 954875280852942924) (lf 1269899) (lf 1269899)) (node (lf 17114325151) (lf 137997836812296) (lf 17114325151) (lf 17114325151)) (node (lf 15906726091) (lf 1153049057083326472) (lf 15906726091) (lf 15906726091)) (lf 3490133)) (node (node (lf 2751782921) (lf 8265042150715703230492) (lf 2751782921) (lf 2751782921)) (node (lf 1679437) (lf 1130537656821645332) (lf 1679437) (lf 1679437)) (node (lf 112434528969722038816768052) (lf 936830092259754004) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 117657408553027)))) (node (node (node (node (lf 729663413244969092) (lf 963856087936163868) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 11745452171) (lf 7822284265248361283614) (lf 11745452171) (lf 11745452171)) (node (lf 61028331806735) (lf 1130494776941264932) (lf 61028331806735) (lf 61028331806735)) (node (lf 9298276040563618382004) (lf 828744800714293270) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 9887797121270128132100) (lf 1144030862041055299) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 134702859460757) (lf 7379508371979579588652) (lf 134702859460757) (lf 134702859460757)) (node (lf 12691900407449987498068) (lf 1130533261996294212) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 2056427) (lf 8560226090190170095654) (lf 2056427) (lf 2056427))) (node (node (lf 117110136283283) (lf 864786795630952494) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564827) (lf 9150593972437638709312) (lf 1564827) (lf 1564827)) (node (lf 7852564549) (lf 8707529810309797806088) (lf 7852564549) (lf 7852564549)) (node (lf 3293463) (lf 1107999865461997648) (lf 3293463) (lf 3293463))) (node (node (lf 1843357) (lf 1135030261064368224) (lf 1843357) (lf 1843357)) (node (lf 117111478853765) (lf 882790748511567884) (lf 117111478853765) (lf 117111478853765)) (node (lf 1135037413930401964) (lf 8560226075896518934540) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3342697))) (node (node (node (lf 10000375941) (lf 109955995164712) (lf 10000375941) (lf 10000375941)) (node (lf 1062952877763625100) (lf 1135001672419213352) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 114912656949392) (lf 1107975678689460260) (lf 114912656949392) (lf 114912656949392)) (node (lf 140204444672183) (lf 1153055655092715542) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 6346382602072256233604) (lf 918820095554846748) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105015777091751) (lf 8264961095818015064110) (lf 105015777091751) (lf 105015777091751)) (node (lf 1024097) (lf 1098992668690514000) (lf 1024097) (lf 1024097)) (node (lf 141304358953199) (lf 8781532985775163473976) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10256777031044682629126) (lf 1116991673299042356) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953559221) (lf 1117015860944044110) (lf 12953559221) (lf 12953559221)) (node (lf 7047274535) (lf 7674593206973476683784) (lf 7047274535) (lf 7047274535)) (node (lf 3260711) (lf 140753058463832) (lf 3260711) (lf 3260711))) (node (node (lf 88255274378863047984037892) (lf 85767141785628) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 126458200129670) (lf 747682759824424974) (lf 126458200129670) (lf 126458200129670)) (node (lf 1144045712696983726) (lf 936826793724870670) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3375485))) (node (node (node (lf 10134610055) (lf 864786796906020910) (lf 10134610055) (lf 10134610055)) (node (lf 8781505959233624260750) (lf 864791188308672552) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135043605) (lf 1071947981182058534) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372058511608756486326) (lf 7674728330355460833316) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 6420178585566483398790) (lf 963857191340261406) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1515577) (lf 8265096207105371308084) (lf 1515577) (lf 1515577)) (node (lf 6510288977) (lf 17181925464) (lf 6510288977) (lf 6510288977)) (node (lf 141303956119745) (lf 8707908139066776682552) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 12416376981) (lf 954868683783176256) (lf 12416376981) (lf 12416376981)) (node (lf 8523341879) (lf 1130485978969063432) (lf 8523341879) (lf 8523341879)) (node (lf 8121032745) (lf 1153029265873731592) (lf 8121032745) (lf 8121032745)) (node (lf 3506497) (lf 9076870070726705397868) (lf 3506497) (lf 3506497))) (node (node (lf 88859811120685952352403462) (lf 7822239228152575868956) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15638077641) (lf 1130504671472320532) (lf 15638077641) (lf 15638077641)) (node (lf 16577880275) (lf 8707601874500905631764) (lf 16577880275) (lf 16577880275)) (lf 94567664214060))) (node (node (node (lf 110510650499205) (lf 918839888039215168) (lf 110510650499205) (lf 110510650499205)) (node (lf 16308953267) (lf 1144024264971190312) (lf 16308953267) (lf 16308953267)) (node (lf 16577650899) (lf 1062950677531951160) (lf 16577650899) (lf 16577650899)) (node (lf 141303956300009) (lf 9076843009546522525732) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1204243) (lf 138548129792040) (lf 1204243) (lf 1204243)) (node (lf 12953526455) (lf 7527172407557188288576) (lf 12953526455) (lf 12953526455)) (node (lf 1876131) (lf 1130538762238869612) (lf 1876131) (lf 1876131)) (node (lf 3547567) (lf 1044942872669519940) (lf 3547567) (lf 3547567))) (node (node (lf 103914386137229) (lf 1135019265948090444) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559225) (lf 1130533257969762312) (lf 12953559225) (lf 12953559225)) (node (lf 9224444023324234301610) (lf 1153052355618258952) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3178841)) (node (node (lf 57727112241161) (lf 9298077833243826683932) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551661581) (lf 747682760361295894) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905641320629) (lf 1062930883168370708) (lf 136905641320629) (lf 136905641320629)) (lf 138548129792067))))) (node (node (node (node (node (lf 90119) (lf 774704902311346204) (lf 90119) (lf 90119)) (node (lf 57728185999397) (lf 9298167905236374257692) (lf 57728185999397) (lf 57728185999397)) (node (lf 112713566560397) (lf 85222218203158) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104933028053) (lf 9076843000750429503508) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1006739467) (lf 1144019866924638272) (lf 1006739467) (lf 1006739467)) (node (lf 31339638464533) (lf 1117009263874179112) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553951382) (lf 1130537659237564472) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905641238713) (lf 1153055656032239652) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12013723795) (lf 864785696119324716) (lf 12013723795) (lf 12013723795)) (node (lf 16711688377) (lf 9298059838636526469184) (lf 16711688377) (lf 16711688377)) (node (lf 1925283) (lf 1130538762373087342) (lf 1925283) (lf 1925283)) (node (lf 3293449) (lf 9076843027138708570180) (lf 3293449) (lf 3293449))) (node (node (lf 12819095695) (lf 136349106503758) (lf 12819095695) (lf 12819095695)) (node (lf 1613893) (lf 1107970729612066824) (lf 1613893) (lf 1613893)) (node (lf 7315497005) (lf 6125057699778824273932) (lf 7315497005) (lf 7315497005)) (lf 3318163))) (node (node (node (lf 4630585349) (lf 1144000075715338268) (lf 4630585349) (lf 4630585349)) (node (lf 7315234853) (lf 9150539910550412492830) (lf 7315234853) (lf 7315234853)) (node (lf 44535523156041) (lf 936838892849070116) (lf 44535523156041) (lf 44535523156041)) (node (lf 69827109511255) (lf 936831191771381782) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 112710479093899) (lf 1135030259721961539) (lf 112710479093899) (lf 112710479093899)) (node (lf 9002839869819446395028) (lf 8265006130714777223212) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827019) (lf 1107993270875504708) (lf 1827019) (lf 1827019)) (node (lf 141304224653501) (lf 140748629147686) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14295408773) (lf 963865987433283630) (lf 14295408773) (lf 14295408773)) (node (lf 1400987) (lf 9298167929425630068808) (lf 1400987) (lf 1400987)) (node (lf 15638241477) (lf 8707538817509052563464) (lf 15638241477) (lf 15638241477)) (node (lf 3473695) (lf 9076843033735778336848) (lf 3473695) (lf 3473695))) (node (node (lf 1843393) (lf 6346391615862070296604) (lf 1843393) (lf 1843393)) (node (lf 954875284611965060) (lf 1130531059214909452) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 8523735119) (lf 8707529813608332689422) (lf 8523735119) (lf 8523735119)) (lf 3342709))) (node (node (node (lf 13221798021) (lf 783720904101576748) (lf 13221798021) (lf 13221798021)) (node (lf 61026049777679) (lf 954858784151683112) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309199059) (lf 1130504672680280102) (lf 16309199059) (lf 16309199059)) (node (lf 140204310421687) (lf 747687704002871332) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 7527046286980976582788) (lf 1116978479159509020) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 135801968418983) (lf 8265060175009817395246) (lf 135801968418983) (lf 135801968418983)) (node (lf 1024077) (lf 127553751547992) (lf 1024077) (lf 1024077)) (node (lf 9445881521099733975230) (lf 8707800052675719594040) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14429708439) (lf 918834389206007862) (lf 14429708439) (lf 14429708439)) (node (lf 12685058205) (lf 9371954912317672259668) (lf 12685058205) (lf 12685058205)) (node (lf 1908967) (lf 1153012773199069192) (lf 1908967) (lf 1908967)) (node (lf 3359031) (lf 1108019656671527000) (lf 3359031) (lf 3359031))) (node (node (lf 810742502000967812) (lf 1134992876326158364) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120437257) (lf 1044920335231418382) (lf 44535120437257) (lf 44535120437257)) (node (lf 909417) (lf 9076861011850404134926) (lf 909417) (lf 909417)) (lf 3408255))) (node (node (node (lf 1368199) (lf 954858784151855150) (lf 1368199) (lf 1368199)) (node (lf 532527) (lf 1116992771199516712) (lf 532527) (lf 532527)) (node (lf 134704470204565) (lf 1130538757541249062) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528440295513) (lf 936838888352776228) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 783713206178758790) (lf 95667175669800) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 66524816023607) (lf 7379562420672666271798) (lf 66524816023607) (lf 66524816023607)) (node (lf 17248821457) (lf 1099005862830047336) (lf 17248821457) (lf 17248821457)) (node (lf 1157564758855778496) (lf 8781713129760258621496) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1515669) (lf 1144019868133081152) (lf 1515669) (lf 1515669)) (node (lf 12953575599) (lf 828747552714588168) (lf 12953575599) (lf 12953575599)) (node (lf 1117020816129425608) (lf 1153035862943596552) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3227973) (lf 1153055660998295662) (lf 3227973) (lf 3227973))) (node (node (lf 1035927981061849222) (lf 864776895597117468) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595131529) (lf 85222083985428) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727329415221) (lf 7231952420594004721684) (lf 68727329415221) (lf 68727329415221)) (lf 105564056191040)))) (node (node (node (node (lf 1204357) (lf 819740898585133084) (lf 1204357) (lf 1204357)) (node (lf 7046766601) (lf 783713199668396062) (lf 7046766601) (lf 7046766601)) (node (lf 130306155323533) (lf 1062934734277804054) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905641074869) (lf 7231862349700968775702) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 11476787339) (lf 1135019267223158860) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593337364) (lf 1135030259721961512) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287348809) (lf 936856485035114564) (lf 53332287348809) (lf 53332287348809)) (node (lf 1153058410315284664) (lf 8560118003799113007142) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 46732801187861) (lf 954857688666898476) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564861) (lf 9150503900445091135552) (lf 1564861) (lf 1564861)) (node (lf 7315726437) (lf 1130538762775740532) (lf 7315726437) (lf 7315726437)) (node (lf 3162383) (lf 1153051260133146692) (lf 3162383) (lf 3162383))) (node (node (lf 15100797085) (lf 1135023663994601556) (lf 15100797085) (lf 15100797085)) (node (lf 97926681079912863791333380) (lf 698136016963354636) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 139104127590605) (lf 1153011673955860492) (lf 139104127590605) (lf 139104127590605)) (lf 3539297))) (node (node (node (lf 2483200005) (lf 94568939094056) (lf 2483200005) (lf 2483200005)) (node (lf 130303739125925) (lf 810742494416699432) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436448841) (lf 1044925283906158628) (lf 5436448841) (lf 5436448841)) (node (lf 113039213253971786519593046) (lf 1107967979624792086) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 95118293082253) (lf 85771570970652) (lf 95118293082253) (lf 95118293082253)) (node (lf 31339772698647) (lf 9298059827641410191404) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056403) (lf 138002668650576) (lf 2056403) (lf 2056403)) (node (lf 1153060609606910140) (lf 9076861025044543668262) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 117110136348821) (lf 1144009972528431150) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362575925) (lf 9298122895628379537484) (lf 4362575925) (lf 4362575925)) (node (lf 15906676901) (lf 7674584199774221926408) (lf 15906676901) (lf 15906676901)) (node (lf 3195173) (lf 1153051260938453072) (lf 3195173) (lf 3195173))) (node (node (lf 1351843) (lf 774704900767809564) (lf 1351843) (lf 1351843)) (node (lf 15503909065) (lf 1130534357749841932) (lf 15503909065) (lf 15503909065)) (node (lf 140203773485231) (lf 1153011674090078222) (lf 140203773485231) (lf 140203773485231)) (lf 3309943))) (node (node (node (lf 2617319431) (lf 918828892922937388) (lf 2617319431) (lf 2617319431)) (node (lf 131403384938639) (lf 1144009971319816232) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309182611) (lf 1130517866820010022) (lf 16309182611) (lf 16309182611)) (node (lf 140204310192311) (lf 1153012775078117412) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 43433863667727) (lf 774706006990356510) (lf 43433863667727) (lf 43433863667727)) (node (lf 135801968320663) (lf 9150593962542034059310) (lf 135801968320663) (lf 135801968320663)) (node (lf 17114603743) (lf 130852286480472) (lf 17114603743) (lf 17114603743)) (node (lf 141304359002337) (lf 1153035866164822072) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 118208171532435) (lf 1008906381753581622) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980091037) (lf 9372063005305799114848) (lf 16980091037) (lf 16980091037)) (node (lf 16040911015) (lf 8707691939896383438856) (lf 16040911015) (lf 16040911015)) (node (lf 3277113) (lf 9003074085033454960744) (lf 3277113) (lf 3277113))) (node (node (lf 8412526040113556504708) (lf 7527046286976412385308) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333810761) (lf 1130534357884059662) (lf 57730333810761) (lf 57730333810761)) (node (lf 893009) (lf 7674521155976508391444) (lf 893009) (lf 893009)) (lf 3539327))) (node (node (node (lf 9740205152082650513412) (lf 1008905279020490804) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 532521) (lf 1116998268757737512) (lf 532521) (lf 532521)) (node (lf 1098995421161226388) (lf 1130511270958104632) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 66528306077753) (lf 9002947946860493013028) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 114908697059465) (lf 109960827043880) (lf 114908697059465) (lf 114908697059465)) (node (lf 66524279119913) (lf 9298023804341949300790) (lf 66524279119913) (lf 66524279119913)) (node (lf 827427) (lf 140753058881640) (lf 827427) (lf 827427)) (node (lf 3195139) (lf 9076897063737167347768) (lf 3195139) (lf 3195139))) (node (node (lf 1286299) (lf 1008916277358231624) (lf 1286299) (lf 1286299)) (node (lf 17114325175) (lf 936833943771676680) (lf 17114325175) (lf 17114325175)) (node (lf 136355080093896) (lf 8707908112678497615880) (lf 136355080093896) (lf 136355080093896)) (lf 3359055)) (node (node (lf 22542605918217) (lf 9150449837458353291292) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758980235) (lf 1062934734143586324) (lf 13758980235) (lf 13758980235)) (node (lf 68727329169461) (lf 7674728321559367811092) (lf 68727329169461) (lf 68727329169461)) (lf 112159850332227)))) (node (node (node (node (lf 1335431) (lf 918820090991370268) (lf 1335431) (lf 1335431)) (node (lf 11745468587) (lf 8264925058224903012382) (lf 11745468587) (lf 11745468587)) (node (lf 1062963875027697804) (lf 140747891458070) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 134705544077493) (lf 8560036930209727168534) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1155085) (lf 1008922871206674499) (lf 1155085) (lf 1155085)) (node (lf 101716973625493) (lf 783720898397323308) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769429) (lf 1044942876092203076) (lf 66526963769429) (lf 66526963769429)) (node (lf 2072827) (lf 8707745999584586399782) (lf 2072827) (lf 2072827))) (node (node (lf 10537312403) (lf 1135001673762045996) (lf 10537312403) (lf 10537312403)) (node (lf 2056381) (lf 9150539929242110165056) (lf 2056381) (lf 2056381)) (node (lf 7852630117) (lf 140754334695542) (lf 7852630117) (lf 7852630117)) (node (lf 3162391) (lf 1062963868517204048) (lf 3162391) (lf 3162391))) (node (node (lf 12953313425) (lf 1135024763506229334) (lf 12953313425) (lf 12953313425)) (node (lf 125907840344261) (lf 1130493675819008012) (lf 125907840344261) (lf 125907840344261)) (node (lf 1135037413930598604) (lf 882782498684698636) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3211625))) (node (node (node (lf 10000343173) (lf 100066497314856) (lf 10000343173) (lf 10000343173)) (node (lf 1062944631225090188) (lf 963864884028997672) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085556937) (lf 1071946881670430756) (lf 123709085556937) (lf 123709085556937)) (node (lf 136905775538359) (lf 9076861016248450646038) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 112710479093893) (lf 819740903752515612) (lf 112710479093893) (lf 112710479093893)) (node (lf 93696104730989123407855654) (lf 9298113870836938735660) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1126021966727823514) (lf 1130533262801600592) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 210015244697662) (lf 7674728341350577111096) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 30238650327059) (lf 98965710815284) (lf 30238650327059) (lf 30238650327059)) (node (lf 4094074909) (lf 9298276018015710412876) (lf 4094074909) (lf 4094074909)) (node (lf 1892455) (lf 9002749773083725561864) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 1071984262045827160) (lf 3326245) (lf 3326245))) (node (node (lf 1351717) (lf 864776894657396764) (lf 1351717) (lf 1351717)) (node (lf 15436792008) (lf 698139315632504846) (lf 15436792008) (lf 15436792008)) (node (lf 131407344877742) (lf 1153022669206519822) (lf 131407344877742) (lf 131407344877742)) (lf 3506553))) (node (node (node (lf 9597689991) (lf 1116987276527599660) (lf 9597689991) (lf 9597689991)) (node (lf 1071952929991475342) (lf 1008905279020367912) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327403610181) (lf 1130531060959739942) (lf 64327403610181) (lf 64327403610181)) (node (lf 9372063017957968232630) (lf 8560118002699601379364) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 96216999387271) (lf 864777999537930270) (lf 96216999387271) (lf 96216999387271)) (node (lf 9076626847213796245654) (lf 8265006135112823734324) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17114587295) (lf 135250333057112) (lf 17114587295) (lf 17114587295)) (node (lf 141304358772929) (lf 1098979471933505592) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 118209782145159) (lf 900825488254632000) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362592287) (lf 698139315229851656) (lf 4362592287) (lf 4362592287)) (node (lf 1908841) (lf 8560172030501967134728) (lf 1908841) (lf 1908841)) (node (lf 3375425) (lf 9076897090125446414440) (lf 3375425) (lf 3375425))) (node (node (lf 88858040197222780681601030) (lf 7084333436405832597532) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027399365) (lf 738675560972320788) (lf 14027399365) (lf 14027399365)) (node (lf 16577896691) (lf 7231862348601457147924) (lf 16577896691) (lf 16577896691)) (lf 10939924520))) (node (node (node (lf 9731907719) (lf 1116992771199623222) (lf 9731907719) (lf 9731907719)) (node (lf 12148170899) (lf 1008916274136809512) (lf 12148170899) (lf 12148170899)) (node (lf 188024407916631) (lf 138001058037816) (lf 188024407916631) (lf 188024407916631)) (node (lf 13872496543862660726840) (lf 1062939679261392932) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14026940557) (lf 117657408553000) (lf 14026940557) (lf 14026940557)) (node (lf 106115288719541) (lf 9150539923744552026166) (lf 106115288719541) (lf 106115288719541)) (node (lf 1892581) (lf 1099008061853302892) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 8707800059272789360708) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 963882480107700300) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 1044920334828765192) (lf 1581121) (lf 1581121)) (node (lf 15906726059) (lf 9003074032256896827400) (lf 15906726059) (lf 15906726059)) (lf 3424599)) (node (node (lf 7046766631) (lf 9298059818845317169180) (lf 7046766631) (lf 7046766631)) (node (lf 59928820162629) (lf 1107970730417373204) (lf 59928820162629) (lf 59928820162629)) (node (lf 112434676557187076642734132) (lf 8560226080294565445652) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 123154966773827)))) (node (node (node (node (lf 1089541) (lf 1008892084880957468) (lf 1089541) (lf 1089541)) (node (lf 15772016811) (lf 8265006123018195828766) (lf 15772016811) (lf 15772016811)) (node (lf 183625824469071) (lf 828752501791981604) (lf 183625824469071) (lf 183625824469071)) (node (lf 9150688575524852891828) (lf 1153022669743390742) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 86321394720907) (lf 1008923970718318659) (lf 86321394720907) (lf 86321394720907)) (node (lf 134702322458773) (lf 7527082324569524437036) (lf 134702322458773) (lf 134702322458773)) (node (lf 12691900403601495457864) (lf 1071964473856475204) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 2072701) (lf 8707800042780114944038) (lf 2072701) (lf 2072701))) (node (node (lf 10537312389) (lf 900815592649981998) (lf 10537312389) (lf 10537312389)) (node (lf 2056383) (lf 9298167925027583557696) (lf 2056383) (lf 2056383)) (node (lf 7852564517) (lf 1153002877594271752) (lf 7852564517) (lf 7852564517)) (node (lf 3326231) (lf 140751447720016) (lf 3326231) (lf 3326231))) (node (node (lf 12953297041) (lf 1144037460319125600) (lf 12953297041) (lf 12953297041)) (node (lf 125908377247941) (lf 936833944040112140) (lf 125908377247941) (lf 125908377247941)) (node (lf 9298226494919463764140) (lf 1062926485121859596) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3285391))) (node (node (node (lf 11074117765) (lf 112161125400616) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 819750793317302312) (lf 1433647) (lf 1433647)) (node (lf 123159329734800) (lf 1130538757407031332) (lf 123159329734800) (lf 123159329734800)) (node (lf 136905775440087) (lf 1153056754604359702) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 7526974222789667537028) (lf 85771571281948) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 135802505339063) (lf 8265006131814288850990) (lf 135802505339063) (lf 135802505339063)) (node (lf 794653) (lf 1130537660848177232) (lf 794653) (lf 794653)) (node (lf 141304358953151) (lf 9076680890955053170744) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10256777044238822162438) (lf 1135006071808557108) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953559213) (lf 1144037459110920270) (lf 12953559213) (lf 12953559213)) (node (lf 7449927719) (lf 747672310840082440) (lf 7449927719) (lf 7449927719)) (node (lf 3309863) (lf 1071986461069115480) (lf 3309863) (lf 3309863))) (node (node (lf 88255274414891845003001860) (lf 954848888546983964) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15436791942) (lf 828747553117241358) (lf 15436791942) (lf 15436791942)) (node (lf 7449976937) (lf 1153035863346249742) (lf 7449976937) (lf 7449976937)) (lf 3416479))) (node (node (node (lf 11208351879) (lf 900815587817930787) (lf 11208351879) (lf 11208351879)) (node (lf 3154485289) (lf 900819985864507432) (lf 3154485289) (lf 3154485289)) (node (lf 12544308436063486509076) (lf 1130534359494672422) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2039929) (lf 8560172045895129923620) (lf 2039929) (lf 2039929))) (node (node (lf 711647915559436422) (lf 1008893187614048286) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 35737953558581) (lf 9150539922645040398388) (lf 35737953558581) (lf 35737953558581)) (node (lf 193520556769360) (lf 1062977065811017832) (lf 193520556769360) (lf 193520556769360)) (node (lf 1157564759124410592) (lf 8781695115361749106744) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 1237129) (lf 963875883037933632) (lf 1237129) (lf 1237129)) (node (lf 4228243487) (lf 738675560167014408) (lf 4228243487) (lf 4228243487)) (node (lf 7047028777) (lf 936823495189987336) (lf 7047028777) (lf 7047028777)) (node (lf 3522881) (lf 1153052362329145452) (lf 3522881) (lf 3522881))) (node (node (lf 100617059360903) (lf 8264961085922410414108) (lf 100617059360903) (lf 100617059360903)) (node (lf 14027399305) (lf 882790749048438804) (lf 14027399305) (lf 14027399305)) (node (lf 16577880243) (lf 7231871355800711905300) (lf 16577880243) (lf 16577880243)) (lf 95668451541038))) (node (node (node (lf 13490004101) (lf 954868679756505152) (lf 13490004101) (lf 13490004101)) (node (lf 16308920467) (lf 954875276826345512) (lf 16308920467) (lf 16308920467)) (node (lf 14430134423) (lf 1130533261190987832) (lf 14430134423) (lf 14430134423)) (node (lf 141303956299961) (lf 1153049058962374692) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1543675923) (lf 139647641436200) (lf 1543675923) (lf 1543675923)) (node (lf 16711622839) (lf 900825483825446976) (lf 16711622839) (lf 16711622839)) (node (lf 1925351) (lf 140754334613612) (lf 1925351) (lf 1925351)) (node (lf 3178761) (lf 1062957271447437380) (lf 3178761) (lf 3178761))) (node (node (lf 846763051944411276) (lf 1144026465202847820) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 17248559293) (lf 1071941932593037320) (lf 17248559293) (lf 17248559293)) (node (lf 1941613) (lf 1153055654153191432) (lf 1941613) (lf 1941613)) (lf 3211609)) (node (node (lf 3825541157) (lf 954848888547295260) (lf 3825541157) (lf 3825541157)) (node (lf 114912724082885) (lf 1130494776001740822) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104664576213) (lf 1071938082557329428) (lf 139104664576213) (lf 139104664576213)) (lf 139647641436227))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 783715955829489692) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 9371954881531346681884) (lf 57727112224777) (lf 57727112224777)) (node (lf 130305886871693) (lf 137998776336406) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104933028021) (lf 1153049057888632852) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9597722763) (lf 954875276826345539) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864357) (lf 1135023662652096552) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332287348821) (lf 1130538758749208632) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303956185273) (lf 7231952430489609371686) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 7748434236364146507923) (lf 900814493138354220) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1116998273120780468) (lf 9371846814931498893376) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1990819) (lf 140753461534830) (lf 1990819) (lf 1990819)) (node (lf 3326217) (lf 1153049061109858372) (lf 3326217) (lf 3326217))) (node (node (lf 8191210140077751713934) (lf 139647641436238) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 46734412161093) (lf 1130538755527983112) (lf 46734412161093) (lf 46734412161093)) (node (lf 139104127639757) (lf 7231862344203410636812) (lf 139104127639757) (lf 139104127639757)) (lf 3375457))) (node (node (node (lf 1409392645) (lf 774708756708950046) (lf 1409392645) (lf 1409392645)) (node (lf 7315234829) (lf 9150548917749667250206) (lf 7315234829) (lf 7315234829)) (node (lf 5436465229) (lf 1130517866685792292) (lf 5436465229) (lf 5436465229)) (node (lf 69827109511223) (lf 1153035863883120662) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 112711552835723) (lf 1144037459110920259) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002857884217955877012) (lf 9298023798844391161900) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056415) (lf 140750642962500) (lf 2056415) (lf 2056415)) (node (lf 1153060609606975724) (lf 8707908129171172032550) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14295670933) (lf 1008901983707070510) (lf 14295670933) (lf 14295670933)) (node (lf 2056363) (lf 1008918473160114252) (lf 2056363) (lf 2056363)) (node (lf 15638241445) (lf 1153003977105915912) (lf 15638241445) (lf 15638241445)) (node (lf 3490079) (lf 1153049061915164752) (lf 3490079) (lf 3490079))) (node (node (lf 1008911880251736208) (lf 7084261378811794538524) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1026932878649892996) (lf 1062934733606715404) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8523735087) (lf 1153003977508569102) (lf 8523735087) (lf 8523735087)) (lf 3162487))) (node (node (node (lf 1105927) (lf 810742501865848876) (lf 1105927) (lf 1105927)) (node (lf 131403384971431) (lf 963865983540641832) (lf 131403384971431) (lf 131403384971431)) (node (lf 14295916691) (lf 882796796832153638) (lf 14295916691) (lf 14295916691)) (node (lf 135805995245751) (lf 8560036937906308562980) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1171471) (lf 1134992877669023772) (lf 1171471) (lf 1171471)) (node (lf 135801968418967) (lf 1008901980485697582) (lf 135801968418967) (lf 135801968418967)) (node (lf 630813) (lf 138004279394392) (lf 630813) (lf 630813)) (node (lf 9445881521099197104318) (lf 8781587028970692018232) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12282159239) (lf 100065222443062) (lf 12282159239) (lf 12282159239)) (node (lf 16980091061) (lf 9372062998708729348180) (lf 16980091061) (lf 16980091061)) (node (lf 15638257831) (lf 7674674271766769500168) (lf 15638257831) (lf 15638257831)) (node (lf 3424567) (lf 140753863868504) (lf 3424567) (lf 3424567))) (node (node (lf 1026919682631049378) (lf 1144000075715117084) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57730333745221) (lf 1130531059349127182) (lf 57730333745221) (lf 57730333745221)) (node (lf 909393) (lf 1153052356020912142) (lf 909393) (lf 909393)) (lf 3441023))) (node (node (node (lf 1122313) (lf 1135002771931029550) (lf 1122313) (lf 1122313)) (node (lf 4362444841) (lf 900825483422728232) (lf 4362444841) (lf 4362444841)) (node (lf 134154714497220) (lf 140748629696550) (lf 134154714497220) (lf 134154714497220)) (node (lf 66528440295481) (lf 8560226089090658467876) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 9731956877) (lf 98965710602280) (lf 9731956877) (lf 9731956877)) (node (lf 66524279136297) (lf 7527136373262611120182) (lf 66524279136297) (lf 66524279136297)) (node (lf 140752589668560) (lf 1130537662458789992) (lf 140752589668560) (lf 140752589668560)) (node (lf 1157563659344150720) (lf 9076861034940148318264) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 12416360585) (lf 918844284810657864) (lf 12416360585) (lf 12416360585)) (node (lf 17114341567) (lf 1130504670667014152) (lf 17114341567) (lf 17114341567)) (node (lf 136355080093924) (lf 1044909887320686600) (lf 136355080093924) (lf 136355080093924)) (node (lf 3260741) (lf 1153056760509939822) (lf 3260741) (lf 3260741))) (node (node (lf 8486322024707295297670) (lf 7822284264148849655836) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107132035209) (lf 137998642118676) (lf 128107132035209) (lf 128107132035209)) (node (lf 68727597867093) (lf 7674674278363839266836) (lf 68727597867093) (lf 68727597867093)) (lf 105562780491840)))) (node (node (node (node (lf 1335429) (lf 864780749122306076) (lf 1335429) (lf 1335429)) (node (lf 57728185999369) (lf 900806791724859422) (lf 57728185999369) (lf 57728185999369)) (node (lf 130305886822541) (lf 1071941933532561430) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104664461525) (lf 7674584207470803320854) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 13624270987) (lf 1144026463994478659) (lf 13624270987) (lf 13624270987)) (node (lf 101716973740197) (lf 1144037459110920232) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526963769431) (lf 1130517868833275972) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121531563521933496) (lf 8707691956389057855526) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10182981059645553156114) (lf 963864887921655852) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1548467) (lf 9298077853035035983936) (lf 1548467) (lf 1548467)) (node (lf 7852597349) (lf 140753864188020) (lf 7852597349) (lf 7852597349)) (node (lf 3178773) (lf 1153055658179723332) (lf 3178773) (lf 3178773))) (node (node (lf 1302673) (lf 1144030863249358932) (lf 1302673) (lf 1302673)) (node (lf 97926681115941660810297348) (lf 698139315498287116) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 139104127590573) (lf 7674593209172499939340) (lf 139104127590573) (lf 139104127590573)) (lf 3162467))) (node (node (node (lf 4630683653) (lf 95668450738216) (lf 4630683653) (lf 4630683653)) (node (lf 130303739076749) (lf 900814488306286632) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223437) (lf 1130531060825522212) (lf 6510223437) (lf 6510223437)) (node (lf 113038991888536552793096246) (lf 140747555405846) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 112710479126669) (lf 774704907478728732) (lf 112710479126669) (lf 112710479126669)) (node (lf 65424767508519) (lf 7822338316140471222316) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728667) (lf 1044949473161969744) (lf 1728667) (lf 1728667)) (node (lf 1139548161054703804) (lf 1153051258119880742) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 117110136283269) (lf 819754097892048948) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362575917) (lf 9150593979034708475980) (lf 4362575917) (lf 4362575917)) (node (lf 16443547845) (lf 738665111585325064) (lf 16443547845) (lf 16443547845)) (node (lf 3227941) (lf 1153055658985029712) (lf 3227941) (lf 3227941))) (node (node (lf 1368227) (lf 783712100156768284) (lf 1368227) (lf 1368227)) (node (lf 14430052487) (lf 1098963530625744908) (lf 14430052487) (lf 14430052487)) (node (lf 140203773452463) (lf 1153012773601722382) (lf 140203773452463) (lf 140203773452463)) (lf 3342711))) (node (node (node (lf 1543626759) (lf 94568939372588) (lf 1543626759) (lf 1543626759)) (node (lf 131404458745999) (lf 819754091852234792) (lf 131404458745999) (lf 131404458745999)) (node (lf 1089988771796639890) (lf 91269867700262) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 135805189939383) (lf 7231952429390097743908) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 9961448981879698046982) (lf 783713206245113886) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 7010591510958326464662) (lf 9298167915131978907694) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101321375) (lf 138004682096728) (lf 15101321375) (lf 15101321375)) (node (lf 141304359002305) (lf 1044936275599753272) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 118209782145171) (lf 1116992772810670134) (lf 118209782145171) (lf 118209782145171)) (node (lf 9298023808193998979228) (lf 698134917183275016) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 2023655) (lf 1153022668803866632) (lf 2023655) (lf 2023655)) (node (lf 3309881) (lf 9076861061328427384936) (lf 3309881) (lf 3309881))) (node (node (lf 1368103) (lf 7822194192156302082076) (lf 1368103) (lf 1368103)) (node (lf 48933703852041) (lf 1098963530759962638) (lf 48933703852041) (lf 48933703852041)) (node (lf 860241) (lf 8559964871516177481748) (lf 860241) (lf 860241)) (lf 89620667826204))) (node (node (node (lf 9740205152082650513412) (lf 1116991674574110772) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1369129474180087848) (lf 918844280247222312) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 134154714382484) (lf 936849887965347896) (lf 134154714382484) (lf 134154714382484)) (node (lf 66528305946681) (lf 9076734923155465437220) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14026940559) (lf 112159850332200) (lf 14026940559) (lf 14026940559)) (node (lf 66524816023593) (lf 7896107283534492270646) (lf 66524816023593) (lf 66524816023593)) (node (lf 942183) (lf 140754334580840) (lf 942183) (lf 942183)) (node (lf 3219847) (lf 1153055657374416952) (lf 3219847) (lf 3219847))) (node (node (lf 1302683) (lf 1117002668415320136) (lf 1302683) (lf 1302683)) (node (lf 12819226783) (lf 1130517864806744072) (lf 12819226783) (lf 12819226783)) (node (lf 136355080077512) (lf 8781695088973470040072) (lf 136355080077512) (lf 136355080077512)) (lf 3457359)) (node (node (lf 57727112241189) (lf 9298023790048298139676) (lf 57727112241189) (lf 57727112241189)) (node (lf 15772246155) (lf 1071941933398343700) (lf 15772246155) (lf 15772246155)) (node (lf 112434676557187077582389300) (lf 8560172037099036901396) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 9664315459)))) (node (node (node (node (lf 1204363) (lf 85767142006812) (lf 1204363) (lf 1204363)) (node (lf 11611234443) (lf 7379562407478526738462) (lf 11611234443) (lf 11611234443)) (node (lf 1062962225558880396) (lf 140754333909014) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9298276040563618513108) (lf 1153012774138593302) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 42334217805837) (lf 1117009263874179139) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702591025317) (lf 9371729710346070769708) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526963769417) (lf 1130531062973005892) (lf 66526963769417) (lf 66526963769417)) (node (lf 2089211) (lf 1153029267886997542) (lf 2089211) (lf 2089211))) (node (node (lf 12147925139) (lf 1144008873016803372) (lf 12147925139) (lf 12147925139)) (node (lf 1564851) (lf 9298113881832055013440) (lf 1564851) (lf 1564851)) (node (lf 7315693637) (lf 7674476113383164837896) (lf 7315693637) (lf 7315693637)) (node (lf 3211543) (lf 1071971067906162768) (lf 3211543) (lf 3211543))) (node (node (lf 1286289) (lf 1144031962760986710) (lf 1286289) (lf 1286289)) (node (lf 112713432342661) (lf 747682759690207244) (lf 112713432342661) (lf 112713432342661)) (node (lf 1135037413930598572) (lf 8560172032700990390284) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3260777))) (node (node (node (lf 11074084997) (lf 105564055535656) (lf 11074084997) (lf 11074084997)) (node (lf 1062952877763674252) (lf 1008900880973791272) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 114912724066449) (lf 1098968479434702884) (lf 114912724066449) (lf 114912724066449)) (node (lf 140204444672231) (lf 1153051257046138902) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 112711552835717) (lf 864776900026302492) (lf 112711552835717) (lf 112711552835717)) (node (lf 93696104730989123407855638) (lf 9150548925446248644652) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 794709) (lf 1071971070926241872) (lf 794709) (lf 794709)) (node (lf 210015244632126) (lf 8560172056890246201400) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 47832447049751) (lf 954862086713409588) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107765) (lf 1117009263874179150) (lf 8389107765) (lf 8389107765)) (node (lf 7449944167) (lf 1153011673687425032) (lf 7449944167) (lf 7449944167)) (node (lf 3162407) (lf 1099005860212703320) (lf 3162407) (lf 3162407))) (node (node (lf 29140078370853) (lf 900805692213231644) (lf 29140078370853) (lf 29140078370853)) (node (lf 14362935430) (lf 698140415144149006) (lf 14362935430) (lf 14362935430)) (node (lf 139654017663150) (lf 8560172033800502018062) (lf 139654017663150) (lf 139654017663150)) (lf 3187075))) (node (node (node (lf 11208302727) (lf 1135001675037114412) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664260750) (lf 1116991671687872552) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48933972254741) (lf 1062940781927301158) (lf 48933972254741) (lf 48933972254741)) (node (lf 9150697582724241866934) (lf 8707691955289546227748) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 96217938911371) (lf 918821195066474526) (lf 96217938911371) (lf 96217938911371)) (node (lf 9076653869361651826838) (lf 9298023803242437673012) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1144037465621446814) (lf 138005219033176) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 141304224751841) (lf 1107986671322464312) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 7896026205551422750854) (lf 918839886764146752) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8523358271) (lf 1130484879457419272) (lf 8523358271) (lf 8523358271)) (node (lf 7047258153) (lf 8707745983091911983112) (lf 7047258153) (lf 7047258153)) (node (lf 3408193) (lf 1153055660595642472) (lf 3408193) (lf 3408193))) (node (node (lf 88859811084653856798556166) (lf 8264925057125391384604) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012101) (lf 1130493676355878932) (lf 15638012101) (lf 15638012101)) (node (lf 16443662547) (lf 7674584206371291693076) (lf 16443662547) (lf 16443662547)) (lf 9664225320))) (node (node (node (lf 13490004103) (lf 900825483422728227) (lf 13490004103) (lf 13490004103)) (node (lf 16308936883) (lf 1117002666804314152) (lf 16308936883) (lf 16308936883)) (node (lf 188022394642454) (lf 1044936279022436408) (lf 188022394642454) (lf 188022394642454)) (node (lf 141303956300021) (lf 140748494929956) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 14026940553) (lf 123154966773800) (lf 14026940553) (lf 14026940553)) (node (lf 12416639157) (lf 9150548930943806783542) (lf 12416639157) (lf 12416639157)) (node (lf 1925349) (lf 1130537662727225452) (lf 1925349) (lf 1925349)) (node (lf 3449251) (lf 9002947964452679057476) (lf 3449251) (lf 3449251))) (node (node (lf 1279055281468375052) (lf 1008918476381487180) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1441187619047702584) (lf 1130531058946473992) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040943819) (lf 9076861008551869251592) (lf 16040943819) (lf 16040943819)) (lf 3490135)) (node (node (lf 31338833174537) (lf 7822338307344378200092) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535388872717) (lf 140754333892628) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104933028083) (lf 8707800032884510294036) (lf 139104933028083) (lf 139104933028083)) (lf 136349106503747)))) (node (node (node (node (lf 872488965) (lf 1116978477548462108) (lf 872488965) (lf 872488965)) (node (lf 15771984011) (lf 8265060166213724373022) (lf 15771984011) (lf 15771984011)) (node (lf 183623811194894) (lf 1130504672546062372) (lf 183623811194894) (lf 183623811194894)) (node (lf 9298262528114529304756) (lf 8560172038198548529174) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 95117487743115) (lf 1117010363385823299) (lf 95117487743115) (lf 95117487743115)) (node (lf 6936804533563976614036) (lf 7822230229749414133804) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12691900407449987498056) (lf 1130534361507938372) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1711436585663037500) (lf 1044926379995103270) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 12147990677) (lf 918829991159496750) (lf 12147990677) (lf 12147990677)) (node (lf 1466539) (lf 9371954901322555981888) (lf 1466539) (lf 1466539)) (node (lf 6778560549) (lf 7231799291609604079624) (lf 6778560549) (lf 6778560549)) (node (lf 3391773) (lf 8707908152260916215888) (lf 3391773) (lf 3391773))) (node (node (lf 15101075613) (lf 1135043455203901560) (lf 15101075613) (lf 15101075613)) (node (lf 117111747289221) (lf 85221547114508) (lf 117111747289221) (lf 117111747289221)) (node (lf 1135037413527748780) (lf 140746884317196) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3457393))) (node (node (node (lf 13221601413) (lf 123156241842216) (lf 13221601413) (lf 13221601413)) (node (lf 3154436111) (lf 900815587817930792) (lf 3154436111) (lf 3154436111)) (node (lf 123159329702032) (lf 140748495478820) (lf 123159329702032) (lf 123159329702032)) (node (lf 136905775440055) (lf 6789149506826970382372) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 7527046280383705464964) (lf 954848892573876252) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101717107859607) (lf 9298023799943902789678) (lf 101717107859607) (lf 101717107859607)) (node (lf 696397) (lf 1130538760359821392) (lf 696397) (lf 696397)) (node (lf 141304358887615) (lf 1153029269094957112) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12282159251) (lf 1144013271063314484) (lf 12282159251) (lf 12282159251)) (node (lf 12953559197) (lf 9371909876321398472788) (lf 12953559197) (lf 12953559197)) (node (lf 7986798631) (lf 8560036922513145774088) (lf 7986798631) (lf 7986798631)) (node (lf 3326247) (lf 1108015258624950360) (lf 3326247) (lf 3326247))) (node (node (lf 88255274414894044026257412) (lf 963856087935942684) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1646665) (lf 882790748645785614) (lf 1646665) (lf 1646665)) (node (lf 7449976913) (lf 1044913185855569934) (lf 7449976913) (lf 7449976913)) (lf 3539325))) (node (node (node (lf 1171591) (lf 900815593925050414) (lf 1171591) (lf 1171591)) (node (lf 4362461229) (lf 954863182198259752) (lf 4362461229) (lf 4362461229)) (node (lf 134704470319301) (lf 1098969578946330662) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528440393833) (lf 8707745998485074772004) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 783705509597364358) (lf 1116979578671136798) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 31339772813353) (lf 9298113875234985246772) (lf 31339772813353) (lf 31339772813353)) (node (lf 141302345490641) (lf 1130533264412213352) (lf 141302345490641) (lf 141302345490641)) (node (lf 1157564759124410560) (lf 9003056044246666379320) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 1515671) (lf 1008911879311720512) (lf 1515671) (lf 1515671)) (node (lf 8523341871) (lf 1130493675550572552) (lf 8523341871) (lf 8523341871)) (node (lf 108807751456828358694338600) (lf 8560226073697495678984) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3547567) (lf 9076897092324469669996) (lf 3547567) (lf 3547567))) (node (node (lf 127005875364007) (lf 9297978754052024352796) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638012041) (lf 1130511268542185492) (lf 15638012041) (lf 15638012041)) (node (lf 16309182643) (lf 7674593213570546450452) (lf 16309182643) (lf 16309182643)) (lf 98966986424372))) (node (node (node (lf 13490069641) (lf 1008911876090257472) (lf 13490069641) (lf 13490069641)) (node (lf 8929043885775664726162) (lf 1008918473160097832) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16577716439) (lf 1071957876786708536) (lf 16577716439) (lf 16577716439)) (node (lf 136905775456441) (lf 9076861023945032040484) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10134659219) (lf 783720902826508332) (lf 10134659219) (lf 10134659219)) (node (lf 12953526453) (lf 7822320312737077985344) (lf 12953526453) (lf 12953526453)) (node (lf 1990887) (lf 1099009161364930670) (lf 1990887) (lf 1990887)) (node (lf 3211529) (lf 140750642413636) (lf 3211529) (lf 3211529))) (node (node (lf 1302559) (lf 116557896908878) (lf 1302559) (lf 1302559)) (node (lf 17248559289) (lf 1130534357481406472) (lf 17248559289) (lf 17248559289)) (node (lf 8389501035) (lf 1153056753664835592) (lf 8389501035) (lf 8389501035)) (lf 3277145)) (node (node (lf 2751766537) (lf 8265096193911231774748) (lf 2751766537) (lf 2751766537)) (node (lf 130306155323595) (lf 1130504671606538262) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104664576181) (lf 140747421188116) (lf 139104664576181) (lf 139104664576181)) (lf 711654507528044572))))))
set_option maxRecDepth 524288 in
private def p28101 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cc22883fb1bae1c146c480ff0f0a00ec3a7801b05e20224140832b214705ec09850a18556399402580710dfe1c1c38286fd0f721d4c3c287b70ec61e0c3a7871505e20a0484c909f1cde11cc24f509f8a8a190484ec679077639b41eb8e5b2137009483d50998096399416d80672132396c1c18025071e0e3432c845108ae0fec7378dd71b1211cc01d813d01f605e40985099826615141eb83bb12de11c40b5849d027a065c021845101f604c232cc025071e41ec2288e6d0a461962845ce65035e1514334866f1cde39b429185d50a1239bc2a28c27184a0ef423d847f096a15dc845509787ae396a84ac1ab0a7e0acc0ec50938a8e3faa848c1ab055a41e60ec90790e6d423e11f81d695130bf4544508d849a39aa845c5c11cd5127e24e84b7093d4226021816aa10f19ec73850858caa195c2a48ffca107129420850818a1a157a83fc24103ad41f62cb85030c2d41ee1c1851b08aa0e3a83cc7b70dfa01c283bc6530b5a1422812c3d9204941d60328fb8a0e7110c24250718baa14bc284506f82c6375a836c457071d41ae025813d000601ba831c2b320c541a63c2870485af153c02c83ba85ab0b5418b82d6a0cf148c342856aa02306a480850658c2e09dc2cf50638356417a2abc7ad0e7a06ac27585570c5a075c358823d01c54186818806ea0bf14ec02981d8a0bb06ac07e82ad03b204f482dc73b0e331e7438c42a980be0ee2152c2a9061e0a9282ccf7103013e960328fa4828b05147f3c4d309092a66090846a8c4314942b243398c422b5c19c8a988c430ccc196832f1541186e31d8fe68b3f188427c861a8b37167c27b859aa0af10d420c505588c212d2829c087017541462ea8618a09f175429786189e470da41674ec98a0e006a763cec91e463b1c7894f239d923b0a763c66f1e453b167618ec70b7a3b12826cf171e2616f478a4f198ea61e6a0ddc1a9005208a40dd4ec99d923c643368ec09d9319c43358ec8a09704b41515049810e02fa32cc5d50c39195632a84ff0cb11d463e6830b86161d7c3a847b3856e1f1c3a3c7b30e8d411e2a486bb0ca541160b9816d0179410e22285e0a083021c06e503f8362085c00d503d855e07627a2c0150a113bb6776866d0cd63b5a776ceed0ce23d1281dc7310f471e743d1503984e60caa81bc6630cc23b3a81ac313064a08c2819c1af0a9a1422818c5b70df940be18984b4926f40bc49e85e7126d40be2f485eb131940b6036872d8e5a40ae3dc86fe8e831ea43a050298b6e1e4a7edc0131fb5409e10a825097e732141428bf2a04b00e41d450238a121a642ed84b4a04315042b3501f937610ac4e047b183523e8c0df46f78dee1ec280ec3830719406e2598412a0330abc52e5017835206ea80ac5410ac9175e34c85d6a0270e0c28883c30719175e2eb84b4a0230a14289802d0379403e28883c70abd1d2617887370f6e1d22046c215011a036a806c6130d55402e0a284d3030d031626a83730d8d0306060800b018940261c98412a00f1a5c268864d0d8940161ae80cd0305400e30785fd0a111ab634b8367099a1b54362854906821ab4800c5711ff13ff62668ffc9fff1a5430286ae9ffb1a5c36a8ffb86ce1b1a3bac4790eea1c8a7fcc6950d561ab42ea85290a111bbe02183a48ddb001c37786ec9fef15dc1f84ff180c63fc27fac6970c621b1425185e09fe71f043c34ff18906153c1de4fef86e21b227f6c5270ad13fae0d782bf03c93fa628981ba9fcf0db43614fe588be12d27f1c4d9034d3f862a381e49fbf18bc275855e9fbb148c2b34fdb802e03727ecc27b06553f5e2a283ba9e4b09cc1684ecb9e4a3b0476186651d953c967eb8f130cd23c927ebc6710cce3c6a3a5cfc70e953efe0b68fbe8d931a5c364474d8f3a1d327eac1ad008a006a7e9c44309693f461eb8fc28e231ee43884fcf8676069a5e6cbcd179612d27e6c533008a0e9a3b4c7850ed13f2e2a583bc9f931df47e3c7b90e593f161ed8fc38a8a0ee239ac10106551bd637a8734812705cc049477f8f3a1dfa7e0c08f01b92b761448adc9f7f12d418a817c9f7b152c7dac55304a51c867da87208f43107c392c6f90e491dbe3d0876e9f7715c42d84fb98aa60ee27dbc55103c9079e0d781e69f6b1f0c3c34fb38232049400d4fb1842a095a7d7c55307793eb621a84128ecb1d94385c7a90e151db63e1876c8e271e743894fab8baa185a7d4c6950d593e9e3dc87629f4b154c0f246f98df21dba3bbc78b0eed1dd637b87749f471da43c287329f431d8c3dc877c8d871a5c3614f9f8ec61ee43ca4f9d82de05cc06e4f9b8ae2165a2b7c21504a515b62b684f50add3e6627f85030b613e5e27a84f70b613e56097839f08dd1e7e37c879e9f2716943594f9185b2096e18f825a9f1f06c40d9832a9f1b085411b4f8b8e6e1edc3b04f8987da12d27c3c6950696164c35747bd80aa020400580dc8e3f1ef438f47438eae1ef43a14f85816e070411c4f83873e006a7c0c06307713dfe139878f842a0d0c195475d8a5e0ea22dcc72b0b6f1edc39b40e38b6e13f42dc40e181c2004407146fb8df61d72375c6eb0f1e13ca3d0c7a10f913df61b883650dbd3dee221846a9ef31d547bbc7c30e413dd62d283610d6e3dce0c18f718f961c9e3c587268f831f0c3e04f6f868608ca7b6c7c10f861d527b5c3eb0821) (q (ReplayFast.packedGroup 6 0x83484850e980c603fc2e28fcb1cd5424629d9090a1cf154c2a58e431cd641fe0d5907ea1c703fc032805f1c86430c6d550e1809a43840d78e42a1c301340258e431c1e0afe15f8fa4a18714ec847508b80be0ef27c0c551211539a607f85cb0b8a39a47388e6b1e3315c435d85b09cdb15cc25a4e6780ca3eba613c5710d421652331cf190e0d03fe07f83bf1cce15147c08c2700a6198c73390c30cfe39bc29f81ab05661a1473685d30cba3994239862f0f561e7439d81d90a8a03fc1df81f321c1430e733854501fe0efc86190e1984a34b286fd03100d113b623f84eca1b315148724f819f02383a82ec06309060eea613ce670a8a03fc1df90d91c85198e733854501fe0efc3318c2580b20ee2331d0df1c86394407f83bf1cce34b402681f721c200240318e0f055a3094737853f1cca11cc1e4866320ba396c7368dd70a4a11941d44c25a1c2005400490e31a5a399c2a280ff077e309c6128e650792396c29283a721ce11ec23f8633096a0fac28450e79cce03fc1df90daa1cb0efc1dc50e39a5a430e07f8e672186149472d83c91cc9430e733854501fe15ae1df856a8cc707dc026853f0cc6430a870c0ff077e3f0c73350df9cce151407f90dd877e436603283b8a13f42f42b447638a4a15a23a4c1f7055e1d2481e470d8f6e1c3232cd05d20dd03fe73380ff008e019403180591c86383c69690d90cb2197433f86851cca39bc73682b30a7e11cc2e9862f0f561ebc3ce87530e061c7484f4659a1b2017c6d580591a5a018c70780651c86011c73281f321ae01c415986ff0e0a39bc3dc87850ec61cf484784e90cb2188472d50d980ca017c6d580591a5a018c02390d8a1b715141da50d99c8639440fb8e0f055a435e0d5823f00e240c40ea50d581fa115c0178110a11f06ac0f9908ea1a7175432850d183e601ba867c52100e5433628185b4a197375c7288e6d054a0a2422d8a5295bb399472d8dd708ae394473682a508de2b7207fc0ff1a5a399c864c545218f0f7c1dc50c5835e3e92861d03d0ba61e4631787910e7d430632082d49fc306bc7f047ad88ae00bc24e877d0f021ee43c287630f5a0e3c275862ea17f1c743a98782a17b13dc2da50bb8a86159a85cc31f04a142de017845701fa0e3c85ac13d0ec21c563db8714a1670ab40ec50a1807e428281ec1ab207942c63b184570f721df425050af81fa04f2856c501003542ae026806ea14f1d8c3dc86ff00dd4296290803f07ae428620783a6a10f101425a44ed88f612d2164c16500de00846eb40ff9cce03fc16490a5059213b4850507982b6375a276c50b0597151c2b342c989da13a416590871cde429c72182c9009a0abc83c50a98e6e1edc37e8070a14f0b2c2a3850b0ad20f5c7388e5b0d02146c7365087a10e0b2a1c6c6310a110b2e28585450acd0b1616282cb065503fe733838d01fd36261eb8568871b42941c647918ea61eba1c6c38d0e9e151c85044f38f721e4427941e5835e07921c6cd89071a42a23d3c7b70f4d0e366c490ab1cde151473481af03ca078c15583691cca08247288feb0572383c239838d214d42ae2a2867f1ca207dc72181af03ca19041de4d89a142362473786211cb639942a28e69035e07940f1820905560da47288feb0572383c239838c9b13188472d80251cca3624721804d03ee394485686589b1315140d790ab03c918862a283d70c410e360258c27184a0e0c012806b0dfe1bf43dc87b70ec61c5483d838d071e04f473683fb08a2115c07d8d891bae00ec14c801b026202240bd832aa1570b0485550ada05601aa855c2091ca142a672181f70591429610482c8a14307cc721509f80d64276001813ca133005c06140ff9cce426407f42c98592394284cce65213201c437f87b90ec61514290856907ae396c0128e7107060e3c22a86811cd942662a2874ea12f06ac026903d8a7e40f2039c5710b3101c6038800100e5422e16081e495e315c42da48758a8216d23a7c5210acd0b0e2ea86a10c2d03fe7338e691cca03fc721804d0586394403882c90dfe1ee43b1874f1f860f5c72d8383004a0e3c22b86591bae39bc159815b1c1d19661c186588e9f01340d586ff0e0a1ee43c287630e7a0764278853f1cde3f0c1eb8e5b0cb300941c7907b08ae196473682991bad0b0e0268e650a8a01c437f87050f721e143b1873d05861d3c15682af1c1e39bc241909c8e9f06ac0ec853f210e39ba161d0971cca013403886ff0f721d8c38287850e7a422c3a790991c1e21d41578e6f09060b0a43ac04d0356076443a82f115e214fc14083d71cde196472d50999cca013403886ff0f721d8c38287850e7a422c37e87b70e2a1d3c38387530f060ab417882812131425e732804d00e21bfc3dc87630e0a1e1439e908b0e9e06ac2a282ab214207641788e0f09e214fc1408e6f213e429432c9096a117013432e86691ce239bc84582ab055a0b0c2418e0ea11706ac0ec81d50a7a08f473586bb01c503fe7328545035e03fc7288feb1c1e079402582ab058201c473786fd08e61edc38a813d01fa05946eb42c98d0e39c207fce69035e03fc7d242c38a8a0eec32b83d70baa396c84d8e6c81ff39940d785450556422c8508e0f05860b2407f90a79cb60f5c1dc40ff804a03fc039902ba0561d8a852c14b077503fe6138c25070600941c7838d08ae) (ReplayFast.packedGroup 6 0x45068888d772282450e0ff8e7ea28344446bb91431dce45040f98eaca28744441048d76a28344446bb820d1e9e149c2a381cb0606159a014c0290446405a89fc02f050a06f289ec053055a1cda89dc531039544c6139836905a544468889130a27313d41dc513180b24324898513786863e3289ac1271ef544ce0a08106a263445c7a7512f8a4e0722896c0310a3e44a4142876b0dea06f2895c223224944a622b838ea24f1d2c17951178b8a445a891d1231e9d449628f90171f460e3a888c3df07ba44447a751238b8a3d6a890c1e503c6072c7bf81c8a23f14cc0e546f18e161bc288ec0372237016404051198a660722864c0592191445e8718f5aa22b01647e1511380b20f7c0404a6185b60b541568a60a223173c795510f8a7607ec0eb45578d76155a1c5c02f071544364c98999090e262a0f3c24d0a9a079a885c24d1cdd04e607e8138a21317dc284510786c60e02882c273053d440e13d8e5aa203087428450ff820e006a317c4730c5d43f623283aaa1f713f42ca4fb78a923eda3b2c517010a00ac113809b0eca407287ccf97204143de2a0874ea0270fd4809438b88ae0e2a87ac6811cd143ce1b6832aa1e33e6432d471d80a61c72877c175034d42c6858875ea1db144433881d8a1d7046c08350e18a1e19b42af4fed80563fb286bc51b071d432e11f81d6a1870c3416c50a98072424e29283a6a11f015c0404935926a26141758958a11b09e40834e719ce239540fa8e3ea0fb13a480e507788ca1d72837c059076d417e02c8fd6a0bb058c23550438a8215a281bc5430ad140a626a8186a0230fb40494f9186d23e42806c3f72039402e2908568a00f022c2028ff69ff7014411f853b03ad3fb61fb90129fd314ac1d34fbb8a8215b42b486d11f2d027604e801a9f6f3e6432845579f32155a7d2c5411f7539c610581f11c8d39be2a681e29cd71c4c00343bb8aa60eea3e1c0c90dd91ee62a490768f6f01541dc47ab83e6435a3a4c04d0e911ea602490c28f3b0134847478b8cbe40da3c4c1a91fd11e1634a900c8d5b1ab47fe41bf835206fa0dcc1a9037106f60d481bc87130e0c1c4438b87060e2a1c8c3830721076e0d581da83ab06ac0ea41d78356075a3afc3c721d50b0e33b82c28e531d7c39447738f161e223a9c78b0ee51c1e3a987068f031e143c0471b8f0a1c6a3a2c7c30e891dc63ce87aa8e131ea43b846f38f721c22374c7b70dd1001e37980068de31bc400346e98dd2001a734c6a10a5241f2732c54b0769396e34c9042837714640dd4e5182de402a721c2052021383e34b8ffa9baf151c7f6410782e2041a2f0c6990bc11b0634b86c08d8b1a5c36246c78d2e1b1a0f1c1af03c507860d781e082fb05b40be41cd835a07320e5c1ad0395071e0d681c6839306b40e4457b8d3615ea355c6950d551aa634a86a88d4f1a54353427f836609fa0e2c1ad0389061e0b781868d5f1a5435742cd80c20b326d5c54f20b92b7603090928f5b0db480340c58d2e031239fc40b074d03fe164815d01fd08ee1e3902883b314ec0d58fb703b103fe16480ff00ae154c1dc8e0f04760b241ec8e5b1cca0efc07f804f1b56154c8548e5100ae06bc6eb908d03c508ee85482c901fe015c39f855321c908d611a831104751e6e1ec83b881ff42a407f478380a606ac857905b20bd19661e38e6885af153c1dc40ff8592383c721805301fe14ec728873f03f20efc732865905ae0b2239fce651c1e0b2407f8e510ce21eb472181ab0a7607e4156905f0e7e1d4c3c1879b201e157c72d850b07b24094228849d05af11c423982d71cdd1eb63d690e105911eb607f8e51035e3994707867105920f647d28e5b05560e0c7388dd71cd62b743d68e5b01fe394410582c90cee058c23790ca95bb06bc1648e5b07063e9415580ff1ca23994707867115ba1eb6737853908e61eb48374dd781fe082c33882c90a6e40a48374add81fe394473286711c1e06bc7d282ab1cb6144473883830592058c6eb8add216e17542388556a1d700bc73450e780b2438e2a583b8a1c301647dc50bf8ae21652850c52b21413dfe1b48f7e8e3b07e438e50b387da10522abc5490aad42a60b482c88c5b13ac316509189a23fba83cc5490ae21422814c02f201e3e7c7344fb7a052157a166c1af059a3eda836d0bf027941ae0d782c10aa207827c0c1af1f0139a61c1851120d934b6012806e951305fc0d347af88b60e3e1c1838e8e6f06ac0ec471d835614ec8594705868e0caa2abc6bb0ca10b0e29482c2859334b407f820d1cca0f4c39b84711512438438e8e430592383c2418e6f0cca41e407f853b041a1c1c38287530f0a1e6c2af85c50aae39aa164c0ff041a11c438e8e4321c20f4c16480ff0a76083438287850e7a439c8318e691cdd1c7607f83d3035e3e9415f82ab0f5e383c3a987070e3a41aa7efc7530e0e01c23d7c7af0f3603fc15582c11cde14e43328fde951334b473287371ca203fc1e9820d00e203fc338847107a61c1c3a98783093d1cde07f8d2d1cca0f4c106909121c22a2470782bf1c86438c39b87b70dfa41e68749078857f06bc15f4a89a1c203fc1e9820d1512390c85490e381fe14ec10690e321ce0ef2544c0ff035e3e941608e6f0cca11cc54450e9804201ba848cd2d1cca394484890e91c1d42468488e671c85424602580ff07a6))) (q (q (ReplayFast.packedGroup 6 0x17488540998272059404c456b8a7619c4807409d807620c40988f8f01390266773856b222235dc6e2804901323ab483f8e35055a1eaa83fc159027141de04281d5202b033c795c1350dd915ae2b5914d1e1515ae09c80431e5615ac79f4f638dfa16dc3d44f2b8272026475691111aee07b40fb81fb1cfe3b9c8b58f4e8ad715ac6d190151e9e45bc795907f1ec540568888d7707a63d8e8c580991d5a44446bb8dc50dfa16dc7b187a91e9d3d8e381877f0ad6368c09c804301a21504292916f1e5641fc1eb83a908a20ed4238849d0cba40522b5c139008602647568dc5222235dc2b58f4f03f614ec7b190771ebe143c79f83d30cd64604331855e9ec7026475691111aee15ac7a7853b1b8a07ec1df91810dfa16dc024873722ca3d8c773516789fe43328b2c0991d5a04e415681591c693d8e0b281388ad714941eb904301a104e604c8ead222235dc6e280491c1600842b58ee703ee01a437f81391f4e38d47b184e90a763d3c0318f3f22ca452601083c922513d8e6e291111aee012404c8ead1c1600842b58ee703ee3d8a3e1c03d039104e637e87150b6e1bfc0d5913d055a03f427881d50f8604e27b1c0690dfa16dc86541b9850a06e22b5ce0b0ad63d8c7a750a38a6645fa7b1c0991d5a44446bb81fb0042371402490df1ff515ae04c8ead222235dc7b18e7f03da00846e2804900d2026475691111aee3d8c73f81ed01a215040108dc500921bfc37e8fa70b6e432c39684e91ebe148c3428f3f0ad644446bb802101a244a478583d720293d8e6e280991d5a44446bb81f30a4e008402480690dfe1bf47d385b7219613a42788f3f1ec603f471a80631f860efc1eb91291e153d8e38891111aee008404c8ead0356371402486ed010a368c01e81cb05020a5c08884591ebd1cb60ff851d051601a439681bc88cb01048b5409981323d3c6e280d10a9a428c78591491dce119473f83d71bad11962928f63050a0a1c7058f5f08ca010c1eb83a8a293149406891492041428e04c8f4f222235dc6e2804901a200948518f5f22ce3b9c8c68e7f03fe01a437f8fa71e7e0f2483d518d8a9a149c81082fd0606079400481caa2cf44446bb80250412459c37f8fa71f8e457473f8dd7077e41ec79f50a381323d3c85180d0a2e7148c3429020a29b44448a68d76a2a3176413f4f63a22235dc1048023009201a437f8fc722ba3d7c0de851f1e160f5c8b68f62a147148c8a89020813302646e248318076428a3d7c533008a448204cc0990f5e20c286ec1e31efe07923d7d1111aee008486e820d00e21bfc7d38f3f0cb21eba418d1111aee083470581790b9e3d8c79584e501ea22b425e88f6813343748888d77041a01c437f8fc71f4e01246d1801f010a462473f80991c16464479f8f5f20f61ebe8c68f0a813344446bb820d21ba01c437f8fc71b46462473f801f1f4e03442a687af013220c41868319049608dc0f18009039120c686e91111aee368c00f87af01a215344188f0b008a07241a19137046e078c0f0831f00c20bdc1694831a1ba14448b940999f4e44446bb801f0f5e1bcc0e381cb0442011404c8f0b070614441c7810d021620c437647af8a1614cc29887af1e153fae0308feaa1bb03442a690dca3230104298829d0395463e01f83a4a31b019488bd1170b9e0f54795518ba22201c46bb51898a2600a28c3c533008a0eaa8c2c22311c5040e081844ea307140c27b861ca303007c024806ca2ff01141d4517d80de1bfc7e38028a2f70fcc80e517987aa1cfa8bbc799224741a403840d181a2448a8bac51f225145ce8948f3ea2df14941f0873ea2d3010c83b473f807e1cfa8b2cfd11e1541fe8888d77079e3cfa829c52522953d6e29e907e81a33d6c068914f22d10aee0bc80e720a503467ad91111aee3714024824322ca3b9c8b985b70e1a45bc756854722ea034404180851b46019486281e30576095c10a917702f200ec05d80f522d145de6e291651dce44446bb8f5b22e616dc8b78ead00924314155854700ca2b7471a87151c1603f409e8471077945d620d8f2b00ca3f128b9d1651dce45cc8888d770092450437e8068a2e744446bb801d0046008473f8e0b22d7149c14ac295039545968888d7722823d6c8b28da322d6007401180251cfe3c2c2938f3f22e61bf403883bf079e1cfc7955173a22235dc2db916f1d5a45c60328fd0a2d744446bb8f5b009245048b386ff0dfa3f1c2db916f1d5a151c8b58dd71ec639fc8b6915d1ebd45be29e879ca2bb0a1c8ae516d8a461a042b2516b9eb60f6c8b4c5c71e5545968888d771eb6090c0249141003e02148b386fd0e1a034420d916507b63caa8b3d11100d235da8b2d1111aee01248a08f5b1f8601940348ead0dfa14f42db879ca2c7018c7e1516187e6457e28f901ca29f15148a751478a7a007c8a3515d8a3a06f28adc51f2019456609382a2a2af0fac2bd51558a8a15a28a9c27305a51d2e3a582f0a2a31a047b15147848a450e036903103ad45068888d77228245448a38da3007a450a8a8d1111aee07fc73f80451e1645361e48f3ea28f451c7a7801d001244446bb81f3041207fc7568ee71cfe2b7402280411c6a3c2c705804b00d61bfc7d3914ca29f0f6c154514d9f8a3cac1fb838b1e7d1ebe3d78f5ea2970f5c1d351498d0e3d8a8a3d111041a35da8a2c55303c5) (ReplayFast.packedGroup 6 0x9be11380c9104e0c4c1928237096605c41908173156e0b6c104826f1faa01042938f0b082e0bc61518a3122ca0fec653426f8a82078c11e81e50272082416d822706260c845dc9225187e02143808dc505e21d041508a3904de0bac5164bf982e605bc12680e485e319741048227003a0aac91286ff0e061bcc3a6809b07f630840218bd505e20a2461f8681186d2ade0648541044e0c4c192823702e205cc09c81e5156e3f542938f0b0ace375c17c83bf177a31ac3b2c3fb0ec92ade2a081e506260c9411b84a9095e307456e8f8117f230ec8b98c29090a30dc239866105fa2ada916c321095e3e0490185e0a457116c1458a9ea44f489c022803916b9489e5b4803718410326192831b0192095c2e585c10b9a33848a78cb68193209c1898325046e489c2e080c8a44b01c400e83bf00d2012c5fc814b0775483e02590ae952705cc0b7920e942301e448440c9a40a12cc5d58c3501922df401c8417193a0fec518820103d24892064cbab003a07fc47181bb0e5e1ccc38580c881df0fec51840c9a0d203240778d77179503265d584b3082a32dc1fc84b3095212bc0b9816f1526284404d80c901ca2f32913c82706260c9411b84b302e205cc7ea8037082e170464e8bab16fa0fec1139226a45304342348aaea44f28c40f9820d244b316c67092118a8e078a413c84d104d481e2e28cdca40b48949028ba6904f209c1898325046e05c418d8173003606bc12992212446481c9129211174d489611182271861488e9118243047e316a911c4b3095212bc5dd8241179948860b9816f01c9487e623823f177d48465cb8b8d172608fc1129206909b05c40b9884c904f48440b88173104e0894113884d172548562e68b9ca41b05cc0b780e5047a450a426c1ad0035209e1898325046e483490892150966105c4138f9d109a03bc427521d86aa0dda426c17102e6213400d484f909e0fe41fa8b9a909f2e741fd8c8c904f0c940b8831b02e605bc12892070036213c413884d019a2efc1fd8b8ca42b0c4c1928237241a05c40b98fd500364854416921907ca486e90d81e903fe2d8290dcc1903e62d7290cd219040207d460c5219985a07a4629521582e605c400d84fb241a12cc1d3841502e605c490a801aa42f03b47ce52158a0a1404192831b0b6a0944909c0ef1f3948461898325046e48340b88173174e315c00d81ad1862088c0f4882ca41f03b406d520d82e205cc905c1af003548262e58c94a40f05c40b98845003548161128b928f0b0d1c3c247af8aa601943d75203852e071a4b7c493092a25ba900c52b0a52119a8ffc69b23fb15dc25a4151836206bc128414d829a054400d51fb888611a20e6c29d039947e610d8256a3ef17fc3088508a3eb13fc27a861ca3e70fa42a283bc8e431c8426e51f18a5e45a41d491ef816a05f28f6c4ab094a12128f5c57307e147a61a686aaa3cf047c15251e59a6639e40fd8e48839b14c40e651e386e2096631c84d10d89095612c831904a9475632691d4a3c3048423451df899a1b448eec3710d8d476e2a881e0a3b3112c08351d786823ea28eac14b05a5474e1b086b6a3a314b40e451cf853218623a8c62704e21d4435a51cd8bb6113a8e5c63b0d8947261a68fa8a38f1b5c8e2c6070d55470e26686c8a383077479151bf8b3e3d1a8dec357233d46ee1ab86b4813f02a404f51b9842a0dc412b51b786c246828dac5a70d6d027e04f801aa36714ac1d451b1895610528d7c12708d546b60e782b48e471d1c39151ab8a5e0e9a8d4c54d03c1469e02e8256a34b111c08351a383ba035412851a18b4a1ada8cfc6250d69467629681caa337047c151519980ba006a8cbc0b1046d43c62a490f0a32b123c26e4f7386c23dcc35a51938a9e0ed23b7c76f083946362d586b6a3170c7c119517f8886119a866c319046542168428549219945ae31586b4a2830d6c31386b4a2473e5c82151118eee1f2a885c54f1849417e1f884b49e9f010c7f44f3f8a52186428185949e17149c0e34ead80c60eda73fc51f00511cd60fe87349c170f7c82f4d898a4a36223a5d15d050e1d2a6e2c52322c9368e29185251e1135de024806899f7027489f4735806245747d1907a8e0b00ec098816d0969093e30e861704e61c12124c10104fd0346011902d2311027689187328133442c8888d7701a2026409c8ead009a45046e28e7f004601b437f8fc71dce02746d180292312147c7a783d71e15027604e809900be021c07380de813b442c8888d7701a2026409c8ead009a45046e28e7f004601b437e85b70dfe3f1c7d38ee700be33ec67c823d049e092488781d71e9e13a401483d7202e06f46d18f3f1e1608841408087229240741c78e0b07e6114401d80c3017e05ec39a809ca2cb15048a6c6810acd445e26686c4a217026406890a7877e3b9e02f90e29b8b03446e28ee71ebf0efc8714ee79dce382c8c88f5f222235dc068809902723ab40268dc521c6429c7a7850f0a76450479f866b21af45dc2af50a7a28244446bb83d71e163cfc01290a720f53b9e6e280d10a9602641de8471222235dc09c8ead009a45040108ee71e16435c7a78f3f00de115c381877f093a19742938566a1af44446bb80d1013204e4756804d22823cfc83fc02121d240ac32c4ee79b8a034487183d7222e3d3a71ac45b21ad371602f80988273)) (q (ReplayFast.packedGroup 6 0xef42d886430d8928e604e8a39173d0b0e29582c294731e9c04e8a3918512ace11e92209477171465b4a39841a03442e2804d009233346278bf917851676281859c8f5317145be47a7813a2dc2316c6c50b6114de100918883cf173c5b6409d8a6e02745b485c516fa173c3d48b6c813b001410681e7013a2e6c51c85c50b9e32746468ca70ae228ec37e87a70a960ef478c85b108e2329435885390c5a209a54ec0050a5a06b42b88171064212bc0b9801b0a9601042848f1908d2178434187b6947746049098bbe947308348bb409d800a0c940b8831302e63f54118809d0b8a173c5d58b9d0f530f54871409d813a05cc0b88fd50a5617142e78c3501fe0b0e2048072813b083404e41e7841a00141928171062605cc32e86710cd619943d48fd5046228e41618baf190630dc06885c5009a012467f8c5f179e0b040f34a39841a2ec461d80d10b8a01340248d0318c62fe45e842c382e605c47ea820d14760b0c5d98c3f01a217140268a38947705cc0b88fd5041a28ec5d9809d187d28ee350852b02e205cc2cb859b0a0a3e0a3d4c4af18d632846538a3b194914de00283850a6e1974338866b0cca2a7410687a8953b12bc5b28b8117122e1451dc5290586175435091cf08d11ea6002853700e2199433586ff1f4e17143d485350a76144451d47a98b8a009428886ff1f4e0e3c22887a91a06341c1618cfe8f53152c2b885c50dfa16dc37f8fa70a2228ec3d4804d03ae08f491085b317a61aec5e845378a6e083455986ff20d23e9c3cc8a9d201d2ace29b820d00e114de29b8b4f16ca2acc0fa8b611f0212a425785c516fa153455bcfeb109d2ace55985390a762e147c08b60956700ac288817102da157c11d879516aa3e9c7e3838f20f639fc2288b8116ba0a6402081308a6f14440b8816d041614dc2af823b0f2a1e647d38fc720d201c45a78b55005639fc1c7907b16ba11445c0804114fb0a740984537841614d429b8539156e1bfc559807114f92ade7d38a9c956701c45be4a9d8a7614e429b85350a2228ec5be8a7d970a3c645c44a3b804a426c80e838f07e6114451d8cff1a163c646874a3b8a5228e46818c271a2528e629485d50586341c6338a118ae240ca4f8c52b0e81213e24283bc904f14e4332855e8f6f1a8419283131cd2167c3b2c1c104611d8e0b881731d911d0620483a68cb307dc037426f82e205cc85641c788ae29f20dac2af149d03be1c283bf04de1ec480e40c987ee2422002c00506260c9411b8827019232640778b79006e48142598417174e06d4871807b07ba24241fb8cb2836b00146789207000a209c0778b79006e30c40648c99038e0074902803517da43640da41c7864a0c6c0f4820118ae33742a381e307be1edc12b41b5a24a115c66440ef800a0c4c1928237104e032464c8ba7003a19646188041036a337410683cb038e03bc178c5c519e103be910824d01de315a0e3c00506260c9411b88270192326400e8ba70cb230c402081b519ba0f2c1068bed1792012483f8cc8836b326432c8c31038e43640da41c78a4e07cc10481c718ae31ec2a382f103c906d60da86ff1f4e2fb464c816d095e3324234838b08ae0fdc65983db1556025c4f846598e82196466e474183fe39fc39990690796460403685c5179201346789221049a315a32cc1ff1cfe1ccc3b4906921b246048ad8bc9229e32ca064c01d008a00e4021920518622de45f681ff019206d666480711aee0f3c1e98bc91966453c66e40c9974e07fc37f8fc7202e46240dc851d19ba31ec67a86850c4100a61eb8cdc800b209c1898325046e12cc06480050052089c0da8039082e196403d87410ec6213c484476387ce48223a0c22707f6242232cc0390966105c32c80288e1705a414f46598072089c32c884f1421196607b843a836b03240da90e28a1b021404d41b5904e03240028313064a08dc014850d096619641c283fb082e06d232ccb6907c2172c5ba41b5877e209c064800506260c9411b80290a1a2dc4113921316a61d94484816d139a0c4c190922716d206d40218b5507362abc0868a9d03460a7c1818ab1092a2aca286c5cd16d900a62598b4f007200dc01a8417240a172c5d180290a1a213c5c78b9b095e2e7c2348457155d14362a083e722da2eca014cb8f17262e6c1898321095e2ebc153846d245500160648827003a00142a5870b17461434106865900521ccc1dc9069077e01c232cc01d02e205cc7ea804117362e3c1e5820d173e1964397cfdf0ed51c2e0028fc524290bc617c85668053481480b8b92800b032400280290a960ee41df83d505e2484c2e58bc485e31d9490440ef809a14ec906409d813a4622014c0050b9a172c65740058192209c0778fc503fe1464014873320d21cbc3858227003a1d041df8069000a012404d83f905e11d060ff851900521ccc834872f0e16089c8be9181000a026c1fc884f17820f5c77342f19dce2f02137c16d139a12bc91440ef84de089c03380c906260c9411b80ef2436238c178852322ca30fa178c54109660c4c3578a3b0b9a160407f8a31082e10dc3b140ef844e03244138313064a08dc2598171095e05cc7ea80410a4e3c2c20b82f101de480c357846d0e8207cc6238bd918be0fec22d8aae8e8328c42c08a3a81df089c6218c6b03e603ba178c22706260c8416d820905e1) (ReplayFast.packedGroup 6 0x6bc00d80e5064a0c4c2958fd5046230b40d482230b32010c5f48b75174600740b683f3072e0e7c77380f9178a243445787db00920214286810b0de10afe0e380e5000a2b0c15f4b858bee1782561c5210ae240cc2a984b3064212bc8628d8921ee18d420985e10bee16523dbc1af0d090afe0e380e5095212bc7e887b7057e3e0424291f31fad1ede86c87b6948b291464883c5195529161e483cf19191ede07287b71982171c68347b7958612cc0728fd1082605cc0b881c7035e006c00e8005095e29145cc8b9b173e082403886ff1f4e41ec5d786810d421edc79f812f825e11a2522cac31fa20014290817302e2071c0d7801b003a154c0728a45191a31bc655820900e21bfc7d3907b229a32ea522c0e5158612cc7e8841302e605c40e381af003600740028a4518d6082403886ff1f8e2e1402090c5039a3eba5c2c325062608c4610859b22ba1a846504a45948a171c6664a4587ee00742e38c7f041201c437f8fa722b60e2c61a804117dd1276118859a839b052c0b541c7948a039424e8b6d169e12cc0b884af02e607340d68fd50036104c5b4804107ee2d545b88469038d073600281cd170a15c4072852109660c9418982310586104c2cc4b85893a2b0e0728b6d0b8e2df2522c49d16c203945b68b4f039a151400284b3064a05c418d84af02e607c490d8b65035a3f54232841316d22d542348b7107ee115c342825316fa090456146858a420c84257857121ee1424342867f0bc112760e680e502e205cc24e81f30412486c5cb8c4b18863f5400f8465170a311c5ec8c4f07ee0e2c3b5815f0e0e2fec025806a893b03940e68545000a14842598325062629145cb804d18c612742098c27173601b437f86fd1f4e16dc7ad8bab0ae216642ca8231173e06b483d8509175e17dc87b4c63948a03945ce83c5093a2e6a522c1cd21b2291262fc5c719192e1662583c5188d2ace02690df1eb5291607281cd0a8a001429084b3064a0c4c19084af093a104c52285710b32165411881ad0a1243dc2fb85e10cf61aaa522c01f02e205cc52281ad00360104559804d00da1bfc37e8fa70b6e3d6c65b8c9d17de0fdc1c58ccc956729140b98171035a006c0208c4b188e2f641fb80710dfe3e9c1c58c4e948b007c5228c4b188e306473f8fa322b5291600f804d00da1bfc37e8fc70b6e3d6c61a8e7f193912767e881cc858715146c441cd81ca02741928171062605cc5d18b75195e314c00f81f3009a171c67081cd192a3f541188c2d0446238c07c90a722fa13a490641cd809a07cc00f83f7078a01b437f86fd1f4e16dc80e84e90f3a075c5598bc481cb02740e68fc5174633845ba801f093a2e1462981f3009a3d6c39c873d1f8e41a403683bf01ca2f14522826f0086010464a82c318592e160b88173035e154c00d80430082325461681ff1cfe1ccc8348a4524262f12522d0e52301127604e8fc516ea2e8c0e68ce1064a05c4189831b02e612740728257178a090c5228b851faa08c4616822314552e1604e8fc516ea0c940e6831b093a039412b8a4517462f146708c95170a3ee46294b858092451c55bc3c9198929160f9914518a512765f484a9095e0f54234849d03e608245c28c5318ee154c55b449d97460efc1ea8c95198a115c62f8c2d003e01c437f87031f4e1dfc71a8ce502e605c40d6801b198a0efc670849d24422f141218a44893b0014192831b04a6154c1de847119da127432e87b698bf007c0ff912a987714841ed8568984f007c0128b9a97872f0c132826112092f0e5e188fe981312f44584bd18d0e159a5e1c26b123528e60ff8209183918b617c82a2839b00142b8862d039a14840398597178628e25e7c023003e2e4a5e1c54109520c6c2b381e5176316c436591ca9473150418984a9063616c45d885650d961aac33c86c4858707fc73f41cd800a18b4161809d17462dd464a801f147207346168e7f0a3e1ccc8348f5f22fa46040268bc517f2314a0e6cb751ebe152c2b8852d00e62f0c0e6804917f22f120e6c52d00e60fcc51c82c3192a01b437f8fa7203a146c67281cd17d20e2c66241cd808207325e1cbb121c528e62b881f303fe08246298c2d18ee06bc2a6852d245a1422316c005013a0c940b8831302e608c47ea8f5f147218b45d18c95003e33145e181f304122e146298c7719d2153409c81e51fd62f141558c09009211cc03586ff0dfa3e9c38a907b215e33948c88be897872f0c2a48f1919d92f0e662817302e23f5464a852d035a15c4254831b064212bc2a590e3003614242d880410bc21b142348be90d42115c2ca843711e52e160f9820918a63e0463b462d8a8200142b88313064a08c4254831b170a2f0c31684af0a820c4c1928231000a14b40d6857106421a042f08508978715042968566970b15040028313064a08c42968b850acd2ec6192831b02e605bc21b85b501ba09425c2c541000a15c41898325046214b40b981711faa12cc0b6831b02de19ec33f867907021aac2ca85691f5a10dc0d34a39813a3f145ba409d813a3d7c51c4a9d87a60f2c6484a39813a1ea41e98a388f4f171464e40e5864a0c6c0b9816f01ca3ed4154409d8f4e027451cc5c519991e9e002809d0f4e28e45c2817302e23f546488511041a152c78c8a9d19aa31cc29c866721ad2e162b8852d035a12a418d854b0a12)))) (q (q (q (ReplayFast.packedGroup 6 0x19400d484f8f5630c464c851f0062108c2598411148e2f2409a8ba702da05cc54a8b79078a0124427806d15261bfc1108fa7018600ec5f6914919912a56192831302da05cc01982330185213e3d58c3103da081c1018c5719ba213c63d4a938a3e00c4526d02d202d291e3d58135174e108c19283130466039c506c4b302da05cc06080bb007e10423d5c135174e05c40b981ad007a006c0318c0d00be2f2402c8b79008e29345498c57064a0c6c0b78251047e07cc5068a3f075e291c09b87aa949b29343748b78949b01645264a9380ca293609a8ba7109b00f44264135826a2f2404a805f000904d604a813516f201640024135812a04d451ec06500f5213e56e8547095212bc0328f81109d04d662b81f3012a04d421184b3082a0f441e28cdd193214948a58a318012001209ac0850092315c09a8c0d003e4604278c6fd047e033a09acc57003e012427886e923021bfc37e8fa7146216dc39b82ab026928c6274853b0a7e337467c8dab07ae403464c46e9879e332209ac04902e205bc03181570906026481e813489e3315c0fb813582be31ea067c1ab0e1a16dc0eb81d5019e13c409a86e890cb08fc48f486398ae07ec66e479b80be48823a0ccb71eb6312a385c1f318cd1bc67bc83768a6f01948a2446583e6083462943e7864a0c6c12b88e500ca488a15fc2091885079e00a85410d09032603d80c900be2d4a064c07b064a0c6c063806504a203245ba85cb03ce2de2064c07b00ca018c18d80c7064a09445b0823f0a6e06ac5ac8b4f010a011c004831307ce032429082bf046211940e5453796b22d8418d832116ca0b3c0f882ad1479119614084af08ca0a5c5b88b5508d62e0422c80fd004e2194286ce6b02210afe89782be87cf01ec0328b61047e0c6c063832504a22d3c0048313046e2de48978227057f486c51541e78b8a2df40e3c54b15e1042e0f38b748193088406440ef8a9a2bc2064c22323a22d72010c02102ca2e3a04ec67f217501ee002809d00f60324075c52b00720f8c3a040c9819201ec04e8325062603ac0d681af0462486441680ef0446485c0d78b97063605445c6823f105d03be0b688010a0206b45c98097107a1f5421b83b881d703bc1898325013a1e6c01b823101d601ec085803501ee071c8c28b8e838f12bc01a8469006e071c2128223173e0f1c22b807d14e1071e189816d064228cc4d6810d0e1628b2085c035006e019c257922717aa03dc614846908ae23ca077c09d0f3600dc075820b040205a460e40eb813a03bc64180ea81df03245d18325062606b400781af046230b490c8223038d03ae0648c9501d6027403d832502e20c4c257817301ee058c662846917d2115c134801b121a00dc11840eb813a01ec07b80c9174602741928171062605cc00d80370462461461640c980f602740028325062612a418d852107ce15a42a085470a8609bc12986c9006e2a4c1189223019229345218a2b0b4a2eac1118c3481930c9418d825304d22a5c54a85a5186a07a462d407b813a0014259810b035e320c209807b0a9a03ac0778caf01920792077c09d021606bc0b88173057e03ac5ce810b00f602740d78c83191a00142b884b308260c94189816d095e08c429b80ff0402071c5188035175e28bc1c38599146614a423640eb8b9e001408584b3013a06bc641841300f615340f280c901d60c940b8831302e632541fb802b003600dc01a8231185a2fa4111851f01de2aa41e08cc4819315342b884a906360322075c10b00f615340028571096602740d78c83082612a418d81e50b9e2e8c064c52121ee2ec42ca407b8de201ec65b85c5195d01ee04e810b064a0c6c0b9816f00f600dc13780ea80f7027408586f10a1a12cc0d78c8308260c9418982310f36154c4318ac3019201ec1dc4ac398be32723cdc17102e6006a286c50d0f3614da43acba3044630b2431c5cf17451e6e3cd8ba30b862eaa3cdc2230b8e30d2378c09d02160c9418d817302de151c075c1e304ae03ac06e4537973a088c07f442595862e6a085c10b1f3a042c075809c82170c4c19286f10462042c04e800506360944212879b2446201c90c88450446218c29b87330ed221d47f6921e90eb00e40e34863978a08fc6294845983208fc5dc48078ae221d23cdc42506360c9412883130de208c404e816d18fe14044228807012e218c3cd901a98ff042c212831b064a094418986f1046202746418c7f077e3f0c90c8a2b044630841e18c2c990705c40b98039003531fe212831b064a094418986f104620274259817102da05cc209801b18fe48641ef8fc3243131fe5d78a3e884b0c6c19282510de2042c04e8b97171a2e4c0f4823f0849318e36586aa884b05c40b98425105e006a212c4b30072104c472807b148628fc2128a40975f01ec45688ef012e238a561c22318411bc604e850d82e205cc286410b813a05c40b9810b0a1b06b415fc0370035042e0858c4b173a02741928313063608c407f822303d203ac1288bc1047e28aa0e3c17102e620b400d410b9f3a312c5ce809d064a05c4189831b02e609445e0823f0fba006c01b823101fe088c47f40e5850e28b204ec0e5013a0afc657810b0b8e3382085c0e5013a0afc5ba8caf1746071c259810b082632541e283f7027203e41f48966821700142b8809d057e2e8c0b98171038e) (ReplayFast.packedGroup 6 0x2fba17cc0d1001201ec01e803b007e007404e8c4717b2306428f80710dfe3e9c8948c4e85e3151461d40d180124364039c00501a201cc1df90a1153a01cc0688005077e428455b8c94859303d4374407380e613c4629804d01a20b2464a8025013a00140b6817305f2002402f82f1178a01b461686ff0dfa08bc7d385b70186432c1f9907c85f301cc068817102e60be461681ad007a006a17cc0d109e201cc629809d009a0b2464a802500da1bfc7d3851f05e200ec17c8be889e301cc06882c9192a027454a803b007a2fa4616851f00e2331437f8fa722910be68948cc485e30b2464a851f004a02740b6817300da2a4c37f82211f4e45ec06142c9813a00140b68173007e103c0618221045e30b41648a9518a50b26011804d00da1bfc37e8fc70b6e405c274879d03ae2f1411e879a80e70344033800502da05cc2e78073003a00940118a2b1472030c382822f059101ce2e780d1000a0bc427882f9148213c40028a2b013a2a545fc803f007600f45df8bdd1842012403686ff0e5a3f1c0398ca085f3034417882f9152a00fc3d342f981a2173c17884f1013a001417c870514750be66238a4b009a0be403647058a5645e217cd22305f113c6002809d0012011c032805f0e0a10940368c471ec62efa178c5cf01a20274002832502da0c6c0b982f109e20024023805f04a21c1420681c701860884117806d1526211417c47058e0a312a278c2f10b9e034400284f1148321d4625804d148121d6192831b038e21d41284a418a762902382c7051781290604e8005064a0c6c0e3920d04a113c617885cf01a2027452592231482012403682f98dfa16dc88784f085e3034454a803d0076154c03285110b9e0274002917705f22f545f085c5081a2fbc2b88bf9176a2f94024882715262fd41108f1905e10be604e8a9501a200f42e7800500e21bfc7d38fc705f238d43af8a7d013a00146148cd100e71e24294822100e529f603283250636292c12b85369497031c520c5c5096612a42578bcd10ea32da51ec0e702de410251cc84f18410be61f982f9145710342078c8c90eb03a47ce470b845e030a382cf6300d9079e38281e71ff11c16254831b064212bc2f086a10d890be6288901c83cf15c435d85b281a301ec033809d064a0c6c032805f04a2079c81a80d101f2239413088e281a301ec03281e70636017c1928251008e002404e8005038e109417c8c5318322e5c0688c46884b0f544f842f980f6011c17c8ce1186a2eac64e80d18796034217ccbcf206a01ec0238f5b0e7a41a403682f9048a28ac21283cb10e913c662985c518b50afe1ea82be85f32f141e58bbe80432f046018b9d1896008400f808509e1008603691810041079e03d8009000a14b40e4831b00be0c940328251013a05b40f39223135e0be42638a4085f3164c2648a4a857f10247e641e7863601ec02f832500ca09440e3800483c3152c2da409d800a02740f0846503ce213c51e41e7841a07fc61641e1813a1c140648b75109e08045ae409d8e0a28e442780c9013a01ec03282be813b0784290809c83c307843828a39109e032403d806102be0afa0f0c5451472213c03d80090a42072c38280c9152e29f40f3856705f21c2c192831b00ba095c0f04a978a4228e4427807b0012072c38280c9035a0c9418d8321095e0b4c3a782bf00ba078412b85710a1217ec2f042bf83e60afa427c03d109d28e6382921b0a8e28e45ae81fd16ca29f45c44a398e0a486c0ff8a390a8e30fc53ec52117a1291e192831b20d6469c7c04a3f82961212518cb470b4a2cda431ca3110c62dd2518ca3118a607b46164a3183f6081c60c486396c207bc5ae484f8a5a08bc0e447058e0a1eac1ef911b00eb03c403a807a8e0b1c143d5c009006601ea397c04f215d1c16397816918ee1c140f88c528e5f05a4382820b03ea310a382c17102e606bc02b801a8dd3103482242f18626166c2cc85290d55033e0b881730a0a006a014c5490b6900160148cb3019e1eac1788c990dd230c401880cf077e00a465983db19ba081c002806f0e5e2fb43748c31005232cc06783db19ba081c1788c990a3e00c41df8329096605c40b684a9095e1bfc7d38fc7071e06f4228828102621c1451840058e5e2fb4023804d18ae2a5401d80048e5f1ba461880291966033c1ed8cdd040e33241788c990a3e00c41df872f22511ba63748009007a0012374c0291966033c37483db19b91ba6067802919661ba43d5c3dd16f11ba61788c990a2215540d680cf077e05c40b68173004a2a5400d8cc910c6011c83f8bed00de1bfc7d3838f2136114453e8cf485e300a465983d5019f0bc4067805f1791033e06786e916f1033e06387ab18ae033c64c82f1001200a4659832506260c6c12881f3047e239407a82372232481451547ab80ca0bc2067c2f100ca315c3748b7903e600943d582f1008e00a465983250636017c0318bc904a2303411f806d123a1bf407a80cf010a2e9a3d5c6e916f20f2466441d583e608fc1568d7720620752374c05905e31ba466e90e305e116e62dc90168dd300a47e28cb2826b03cc01980808053108c0148135174e1eac1928313046603c450640298f5630c45bc802303fe291c5e480490dd201b437e85b7026a2e9c192884f007e0c6c54a8c5704a23fec11f8029147d2a560b88173035e)) (q (ReplayFast.packedGroup 6 0x2e411b4a9d8b5a455a54bc349017205940be4a7d869202e47c64a4b826e0602523c4ab082129161a1812d148702e40be4a41824e11ba51ec39308dd18d631a863f0a1128ee0f98ab283ab01340ea4659809a196251cc3c720fd28ae1e390b0838f0f1c0e3462d8c1a18b2396c52f0e5927c61af91b481eb143c07a491d86da475243ac44323c121961a2919a8ad707e42b54861805e44a242fc35b22d513c61a384f0826b016409a485d8062457a422c5211b4520c61e4909a8fd7149c0e542939dda197c33386651da90406149810083af14bc0eb47b7808a44623d5c3e521510eee03283ba8f531a540b6834d0d5e16342c384b5089214223d3c3671c1e41e4362479d8d2a10241fe902f1f511e6e7e690a1046104ae095817c8c5b09cc096862c8eeb0d8435a4741899a0db4362472da3e20e8a386cf770f82060415886b48e172e845cf84b48e0b1dd40c0450d810a009c28646e989aa0dcc36246858c1a46ba278c6070d5113a61298257010e4662206c34323160a821f3c6390d190f86021905523650e362c98fa8871718dc1c642f986e640a2178c40309690b260c2837101c105ee01d817b213220c2080c10122a1079e026910e826b0f7409a41d7808643f20e3c1f921d9042e2b880f98a9616c207ac5390cbe157a077c009077101d615681d880e71814355407188121652010c005064a0c6c010807100ea2d4c0398b6d01de151407a825101f2106c5788b7c81f30084038831b00ea0c9407a825116a62d8411f809d148503d6010807116e201cc5b680ef019200148528b690782027454a884f00762d745aa912d0f362d92077c0710042042c039c075004201c45b880c9013a0014192816d0636103407a80ef04a2095c54a8705003a00ec01e8b691ebe01cc5aa8b5d0182115c110912481df03d407c9211004201c45ba87a901f203bc00240f981ea00840388005019221d45be85c505e22dd207ac071004203240028009059101d602f802100e203240b79041004201c407380c880e301d43d5817102e6075c90581d700f605bc82081d700f61eac00280f902e60c940b8831b04a201c442287dd003501c604e81c7077e00143d581d700f601c482283f3081e05cc0b680bb0442030c1ef80f51929075e03b81c78f56446a061c51f018506e60ae848481f305b40b9822f017503d62e78c8c818700c40eb4073804203d4064407181e61ba2036c0310a3e405a010c07100e6019c04e8005064a0c6c54a806d00f6017c1288807004203e41f3402180e22a540028073004206e40618c470792313a061c09d00e600840388a9500da01ec031805f000a0c6c1928251100e06e41c585210a8a0efc2b280c3008e12a425781c70cfe12141da41c7838e0f245598c9c838f30140ea8c7281872eec5598bca80db00841df800521422914002807105910086038800500e6148404e832502e20c6c0b980210716151454a83db229e09442b281c72446217c00d804700c60b2418d832504a2488c42e8861064201b437f86fd0b6e1c340618f5b172e2eec5fd8c6705f21a1c1678ab8818712cc25484af1756316c5e69077181d008601081e7147a01c454a80c3009a01245dd40c3863601c454a832504a205cc0b881e7003606b4067802100e600148528545013a16d406141e7804201cc00290a500e22a5404e83250636011c02f8251100e213c061c0c30b8e32343a0802520c1030e0b68173186a32740118a9300da088437f80c31f4e4582010c09d00e201ec01081e7008e0014039852100ce0c9418d8545152a018c02f914b04a203e4613806d0dfe1a141f08b9717222e340ea8b9887c30c8418d82cf02de0f846238bfb17760e0c1fb80850fd6235c795894487c313c41f08c0109d22eda342c07b002a0274002868507cd13c66358bbd09d30fdc43243e186360c8416d82ad03aa0b3c5df83f7128900860238b9d152a018c02f801f1896300c0108bc103aa31ba0f3d01b00f60054038800500e61484033832506360f842a28a9500be094407c891d244615c42d9850903ce18821f0d01b07ae01ca1c5c023004a05b40b981b9184e3084206870a85f3021480a41e789520c6c19084af0c621b148b685e083af40747d1901683730f844f840d181ce4102038c00900f601cc002807105e201342a2803d007600fc00e800f00120014290809d148a03440dc8bd500da2a4c37f86fd04423e9c2db915f1eb60fcc8678bee837300fc522804d007a007404e800521d21bfc37e8fa70b6e3d6c0dc9149203a30a466683f31526088486741b9807a027400284e90a3e075c61a823d001e148418985710a1216cc0f38595016e165a068ca45009a02740028bdd184243a4559872d0dfa327465085b70ae214242ea8ca50a7e1e749068bbe80e301cc0048fc500e6002403d803d01a20be401f801d013a13c43cd87b700e21bfc7d38fc7037231ac8ba8c1c8373002403d803f007600f41898321053e12bc234801d000a06e46108e35071630dc1f98c3f0d021a8479f41b9813a00143d381b922ba088465090f5194d1ede6488c2918e6147c67d47a78a3e44fa3cdc4af0012151400284a90f3513c606884f08f372b743db8a47090a3eba278c00900f600f401d8bd5007e2f7428f8be1003a01cc04e800500e21bfc7d38fc722be405c1f98221219e002403d803b0b8e) (ReplayFast.packedGroup 6 0x437e25d84bd1389436613a913293f712ec25e84b913f5435e466826711a9396e3008e5aa19f12ec25c897aa19b11243218484940312ec25e84b714012e6e29583a296ab14ac5aa4035806a2e6a865c331065e0ccc4e950bd82ce058487f50bb8d2e09cc87950b1a16242ec0f782071a7942ee69781fb1c8942c67398d6703da3a7a84cd09911a942b618f8311054d41fe1a181c30a4608cc206831f02ca0a9a58cd07f16321254588405d84ea0172854c52d0549017608b810680b7016c02e8c20a14f292c4a0496f897612e4587496b92de262c24b896aa14b13fc27a8616983b06b40d98c1ca137016c02a816a983b141c27d8c1ca133233412f88cea12323d424788f8a0ff123c2438b14975731ec5d5507d865e0ccc48a4131802600240984c4386e6310a082c16f020a061a5a1d0030d550ae619582b904a12b8e090817c95b714c430c42c7858e2d0c57142c78bd22b6a082c32b058e041283cc00b001203722edc5db096941de17482ed16352e3e2c786030d512d861b981e516c22e3a621c16f0d2e3e3c621506b85f60e02082c1050bba09fa15bc359056d290e1a48a42a0b7416c0ed412b869202cc095506183de357a652c35b19492b6e2f38adaa0b30d04039428d865a0a32825c44b020e0c8c25a50238a9e408a7dccf9b0ae23ee21c6c34b071941161a585f70d5540d67bc8350a05f0d2c195502d8a5a1652814cf870b261aec3248ab72005037e00b801301bd4056827846a968717ac5a1500d8c9a41ca2efc5df089609fa182c30507013fee6e286a89fd70da42b7411386ae044a226c44d0bc13f7e28085050b613f5e00b800d01793f561968fae9fa318147c34b3d8c821a42568cac7167a2b42563c5a70b4a2b1a7dcc4f50b653ed629d87369f5f0d5c7cec2eb06ed3e0e3aa87c1233d084631382109f033d6c1c54f63862232ea3a8c6050d1908461ad82e104e21dd47b987510f8e031c1088747235a09427afc5d50ca53d6e2c686030d4d2f361b68bcc9e573ea435585870b1a442278cc5450a11316e30286a697bb1b2c5ee436b86d6316a785c62323593bb60ee82508fd709e4195403d842a3e34119803d0fd53b560a585372181182621f80fe8bf318242fc8adc9d93148c30f435186a20dda525c359149539fe27a86189cd7081c7714723808a447a15bc137056e1c8c0c04e358a4618626ebc3650701371611b8233007a44ea62fce7118be368e10081ff1a95317e0fe8e708beb00f401d829e8be3317c3aa44eb8bea13ac2f84d8986ae468256ec5ad15b9344e15180410541343e0bc87c29a17004400480be9a0f0d840c04d03868e184c3574cff86c2060a097c39f025d33ee65b8037053d33e61df885c99eb13fc2b341f983f23512678cc0d19d3149c29182a499cb1684063825499c3140c27e865699bb0e4c2344cd58a52165a668c5510cad044e08986b6999b06c40d78252999313443644cc1868a2bc409687c29977095c129805d208132de14f8c7b039132ce02a9040994b18ac35c4ca188860e4c2334c9d992a01841284b5d8d322d7264cc03b007a0a9264ac25704a215340f24c91868e318e3038c62991b181c36591e898873ea42c38c4282530d140944c83a22211d263fc44b096931de3068c768f8731ec3e1829e98f70a7c29882a298ef04b47bd4c6b8f961ae262fc7c10ee9316e2698153030d315e2a7865298a709cc48e4c0f8a82303a627c6290e09312e02a805704a1311e0a391c098871ba406285491ff10a3e8668380845b0d0c147822c987f0eac8c3803f046130ee3678380986f082410681f31d1930d622486330bf62e62618c6810db92eee1a18bba985b0d8482c91d2985335cc1008d36984f35140fa8d72984309cc167422d845a0caa60ec617054130668108567181f150c3644bd197a23512606c5672042150c3614c038a86194a600c0550102002c06d444f889e12d25fdc36110be04dc82c4b3d8b522cf25fcce911a8a080c7264bf58a8e094a5f7d1a923b61b0a5f6c25704a215345f4c05703c92f960b1829e97c30efc2af4b8d86e22e325eec63b0dd12f6622a8ebe97ab0dbc3c74bd19a6e07bc6b94bcb82122f2a5e7d03b0be52f3632686c8979702540bb4bc98c1a049c1524bc58b5e3fba5c6c5af0b5a2e325dfc55104a52ef63098a3c95670c6411c411395661f32087c1130006043a5c8c1b317211c361ab870c9777047c52147bb8d360864195470d8f761efc3868ab29773058c1524bb78386182c1524bb588862a625d8c17104ea1e3a06cc5630c161a3a06bc0d901ad2be60e08123054904a609491ee94c72be45318a8a95f30bbc1718af8975f0e4c8fd41e380c2078a5d5c6170545298e1728a62974f0a943db846e97470d148254ba18ae208ca5cfc4f521792e7618f8311064a2d9206bc0d700352e6e08b801a973309dc2f04b97898a13244fc4b938c7242425c8c27500352e3e26a8143030d2e361a1878f1f1e09dc2844b818726291c2334b7d909e0a9a561c64b15852de61298b6104ad2da61b886970c9619145b2cf8f22020caa5b0c05d03c92d7613b832a96b313e427a865696ab00fc1d545db8bb614225a9c3e900b20ef25a7c393082100a6374802901892cde26a83730d912bc6096817c95bb16bc2844ac38c8a142255cc44508cd2ade10c915695671bec1bb4aa98692))) (q (q (ReplayFast.packedGroup 6 0xa3e246867b0cf219fc2b185270a4228d4483828f03422efc0d2899b08622ab2246c67b0cf219fc2b185270a4228d4483828f03422efc304848d034a266a246c493091a26344ca8bc90c8224f416f89508c1319ec33c867f0ac6149c2908a35120e0a3c0d08bbf034a266c2188609040635ac5dc8f47050e24f27b0c1eb1a752ab621f8ecc851f2efc147826915593a3e07f8d5d04063b02736d0df1ab5395e72b8d3703d6353a72bc3bb17f139267368f609a9b39246998d4d03d63502724ce57040607dc7244e579cae07b474749078cf619fc2938521146a241c7f34eb3806207ac8808eb30e6611543b48390920f19ec33f86790ac6149c29085251f0206841478906a20306fc0f582871d65241e2c181a5120e160c488848d092624348bf890ea1bf398c1018ebea0b303fc77c8f2f1d5e00c422a87b18f620e424b3c43112cd3abe07f8f2f050e3b32740cee91d0207ac7574fe79dd207f47404fa3877619048624a819db22a0473b4f81946a19ec728c5270cfe3b640fe8e769503080c6b54a35834a19ec33c867f0ac6149c29085251ca22a041ba850b0cba3e8c7c0858320b228d42498a2f1fce23b251ac65d06ea3e042c19059146a0a3e19e828e946b28bc519848d22fe28d282cca3711ee3f9e05882349f470fcc77f8f471f463bfc2f68ed91cee0dd4018912703793e8e73b8f471db200c48ae8f939f460e42540c1a5150216041ba865d1f033d847748e811e1a0a1c018912722b92a065df8a8114fd39b67a084551e19394633c85210cf639440d28bbf15022a32275d03b09d5394633c85210cf62efc29281a5151a3944543846f08ce12ac20b817921bd39465df84b71519310e84184e6977f0d0435448bba402165434d8e6c8f4f09cc17b9158883f181c8884153897a22ec88084b7117e054c45b841f118a18143d3441f8cba12f40a9841f220222ec26c88b70dca453223cc6cb18b61ba42c38f80883f12f488088bb1ca212f40a988b7220212dc45f8605118a184c45982eb065a183c2fe847906e613540b7912b0f9e107c1a88377116a0d4c4588add018a1b245df86a316d1107e25e88bd08f20dcc89587550eb61db43b99195083e230223cc4bd02a622dc89584b7117e1f3c88088bb11560d5445e8479188623147c985fd0c26183c459832d05d60ddc3aa875b1eee1dcc8029195116223041b88add19913e4e25e9101117639467c388af02a64162621c6050d963e1c0398f5b115e0c3c1868ff51f261b0a23cc4bd117a054c45b910108f20d2c7284479897a054c45b84b7117e440445d913f08f21e9e7c38e5088f312f40a988b711560d5489584b7117e1f3c88088bb0bfa184c30288b3118a0cb417583770eaa1d6c7bb8773200a465445888c115ba134432491dd0a121a8454e4153897a12dc45f87cf220222ec1a087b5227e23140a988c90d9e0d9c8eb838d0f0a1aac6218587115e22cc2f185fd11561e9c26888c1091e3e4c3618623158622d409b82e108f13e4e3e78add04c222c20a9d101097a12dc45f87b5118a451c2218f930c46189c45a91511156054c7f35151897a22f42d2912b0ede46da7c9c4bd22a23e4c45e51518f921be425e912b117a169420e5147897a440425b88bf0f6a231489588c1091e189445e91471f25416613588b68f6b1b6482c477786e21b0a23cc67308f21ddc3da514d871a394613588ae883f3944063841ea29712f48a4c26d1159451e7f984dca25712f421588bc977f0c7c45d9101228a0c3c25b88bf227e0c5c3e7912b0bba2efc28451458b0e455a895c4b7117e440445d83170d863fbc59b86cb09a222ac46288c12256465289fc58d0c1e1aba895c7870f8244ac464913386c2467a895c7871eee292c45a827b062e0c3c3e7912b06aa22dc36786ab1f52183c2c38add15861b0a895c7871eee292c45a827311661e3437d912b116e44b61968f9ca2570c5c18782fb18752ef60938bbc971f0d2c5c74a9d843a2a725cbc4bb172d18b61af918c889b0d14316427d84fa1132666c325004215f4189823689d333342744a618266298285bc383216d43961cd90e50035359e10081e91d35354e6a983c31acd44a632d868e97930c0c5e450d9822e4362892c4bd097226e288fc011001202ea88dc5530a11446623584690c2a00fc1d34b55881e2d522bdc20703da3a6a10fc21f0af52d265a48d6703ea34f2888c3470d5d443e18b830d0541442600b800d017d43ce0d690f284bb1f6412e87dc950312ec25c8a80a20312ec25e88c693eb12ec25e89f4a1ff0c7c1398b788237003413a811b196d2bc61a28af0a1cb111c87248bb897a12e445d4e5b84ee396a87ec3cb1de143d611791e6a1e706c41194b09897212dc58450d7a1ae232a64ccc99209143b62be8020a1b3112c86c4ed7897212dc4b94291868e1a540b6832b05221aba767cecf0412082c6b34ecf9a9208347674e1b8a46149c1504b4983e6083474f4b478a4a0ea258bc4bb096e2c5a513ce1b1dae0acc7454a258c5238b23a9c7530eb527de25e84b9096e27da511ca25091e12545114a25944a121c5134b3f968e123c24a8b3e968f2d242438b469a970d1c8fb86ae986f30dc6a581f5041634e26a5cc371a7e07c46a550eb84ea43aa2cec4f90b3943ae1918277089d43a68748d3d03d234ba874c1ff03e63912872c27521d5) (ReplayFast.packedGroup 6 0x294214ac6950d2e0dfc27286e28083010414a450d83ee425a0e2cd0123222fc209ac4b101f7104c427841081e70ab447440ed877e143407d803700b2447419384b1035a03cc09a80ed0126006c0e290d920dd07161938315038a072c296823681e70efc079850d01f618242f983bf01e6143407d86090a2a152c2e785a28c13447451d8327062a325c3db85151f9a152c0588ce3046e03ac37f450d81e628ec2868c97045f28ec11787b68a1b03cc1df83d30c12143428a46098c12312403290e30bdd18260e787b0857f0abc53240fb81e62dac28a854b16fe0efc51d8b770b862dbc3db8533064e0c5415f873f046d03ce07980fb078e06b434c869b0a1214362a5860881f703cc1e383cb077e44e402c8b7281e728ec1df870716ee016489c8a3b0e0e2ddc1df8059006e44740d68a170396315401a8cb100a30f04663403583560a041c18327096203b40798bc7174a024c028801b006a03ec5f5850d08ae331a51dc1ad0a4e1bca51ac5cb1969285e34d8699223501c634d86952102173c2e28cb900e233ca4f0c6990d2e26de2a88650920f1a6434b8c5690f32dbc1e68b7290ef19ac80747b18b7617ba3d1c5110d321a5414b85310c3e2b6c228865d071e3e7c24647318b8e338a383c3c9198d16ee34d8327063a1a5c2a58ee704a216ea117c5150a96338c3838ba5045e170466f47078a2a152c6718327062a025411b82bf0dff171c65846f38d361a6478c46eb8d361aa634b80f88cff0f2c6964667855e0acc5ff465b8c56321c63282ad182517ce2f98c93078632b2304c5c5199d17ce1e383cd191d168e2e28cb88a2b1a6c34c81ad0a6614221c4c51508aa0fd41c4455f8d361a5c2af85c501f232022afc69b09621a6419484a7035a168c81185090a6a152c2af85ef8b8a327a2afc5110b8a157c3338d048b57171467945a38a5a14c42d1853b0b9631622d1c5cb21c233da28dc69701c513c68518435230d13be2978f7a89d716142c1897a8927115428d85f2891b14ec2af447f8cf241421afc35f200a16ac3938c6a88c31a5c5c6442d868e471a212c2e506a1103628f87b0837f00b428e81be87cb08940ff8a4c87230c8418d82ce83ab007c0ea428f88fe464a074c3bf00da40da04dc3eb082901ae036854300d60efc2b44097803e28ea035c67b0cfe025c0358d4f00da0f9481b406b8cf619fc04b806701d23874844905307e6012c036828f1d9a45e4212914f1b263ba46da801f010a01ac37f86f3044e026a147c67b0a8619e433f806d012e03a41eb80672112414c211828f075232246458391080a103482a4391812e01b41eb867b0cf219fc03380e921120ea42a19053051e11846448c8b07220bc4206c47f07690e460368543082a464c7e183eb0c663d12147c06721120ea47bd83b481d3025c1eb8daa812f19ec33f8ebf1db219e477780e91a9e20c43b58707004a025c0bd8e9100d6012c1668e1c82f7013486840e98a86016486340978cfe19ec75f8ed90a860efc249406d89e2149433d806d1dfe19ec0368d6b0cf619fc2b1806d1db203a42938679004a197473b8f470e960aac51a406d81d2025c29285210a4e158c285867f0cf219ec32e806d02f60a3c6be8d371a9e00c422a828709d64572147c67b0cf219fc28585630a4e149404b80e90a4201b46ad817b8792398c7878ebf0cba008c14381bd0e961cac39882ab0b6e1e8c2f784ef1b56431474b913d1c45043681d81bc80db01b46bc83c91e1901b632e806d07923afc7878e631b56008c711874b05560ab48628e9680db160c2c08d371afa356c22a806d00623e4a074c0970a4a149c2b1867f0a8619ec08680e91cda2a041e48e571a6e19040f58bf900ca0792074c67b1ca2043429285270cf603a40fe8e6281d303a414785830b02043404b85250a4e158c285867f0cf2150c33d83c120b2382c3208be91d6639346d58059026a453c871817b1b1a36b470980531d0600ac15682450a7a0e447c581da851f1484293867f0a8619ec740805703ca1904705410d8c12025a074c26d021a025c14785250a42149c2b1867f0cf219ec246826904c6258c5538abf081a08d410a803d15ae02c41868b0f085a03a40798eae81d3168c074907504a11236136810d051e148429385630cfe19e41348263154e2afc206803d15ae0b7c57686410919168e7478eb50792351a278c5632229074e01881be82f7398c74284551ced043629086790cf61a9a04bc28f0a42149c2b186790cf6074c2d18b0514ce47242788c5b171e1aa47ad89e115a62bfc5518afb021a06dc04b85851bb605ec6c545a383a6149429085630cf219ec1368a7918b62e3c7ad8a71145e29bc2c28e4883a7158c33d85430cf219fc29385210a4a0a3c55681d30b4609b40cb88ec8b4709b42bfc4c9136d074e27c850b15a6074c31d84f70a1615fc5838afd1f2e169474182871ec915fe583887910ee3afc7778ee91cb217942c0857f10ba1d8437585a30b623baa0e9c87914ce2b4c43b862315ca0b7c1388ed91d7e3bbc7748e59120e17942c0857f15fe21743b084670dd6110c0e9865b16023a445b082b7142d2ab65568bc915fe39242c1840d15452ab6135826d081a28ba51acdab218a38bc1568ea4920f2f6477746098cfe19ec2b185251db2150c75f8493879230946a7448d861a0c3c6d583bb059d)) (q (ReplayFast.packedGroup 6 0x16dc086865d0582241c63482ab1f69043666d8dab182e00ac620802307a6081c025806f20d21e64289848d14c101d60158c411916071c5c5820307ca08bc0868cef0a260afc4838dab19b6305c1e9804b00ea3e8c63442bfa0ea043468a82bf0d1633bc645802b1882071c5c5820318d21434624873907963f1c6548e43087345a45fb42bf87ca071c862822f191600ac6208b8b04060afc634410d87ca08bc645802b1882071c5c58203062a0c8c66d84391a2a21a468882a10d1a0a1c2e9886f0e9204346348ca90a4a285a434c5230de610e468a81c71716322c66d83e5045e00ac62081af18d20abc3a48871050a0f245fb9169195110e61f28c8b0056310434d8699062a0c8c2a18c0300da19e407485091a220a841438868845f322c32e822f180634543348cda845f08bc66d43e5838e2e2c62c8cef18ae06bc50b802b1882322c0118203055610e4688852f19520f2c2948cfd0776052c60b804b07c9316662b81af142e322c0158c41038e2e2c10180230a4614946888ca922ba1ccc3b4883119b5315e18e832305a236ac1674c038d321a5c60141c7838e298683a8c68838f057460b805319160ab418e8323039e0b3c34d869914c2241c2a781c701d201b44388508838f336c0158c41191607f434d8cef0d26071c41a90711951298660b81cf19b600ac6208c8b03fa129c2568d15090a11cc5304c49863a0c8c31182d1203130ee0158c41187607f46454c3b805631040ff81671715304e0be846908d600fc2978405074d016e1b4821504e63dfc5d88173199a17d400d805b1dd92ffe1b38cc8909b14b450843f9909a01ea1fbc3f707f236641fa8d9487f30fe41fd8ef087ef3c546ce83f71df90c2618483768c5b18b47b8900497f30bdc8984bf18c0e479a5f1c33108492f663728784978f1b941c64bbf899a1b022aec3310ab92ee636c838c96470d8c5914bad85ea3c92553c367154d2e361b2856e96ff02b41184b618d9e383a591c2f522a52c3e5e881ed040e3aaa583c20f040a34da582ce7103fa08040f48e8c96030d9c3614aff9e52171478f4afd805630ac611845518712bee1128cfc957f0c9c55f4aed83fe07a41008d3e95cb38fc0f98d2a94630cec5184ad7844a3632569c0e700f52b06367838c957f00ac1194aad868e4712553c34118752a5681a8a4a92cf10bc4b34a658d960e32520c02b22411ec60908a4286af0d5c3d84a3b869a05f2518c2f5220d1e8e19d87a290ef181c1a382a28f630cb47c18fae85c309c41708629056d1ebe72581f31a691e9e29f81da8f4709cc17a82a28ecf09cc17a874d86c60b3a389c60d14811c1e12b8bc28dff133436684e68dd708040f48e9e8d530d94813466d83e23a622f7c5c7209916ee26884b4881b00c420645ab83421b8a2aec35706ed14d60d0843e87cb14641f2451589ea13f42cc410d8a3a00c408684928943184c3d3445f88d246ac235407f8a3201fa21cc66d0e950bce20485290746117c35088bb09be10e2076c0ed1516157459140ed8ab6156453a407f844a07f480b40718a9e41c201ac04500562a543d7402b835a1a6434d802b0a661c8c140807f006a16ac2dd8c7100e2114451d8cb101da40cc2d140ed8d3612c419484a7189a40948118b6f0e9232fa038c03500fe01c451d8cb080e300d403f802b0a2a01c42a58cb880e301fc01a8cad0b7631c42d5802b0a2a14d439182810a6603b434a86970b42082c03887970e9a1dfc17984a106ea13643718cc28b7701fc01a802b0a2a16ec658854b0b4516ee03f8035195a00ac3918297197a14cc0208be308b212b423590a30b56145434b85410ac228c465c45ab80fe00d4656802b0a2a1c8c2dd8c71052e32f433586610b5516ee33486710b5732fc2a18cb0806b00ac3db803507aa3f32117cc8b0ce233ba0bdc3d5214500d62058409006904d61ec906e81ef07d41058c4480ff00ac2e7822e806b0c9c18a8236805700d451d807f00ce00ac21183e920e900d607b8a3b00fe00ac07685c9192e3154012851707ea00d480e40f7826a28ec66f85cf005501fe51d80f700fe05ec09a869b0d5233ca09ac02b084604d4383417b8b8600aa03fc0f70056108c09a80ed0d360c9c34c831d035a337c64b8b77109e14b45d28a170a120fdc62a854b19c6094c1208ac100fe247a07bc02b01da1a6c34c81ad01ee05ec2d58c9719c6152c284853119ce331c1c487670e2605740b1816918162fac63c828921a916ae2e4802a82f700ac2e48b7681ef16fc015ca3b01ee1bac67187b10b8200aa07bc7b10b9600aa01ad02b02f500ae076869b0d3206b451d80f7192e337c427852d174a285c284802b18aa14d42a58ce3048216ac5bb803700b20f7488e8035039516ae0f9804d228503de34d869701f203da2afd0750b75071683d8f9f10ed03de0d681c501ee285c296907507ba1bfa07bc1f5041a2d8c1ee80f7223907162f780ed0d3612c419484a7035a07142d585c5109e14b45d68a17204600ac62e855f1a0a1e8c07a8d00838b1e547d380ed0b8a33cc4278bad0056333c3af907b03891ec634d8695026a299451d87b09547173466f4a818d360c9c18e86970b62038c2a6825094cb40b465a4a4d8b9e337a3d8c5cb19611c1e34d869520591bfe1068b7a8aa3058c5f542c18d321a5c2a882c10ca5182653c8a710bda) (ReplayFast.packedGroup 6 0x123433186588563030c028869701ee0c8c18e8075052a29dc33b82d114ba178c34a82b10dc6299c160805504d628ba160c69514f20ccc34b8a7b00ea12c427282c10e1a064c50742c1898a1a7c537857d08210ac634a8a7900ea1b6c25d8a74852b030c028869701ee1a5453c80750cba1b7c36e819f0afd08ee16e835081d701d407580390d2a1a5c02c8081034616aa075c051063a0c8c03a80c302ba0b3c07b823b056203ac14a42b18cee241a14ac69714f60c7419182cf14ba129c25684850cb629ca11dc051063a0c8c061815d059e00ac07b83150d2a12b41508467047629743048c8518c20ab4608423b818603ae2f9855f01d5088e33b859f209e11a20e9cc75050e334a0e3c2b117f90396191831d05a231d462880e519ad06d65c3802b16be2d9c18e832316c60b44072c1eb0369030e0e381d30d2a1a6403a8051044608bc0158327062a0b042928521046612b4233802b0d2a0a54061823b01ca30ac61c8c230792182211dc4ad08ce1a54642823b0c11039607282251996326c67b83c90e6903965178a2d050e328c1e48cd281870a540158b6716be030c0728b82852b00ac14a8b6703fa2d7a160c6f30a0215a214ac02b03fe082460f423b98ea31b41e48b66844700ac18a832305421a042b641d3838e014403a84a7063a0c8c256815d02c6088c01980f1211e0b3c0e984851c1508be3408e34844700ac1918051062a0a7c03a869b064e12c434a8697095a08c411d80f5044608bc3d58469052a148c15f8a9b153e0e1c6498ca308b22f7a15fc02b057d0a5634a869b04760a5215fc2bf183e30e41448bd6852b1a5434c802b06460c5414f84ad08d2187c14a8afd057e2a6c55083870b02326a15fcbf3050e0a2c5ed429590a21bca11dc5210b2d08be25684a709623efc1938315005608c403a86950d2e03d411187ab139a11a42618aae8447105c20a852500720ea42728c3108d508060fe81e91889074e33d8c02838f014403a81d3005630bc63c8201038e0a142a8420180560c541918be4838f00ac6178c7903fa1a6418e86970646071c83a82011b56153c16786530cee331c64b84ad19ce119c22a8a528403315463c831d064633ac16881b4838f00ac6178055145a089411181c683a72ddc18e8323040241d40e982d084032ddc86281d318aa33ac5bb804d005630bc63c81fd207a1cf4834802300d1074e62a802b185e008c63c82030d320c7434b83231b56153c60582cf055a194c32e86770e96339a0e3cba52142337a075c5c50b96333c67983c701d6327a0b3c02b040207d460d405180ea0a5402841618056144c2878c3882a321e41e883d31959043610081e918a9030e0158b5f044a2dea028c10d00a2030c0a88aa31961054606185cf146903d601580f5038e30ca07ac22504462ea2061c0550d361a54295859680ab00ac19383150462428455f4051821a00ac02a8c2f1962325c028822101862ddc1e281ff1526013483a8c5481870c9c18a802b04620884617851f0062058462a81e9202e1ccc3b48167198e2fac1e0886080a3043402a8c97196201440868055018600ac61781ff16ee059c5f58c97095a331c234845704d22aaa061c10d00aa325c65881d30e62331c34d8695095a3e6c66a920119ce1154538405583a601d401585cf01fe08042d18c8f005603fc34d86950d2e01545b783cb018608842cd8fb919aa0fcc11e8cbd10ba1d847d385b70f2a079c07a8cbf0cfa08ba061c3cb005603fc018869b0d2a030c3c483f30e6616543b48529197a20c4656405584760c7428d80551dce054211dc02b064e12c418a86950475015602a8a8100660c8c25680872179015602a8a808477104c24e416180660c8c25681af02ce015c8478161020e027a0e9c10d03a6172c2e68cb0845f32fc1608c4c83a7293465a41c7844e2e520adc1e903fe2d8a086c0750d2a1a5c343837f0dbd01d60158c4102b601d467781ef14c101d60ad8c3b17ee043468a80750056310418a8695064612b42a290671a220a9c14581c7195211b422d8adf10d61bcc2908cfd19b6174c28e866109261e9437a858303a5071e5fb802b188234441458323062a0a9c34d8699095a14942848cdb08d61164435415b99b6043468a84a7063a0c8c25681c71952056c60b848508e60eec63482d905662bbc1e383c919de382c5c5415b838e043468a815b22c633ba0adcca900ea14e4332823b02b62fda0e3c10d038e154c2a28cef045e0afc1e9815d17150afe08681c70aa615141178c6907ca0afc5c5422f9a2a33bc3328c69094e0c7419184ad182e121416c847305662bdc3c184390d11071e0868d150056310425384ad038e33bc289822f104e1e4c2db850d182e121483183bb18d114360868d15038e33bc0158c410a2608bc41387951f8e0afc5c580230f120f9463481af142e14ac57d43e58056310468a8cef0a26209c011879920d242aa15fc16100e908be0e38cef07a60f345c58cc300b2438c0758d090b7a33f20e3c69b0d3214947a283b8821b01d416d86990d2e153c6d58c17021a33bc03582c118061944634847100a6071c31082ab19b601d40158c411952147c85b816517ed071e0868cef19b6153c16b869b0d3201647a28b8b0a4a0f24654410d8a9e04346128b8a821b36ac60b807519b600ac6208023040e012c1e9806f0dfa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x238a0d8c355035a12f440082c103621d543ad8f770f821dcc0c0818305be04cc06389bf149626cc19f86cb0c0a0bf44e389f123a61dd44d785a10c460da47c882d30d1e077c187827b0aa10cfe25e84d9203e14320d8c355067e270c0d88f870c2644b44d842df88860b041aa81ad030204cc16f860f06f30e7423342df897a06b426c82df0dca0cfe3028f8703610b7e0d684bd05be26bc80289ba85bf134440082df062b1aec83942df89a23fbc10e843885a3134421c86c4858312f40d6838d03610afe268828386820d9c367828316c10a863028bb4851b048451d42439f0e164c05c8a430483464411a423f8d9601ca117d1951fe644ca0d9c605069a04847ff8a3d08de428451d41b1935a09ac4da41ad897606b447d41af86ce1b4c12c41ad897612f40cb89c481872f243db871280ab1b3416040198696164c8cb4015845e141428081af036206cc0d6801904820cf487982310afa00841218055051a16cc1bc80c300ea039c00a407580ea371c11f8eb080ab066402a4243836206cc34b83670655015602a87f9104206c40d6833d046202c4263888c80ab132402a42418032090c120428d8d2a40ba121c26504da20ba120c01910b6098c41b4019845e06c40d6824300321f94120880f0542194c14642a190f606b40d88241098e203a146c4c91101006611781af171a006434b8fde848708bc13685f3048606b40d88241100109761b8832a848709b426488430ca6131c41e424186922dfa117c00f109609b4416410d821a48720c2cae503d207fc69c40db85ba09c4146401986ca196200ac0150032061406d422782ca11a2112c2fd1da9080617e85aa836f1b4412c410d8eaa3ddc3e0810c82cf04dc245410d99fe33948e940f58996139a078c5f10ab9003e0078365034209743ea40c383421f7203ac243048236ba02ac1a10f9d003e07880550342066427d86950a0a003c00c80bb0b2e03d202ac16709f6141c078869500ea186428285811a22030c2cb8cf70b9a0152061c16709f6141c078869500ea18642c086970dba344203ac0f100ea182406181af035a31a40f48c4081871a54061407586fe059c30480f1062a1a541c08075021a030e42184bb107d01d634a81af0a0e06cc117867b05a206dc1348833106a0afc03a8159018506de0d781ad108e20b442482df0402307a0b3c0f1062a06cc0d68167036e0c041c08681054106de07883150d2a06cc0d682ff053e049c60e416781e2199c086c1af035a059c0868c2e81e306c40d980f106821942078c22501e206dc42b833f0992200a0dbc225036e03c60d8801503660cac0b680f100f506de1be833f044a06dc07881ad044e2b5a078c00f003203c405d4225836e196c1bd822503421f62112c33f001e00643338227044a068405d4225835e06b41128ae503e2361232dc1b10366194619581a10cb506de01081b71f1d179632887ae867739140fa8e72836f0cec333837b06fa19fc34581a1035a1f640ae81b70bca1f8c16f8e588d17199c1bd81ad035e141427d85971a9919fe0d087de8ccf06843ea465b801e005400c816d017601ea32cc1b103660cf487990ed0655194e2c9834b21e519460ff81e91a8518260d281a30fca068c2f9c26d0fa917960d781b30e9916e621a84e68b57052c86045a38c0a3dea2c1c6e51f51160642a88470bd2215a167c30d059d108621384208aff184c89a455f8a8a422a2a8c21d0d5e14842844431886210ac4b4451b93322674313894c89d713ac48485811229144e12b8a1104a1143e2c986dc8a1b270c8ca89be84171434287820b041234c2287c50d1caa0834695450d83fa368a05ec011001202f2245c48b189d13ce3788180893b09cc8e0449384e60bdc151448d8b262aa210ec21d228911b608a817c88b73de4802428385061b1221cc6490c8614221f2c59314f90ca610a8fb104a23e3442682308647133436a83670d890c2e26886c085e71b341a386aa8583133436282830d8d008e01181ed009a16e439b42bb80fa01dc00d42b18a2201340fd867f0cc6123214ac6131ef50a1e1a59045171e3ea42c48508850715248008fa8842718ec3a041d980be0eda0e9c5710a961422034c049003e01a20e3c5d50cee195a0dac6870ad9058601f8b550756054629786ae81ef15cc04583f081d70ee427e83f081cb134431c86c08187199c0e38c4480eb00ac6438c3d050e343201dc03b0575014683a805080ab139465e40518186014403a802b064e0ca418a832301ee03ac02a815102c206d407281d916be2dcc5c183c716d614bc8b482f30e7e0a7c5ab8b7b16a208e40e941d980560c9c2588329062a129c19184ad07a60f2c6158cd3192614bc8b482f30e7e0a7c5f38ccb04721c2c0e9c285045228b20dacc7507a62d9a0b0cb6307a63142072c02b06460c542f182a101ee0c740728b5f050e06d46d582cf16b60ab452740e580560c8c18a85e3054203dc1e98c2b0046074c8ae80e50e5636ac2db871d180d0156061855500a200ac07580f7062a1a5434b8323095a20e441d8a7914f60a5453b82b1054205843478a510c460afc19b82c10c1217942338055145e07640158c1f044a173c63e8c7108123d3a0ecc02b050e0a0c5af8c1b0a76013424685c503b21e54359835b09e61f34109830a8583058407b802b190a2e0c61c8c610046) (ReplayFast.packedGroup 6 0x2bc0ca84750312065c25b87f3083a04843f8441d8ff61fc409685a3083a1f4c3f0832d243a044c3aa875b1eee1dcc67f84dd08361fba20ec7f1025a1f8417587f6870710740ca429583421fd20c5cb550b0102be0ca84750f4a062c3d08779114a227445388270f4a0afc43f835511461f641c180af0212048444a8295023e21b214ac32d0bd611741bb40af8f4a228c15f887f0fb2134451d80af097e0a54339832d10d902be3d280af0fe919ce1aa83770eb21bdc2218f7b0bc619cc3118485026613ca3ecc7a505b60b94175887318a621b23e8c1970fed1de60ca84b70ef21e560cb87f08ef3065425c8779032e1fb23bcc779032a1e843d78795051b1a542d5828c8f5f065c3fd47ab832e1f9a096c4430c2604b4235477988ea06543b6c1970fe510763d28782833b1b9c374418b832a11d43d2819d0ef2062c20e84bb113a06bc43f441d914206bc441418b8f4222840c5835511221e94452842b09ba1f643c388670eda2e4c2d0841c8f431e9425d8783832e1fd23bcc475032a067445487a50976229a0cec783033a1b2c44787790366226a3bcc7a5096e229a0cec7830ef2223c1c6885904d622140ce87fc8ef31e0c3d0877911120e3413588528ef347a43bc91c88f430d3403987a50f4212dc44e82bf10fd1e8644982bf10f91e0e3d287830d9612e4453478387e60d3403984be8ef317dc29481d301c906563d2881d0ef21e0c3ff87af03291e0e3bc83610ef21e9440e86f98f561adc3e486f9102e10ac20e41958fa20654408477988ea206c41284d10ef220443d2881d09760a0c4114779904a1de43ff83550f4a207440b842b06ba13743d088090f0e031c1b8876d083a09ac2d08fb110091de60c787d088eb1f6c3e8878308ea1de437d882f0fb620b441588108f071f6c41688110f4a207425d8823096e20643118783103e20c4419c8250f5f1ebc40b48318c0a0e0c11f86cb061a1a9c34486c31dfe15041eb900a8f071f6c41688110fa21e9440e84bb104612dc40c8629101a11fc40582eb0f0620be0c787fe8f071e943ed881d105a204425c84b71032205425d8823101e48743ad87730f061372416c7db03421f42415c7db0f4a207425b88190972205425d8823101e11dc1aa880d08fe202c7ce881f0c0a3e1c13588048fb71e940cb87f50fb6065c25c87ec897f1e944148895097e222a414c4b70972221a3edc19703321f6c3d287f4904f062441447db8fce209c3d8826b0fb5209e25b87f090431ebc3f7480f865a0cbc40587f910091ebe21587ae831720ac0c587fa8f0710ac40b4161869a058451d804303ae0eac295858086bb0d743ec475385661e0a22ec75308b9200e265907290031b0400d839f08d11fe63098f868fd71b5c1c647e5876a0edc27a8009074d1f8e1d3917e8fbf153c15447dd874a0e8c00491388fb303343d047d786360c4c02a47d586e201523e7c5a502251ee613982f712391e863d081828f531fbc3f387a90f5f36242d2876e8f57169440b47a98fde109c3f647a58f4a068c13687d68f4b06940d187e68e53133436884e688ef04dc23b87790e52292a382c62906b204dc3824795904a1bae0cb87fc80470acc011433b8dd60cea3c9c0d7030d08ae578812d068a3304115829e817f08ac05f478984a22f0a3b4cd030c262df20fbcee31ae607dc75547618b0e14223a6d10f18410b1e1638ae1168217b45a5474b88122e6a3a4c7491a9207b4729474983d607dc697473f9c8a080c745425b862e096a39bc3710add0a2e3688bbe837b0a2c0de462f8ba6198431741bd979e06f204fc5290ae61422007c00f013d0a0e0078282857f003c15f42d1801e0b4215dc00f057510e6007843883a7003c0e94287801e0a1a02ac00f00a9016e007805a80e3003c0384479801e11e2379c00f0de51cd600790e48e67003c6a545db801e176a398c00f16850dee007837a8e57003c795470d801e2b722fcc00f0bf1035e00780d68e17003c561438b801e0e2a378c00f0f5118d60078634829b003c0a646c1801e3eca359c00f23ed1ab600787b88d17003c8384681801e400a33fc00f0d59199e0078ff88a13003c284401b801e006a32dc05321290a5e02282968cb307fc6a241fd83e634da00ac1f103fa34a2007c00f04d20052329c4cb0779003e00788370ca609ac416400f801e194e110801483df47940f78ea703da35b20f7c20703de3502328cd19045235e2304cb0f17a239340fd8e7c83a307446d7403780ae00dc2988a408be709e48ec40418a6601022d9c4a5094640245e58cdc8b5705b42688443210e21d2074c68d01d21a4a2c0c34d0d5d0a5e14b913a8abb06b45464329899212ec4e0409f86d2085412881dd0d2a0d2c194809f02e21faa194c34b0d2a0da410a8ccd1fb20ca2283c4d10a0d09ee0998c2c836312e40d89125032e23ba0d8c4b7097a06c44de819711e506c61ba81b10f620dd413d455184d6238a0b3c35902cd14360b78bd487130f041c4450782964032282c33d1bad12861b18bac88ff0d1c25044078a4611fa0dfc28b037d0b0618c82c084271b4410940f7880e03da280c58b156d13ee1ee90e6891700ac60d437d80562d7a15cc36905710dee814838c867f0d146874321864243aa193c31721fd0b7e290907e845b00ac11642d385fa2cf2160c327173909ee0d8826b032e)) (q (ReplayFast.packedGroup 6 0x2e411a401782da1f4c1f4801700ee02cc11a43838b4606242688349075e12148f68449089602cc1f087af0705062e26c843f041e062c3e98ed684bb1a5c10a825c8fa702e42c984188fa3389478d82b320ea3a623e7c355225904761a4801b016604721f0c349016640fc08ec11d02f909365dd824912d60932124c08d09b20f8421f843d075e290c0ac824887c302341f083af0492168c10743e1811a18e4268869702da3b5c05c8a4302b247b41f04441928a25241c38942849b1364373844112ce3c72124c1890c72134434b834902da12148f687290892112c059817d023a006c81f809305920384364832b049a080412447af8592038436485af0be23e322d1c149028202cc2d142918e52052400890d9023e190c32485f10e66472410c86bd052205ac15d910a8f5716248c185808bef1184274415582aa053c00d408d811a0a864b2812d84da23f2046c08d0bee1eac3d782a1025a12e44bc893312e20cb417587ce8f773f5446847af811a3b5a3d5c08d0f5312e44ab47a58976268a3d0d0750401045608a88748e530d2408f90d90e511e4e4cf85ed127517de04690ce822b46ac5da408d89b202e4521808d0f263e1c5e385f70c060f94071811d022a14043a183b30a111e562c8858b0a111e4e3d8820e8e871d0c00d420f897612dc4c6408d80be290c5dd80b906920624046811d022a006c1f68231233a083a3c4c64f0c8e3d120fcc1f903ed1e0e3038f8687c3104c1f0841485331a2414c86908ac315842b1850886df0dbc3c94779889212123b6c0eb09691d0e81f90108adf41d4773856e8bc311242f04017802e112c82f472b82962fe211dc32d04751c960a487248e5305f4059c0a301650e0e04983828d0b110c34247258282006a378c3af12cd196632c8e4c86c70d8c83546ed98b61d442c386348dd7077c5b24637869601ca059c0b3003509fe08f86070606107c87a8a3a800f03f400341018d8e0dc41a6816d0d2a3234365863723d247242fb86030a2a1c345b2861b020209fc8848a3a8c6f0d3436591e91eb61cac2fb86368d8f1b2c5c78287208a18de38686370eed19fe3658286800f04f438c80068c1f18c438645f18b1e162428445dd8be22f8a162c2c50bba3342107c723082d07e610781f88ab710d45c040af8d323f62003c0af000d141605786ec89b710d4394448d8a9e2d4a082c4e51dfd037e3dd810501be09fa210c5a9019a4014392842086cf0c0c5db419f89b6067c46d81d18312054a0cfc1d1132212340cf83670d9e183a0e8c19b03a10d9e0cf86c7071a1bc20e8c1d112ba1b1c0cf834b091a0d9c3ea826512490d9e54481d18d8e067c1a5848d06ce2b0433f86cf132223d40e889250a0a0c144c0843d13260bfc215855b1e4e3034290803c83a31b1c246819f0d9e074226dc991034a183a0e8c23d02fe0cf41b3838111ea260407082fb019a252c5f781d0891b265c24689250c5a2602246c19f0d8e1bac307848d09b5067e4ca86eb0c1e067c25d89908e5b0ccc37cd1411eda1092375c6eb0c1f183c4ae46eb918212f4375448d842a1234378c4b912e91bae0d289908d8f243c13488f48c1f09b447a44db833e2642269c39723e511b62a7846c85a3134418683130d8e47fc168447989a2110c34a86a71f52183c186831305a247f436341078a5e0e8a057c107097a02ba23ac60d0f4511b61de8ff105f3017c17c42958c7a18cc28441078f4a041c14a887e88bb0cc409b84f2883b0db432286c886a311245cc430b8ae63ea20c3c58f0d5d05363408ca0820f1e94136884081b7022c00d40af815e1e943c1881c816b134c0a68186815f02d425b84bb1032208c06d87b5102220cc05a84bb104612dc40c80db0c0a12e440a80af09b608fc23c86cb061e0c3440b87ff1eb6316c7fa835d0b0e20241c5870d0eed036e05a84bb104612dc40c84b9102a02bc40f8497091e204c40d8baf177a3284084880b0bc6041c408880f05d60c2c283880d06a21d0c06d430b816a207c08388331021041e05a80af0976208c247881b03220afc3ff882506c21be205ac41d016a065c41040b58dd602bc25d845d08ea02d43ca84870ed902d605a8107075a1344414858d0b0e14240ca843908921a84242827d0ce5041e41480b50b1a161c0ca8197020d065621c82d106160dc40f041078d9625aa05ac19523921b2c0cb882912d6134434a816d075a0ebc05a86f1082d02d60cb81891f8212ac8e482bf07d60fb41c18179080202e405a814123da041c32686bd08720c7c24a83e917d21e221c1c34d147611b408e801a832b0d340b0818b072e0f540ca91c90d960e0c26883af0e5a0fb4202846d00351cb634a816d082a1bc625a844b016906560c581610806065436586a1070613441d686f0832b2d5451d81610b0e100c0c5839502da47a4038819509a20eb42eb8508832b062c1eb838302ca1a420c5c34d032a1cb40c58a3a8ce7052405a85a382b228ea25fc5290c3902d605280b50035125629185210b0111d625b889888bb12ec22e84750f5e0d3411f81b30972223a23ac45d09761ebc3da819703661ea222ec7d1015e117424b819710ea12e43f683930fd111760cb87f7032e123c3f943838706227c24a88928707123c2438896815f0e0c25d80ae832b010c8b491b30b0102be0578195083b06643d540af8706) (ReplayFast.packedGroup 6 0x189c1a580af032e1bb42c9838d1ffe1b2c5a284c3140d02be05786ed0c4e0d2c05885931f1a186c33f83310c4e0d2c05885931f1a05fc59d8acd14c60d4a0bfc3310c4e0e341ba86e5069602c42c98f8d04ca2aec3e382e502fe13cc099837b09862b221bdc4d106f641ca33fc627069602c42c98f8d032e19fa057c0af0c4e1bb41c686cb106502be3a28627169a02bc1328acc8e8b1bb4313838d0cba0dd437280af10911bb61ba800e8d8715dc81942cf861e0b3a13cc2790232469217ac2f504e6386c2b382cb0a861282315c361026e18ac3d98ca48c4f212c31381a11549189e0d0884b0c4d18ee41d86808b070d1c20f85828717459c20e421d8d963d6c11f860518b60c3c1868ff50b0e0e2c28486c30a821a220a6c21d1f22077c0a690748bef0bf47ad86ec87c332841f0445b86ea214c3a38ae0884b1634399417f82fe2b2c1a98b3885b342e416c435388b60d4a18ac31703870c7c13b8512801f18ec007818f143d003e31d8b0b03862ccc0cb89f906620994562826b1562003c579831505c629fa18ac1130b4a2c9a0e1c63b104a2c2c1aa8695032e27e41988857015e1b1c5798b2f14c610941ac84f30eaa2cac0998f770e8a17dc0e1818315b2031c18a485784ca2b12412c63b161609ac558431589a2130c1388b29062a209233fc26513ad18ee0cb863b098e215a007c00f018e3dd433f4857832e215613689c08fe71fcc2b644e9869608547c683710d2e2ec427485af0b5a1cca429d07705d62a2a428c1d31f51078e1b68f2522a6078c364484d822e048c00d473784da2a3233fc26d150518ee26389ea8c37099450a40e78c76186c17e867f0a821a42057c21506e20d2c00780e701aa2b4c7c685df015e17c438681df0e6d20a62218828909709ac1368a3686a310e41a8484984da0994524483384da2a3a3e3cabb159a28541acc2e506b10d4e90e837706a628523a3c2ef14a9189e1348a6a8613070400d4055868e015215ac8331495073e1aa862705ca3dcc8dd80c70f8e1f3412a87470df6073c18482b48e171c2c364484789ca3b0a2eec6270bb9210e1a586af1a063712420c34b0b1e148c357483f874e002c00480ea907b3bcc78983c91abd20ee2a283e89073149c15348378da2478a28ec639051506f628e81bc906b086c00d48338e4e1f2c65241ff83fe39da418c34318c51e4e10d879285470c7c18882a2905f131c45b482d8b4a30b2415c6d9155920a69008478904f0cbc1968900904b3fbc7858254904711245c248219b12242a3c9c369207102b61a480ad1f1a16541a48215015a177a362c0d301aa006a2fbc37109a2477436286430b5e1a5410a834b038617c47fd41c386960dc410a8bb10bee0084666857d01523dbc35784e9038617fc38645f786e208543c991371ede02a40e185f6903f061c00d45798af20fc20f1c54d03c515e62bc832a88bb05c4825435986b211723b4c3470ed116ae34b85aa86ff0dfc105481d8956304a0fcc1f90ad91f662e687d88ce70504339422b863e08aa40dc30317e1206600b819e89e70d54279405b8686016a0e2c3c70389205e1a386b30d55205621589e48b771b2c07243399242169c4c3421f87de087a19bd0cb066e0ce2158c3cb056112b625685ba902722c431688bc90230a4c79b480f925203344c2480d91ca23c447e862d1195005e00b880b8332054a0f8c1f11d2207cc6a741f1841207c2404d0d9057520164bf87ff898622f23fecd6701fd1fee76b87b5219d1e6e7e6879b0465008e29f80228fef08340f98eaa8feb08340ff8e7c881b413c8fd43fb87f610323f9c3ad0acd1fc65838d728fdf08645d045898b12417a2ddc6970b7519b63368ec08483164c1208f868fdb13445e647e988920bc23eac64f05a917ce83a910b05a9053e0a785f28e9303fc3a48d4703da3a223a4c2031ec11cfe3ea87490e7d18f631e845508ae058c6fc463d9dee058c22c8dec83f318f4036856883ef07dc0fc8d4f03f63a423f3c4f521f51f8625784ac8fb72bfc3ecc5c10b963c823eac7491a7907d669d81f51abd07c60f88d448bbf08dc29682308baf175c76444ad895a177c19547d38986256a19bc337066a27ba3e8c3d3078e35423d7c4bb12c51eae1a18f848f2713442c4858f08c210e47f74743824e2eba394c3ef09d902f687180bd046d185649685a9130d168e35d85a286f318541bc46f180c641ca2d1c5010871160637387ac86170c2c33344978c9a0b5200bc01702a512564c2849712d1112e25d84bd13dd110625e84b713cd0f86242814921c505163ef8144866724dc19942918522256a1c1c24d131d0cce3c9898a8523130c45b424d89862322124c3330662231a0c3c17118fd04561a58603030d02363a180a70035005e0b68349011a1a5c2688189002e110c09587b110ea048425a811502fa028c39283af200e047482091d9062e3ec425c895704ca247a0c5c42b085e25c20b0c265119d005e04680170f720db43d684d1179a09241a4816d09b21b9c3d5854b0b6a085405785f11b8a1602059ce99055a3b0200bc017011a02cc0b082910705058626c808d002e2eec05987290de210f4124896b02c2168c1488ef10fa21102059c01701660ebc39440b3849a005e124808d09a21a5c26c818b041e1eac1c186430c9210e42f884950b021a2c2988017087a))) (q (q (ReplayFast.packedGroup 6 0x136433b81a702ca046c10780db15e104a617f867721ad046e01d82ff0cee057c17b82db033e20cc030848f023612ec51440619c5e435c09b8060823725844a7907d1529018625d89508077136433b806102361a541a2811702ae00ec8628c370ada0eb42b386110a42444201dc4d90cee018408d8695068a045c091812702ae00ec0cf8275218a1cfc767406182ae046c01d84d902d604a40cc8a3b0dca0cfc2c181f104e6213c03082028253136433b8345034e0d941c084d90cee069c0b5867709b20d1408d815703be04a40a4803b059a33a4341902103ed077e1b2869504e6311c249910505ea31ec2ff8c3707f21baa0abc157024e212a0abc11b02d619dc0ef81570afe212a0abc4d90cee055a0efc16b09b20d141398c4702961f0c51d81a7077a077c2a784a08237136433b83450076046c1b2884885832cfc5118487091e2fec57a4275967e288c2478bfb129d07de1b2907901ba32dc0e4821b064e2fd41bf411b8236136433b83450076069c370811f02d604a40a481f703e2079427a85470fea10f40e4420383ca151c10187f11a9d080e1018e6b1cb1080e1018b071cf907de01d811b11d223ac47c88fd0e5a23ea0abc3450253189c65b831704ea055a08dc4d90cee0d1408d836909b200ec424411b84e6136433b83450076069c370811f10ca33040b58c7b196e185c0a581290b3a13ac6bc8ee91e820824848411784e6311c3c9884c807719dc26c803b154e0dc40d3811f14760cfc18f82770b5d00ee33b81f70332046c09382c10246045c25484d9068a0dc435984d1218a30dc2b6912f0eca30641ed82c3075e2e4429087490fa2023c0c5803b082d1ace16084d9033e431461b912f0c8643a2160c8fb09921d1208dc16b03ee12a426c8677068a0dc40d686b30236055c41a8149058207946748c3682af189c0ab8cb72136018485c46b3895206b426c8677068a0dc43e382cda18a30da160c37105820e020fbc4a906e219dc26c86e7034e047c0b58cf1035a07dc166806103ca15343bb44a989b219dc1a2869704e6311c3c9884d092631ec3e186b30bfe28ec38681a716c2205c2548b688d67136433b8273188e0d1434b8793109a31ec88284930d66180406e870d06e21a5c1fc86eb04a91ace3dc8273188e1a5c3c9884d092642941de443d825210f22d7ccbb0b5e16b438686b321521cca425c4b711e5205e3678b010b5e16b440b48498dba0e023e3cce90ace0b2c27f87c717551e4e0b98792868b0d147e74677831e07422fdc5fb0ced20ce26c86e6887b166c26c818b087a13ac79641ff8f6e07fa321c48f2219177e2478267122509767138f3108e63c7211bc26911d5070e34b837117620d0c05881c3199a09720e1c343042a02c405085f5046e177c0e1801a81a7280c5fd89da8143086c06983ed0142024a0e1c0d503850b0641a82c11cb620ca160c3710d76190c16048358b5e19245ff442589ea13dc21248338e1a2ffa3fbd087047119de30586770e1a0312160c2c116f11fd63fa8c288d0b1fdc61346778c1617ec33b86848e7f44bc39f4825992a1f4418f8d1283ff07fc6b547d1906a32523e3c31f04ee1c3412947659c3630623a2c4bb13891a163868b368d0743e47f082548beb08541a18764892b018c236412f888604ba21fc137144910c62fa80cd0342067a1bcc4c912290a0e13089a4819b17d40d085f5033203344fd857f13ed033610c80bf0bea1a0c0cc84d905060de450086850e861b740708431087e36f478e80cd09290de62fa8683017e0664141857f0e890a0e10c84d1050606bc34b82ff09b203845008443024e1d0c23583790f8e11a4218843f09fa0fac7f2856519562f046378caf0ce2203a3e3c44306f210e40f08bfe8d0717d410c81a103321a0c2bf87b3897623823a3c4c112b51bb625d84bd0dd91d1625e84b7140618b44fe4721897612f44d54683897a12dc4d44295868a181c357858d0b0e0a5461a85090606151434745f5817e17d40cb868304ca12f44f44683817e17d40cb868304ca112a341c6830e27099405f46838d0617d233fd00508561c822d5c4b9123d14563068303174609dc63b844d068a2f243898045047e340c0d98515225e44a206dc4430b56036c88c45f590322f0a05fc0bf0342066460440db89a21a5c221874321b205b40cb8af123c2005c68584b50736036a05fc0bf0bea065c25e826d135d17d605f8197097a275205fc67f1235022617b8273068e05b408f8a3b21760a7c2fa8089017d1a0e0cb857f088108660c787450d06064448d40df89fe39fa014c69702de00a410c80de8e8b063c3a2446d88da3f2c59b474583221a0c13188ea816702cc7124683831e1a0a376c25f13a51ac62c98582842f085c808468384ca19fe13688e48bf3099449543e189a22e4c31c85f907c10dee30d837a861f0c3c8614627801a00240ab461b8c361f4441e461b87820f341e78d5486f7354c6ae435380860e9a120cd691e6607ec7504227a2ce2e7c30f417f82ca405411340af858e3bba03cc84906f5003e05786270696003c0bf87830162164c7c3838d1f1a1a0c30186d9046a09040e58079031e05ac0998ac7109230b450e400f834202bc3588627178e003a057c17f015e0d4c313834b0b2602c47c6838d0d9e0dee55e826314d50d4e0d08b1e82ff068400740af831e) (ReplayFast.packedGroup 6 0x90e26188f2847f062400c823f04ee09e412180a084f309e414a84b911ad0a5613a819f0f9e1d6c3b9818b23290a3613688ca84f309e407b87a884f309dc11f80f704f10a0e3d880a084f3235405087b107ca005c58c891b0cfe256213bc0f71fc509d600b80a084cf12e44bc423f8976028400c899f047e03dc00c8017033e0bac24784b902a625ec26c8a970dce3b6211fc0f70032258a11dc96f162e1ec4225402989aa00a209dc13b04b508de2a382d4842f0bf431a8690835b18e4348417584b20c5c0ba830d0b76214430186aa803312f400c405b85ee016a00cc1a1032e06b422581ad031e269c050801913aa07de4f2881506b9006610a801903ed06b610b826d0359085e25c80a1042e09b44dc4217869602c42c98f8d0e2506f634b837101522ec427486c50afa163c18a80210f1d06c60d88800822f0bdc08b413b93c204ea0d9c4f906a102a605485f4819b11c406641758c66208a0a6c0a7042d04fe34a858882770c7c1624137805a06f2050c0a10332054c0d080a1897204dc050823b12ad04de25c826b014208ec484410f869a08fa052c1751265028608780a10149043e050823b046d029611d89048143043c135823b026e029448b813f0276244c25d8915051a067c0509194827708ec13580a5122e043c10e813a827f08ec1358677119a0d5401d8901104e1e3437d837705d2238a052c26b0cee08ec466803b1202209c09b810f024205b425d89150d2a0d340d98a3b122602941ab86f91faa0bac0cf89030eaa044c5d784430ce604fc7bb85a112162074400805f09da053480288fe821f09ac11d810e84bf0c347b1423b832e04da0fbc4b913c504fe09f8278826f12f409b414785fa051c0b5413783ee04da0d8c173036108ae22183e083ef12f40fb4137826e272a101c2dd152907fe0fb826b098607fa0fbc26d03ed07fe1368a3283ef09ac4d641b1896a0fb4400417586ae25e2094c8c9116622dc1ab88c481d3169419c40d3922e099c47e40c390be3db411d40a18856242a01dc4b7097a12ec05081b10076086405f80c30e42065c47040c39056034c0748515018503a613289a681a7269428a8a128187097c50d40a1807602fc05080c30976066411540c3814200ec05f81b1060610c425d84bd140204a44fd81270c1a28f44fa80e90186097c22540c38da611d40fb8a08814306c401d8219017e13640618199032e02840ba40c3836200ec05f81ff097a12dc64880c308fe099422040c3807606c421880c301a506c60d8803b0432080c25e81b10076086414180be8407065c0cc9098836303dc0d8803b017e12ec101822b832e245412f8962840703dc0d8803b017e1bb422541b18362080c0cb81ff08fe00ec05f843108e212f413a825f139207c44e84203836207fc01d8431017e080c12f822b03e22582115c47f1281080e0d8803b0862080c0f88912840711fc48141ff85fe06c43098127174d06c625e803b017e03dc0d88197096e110412f89ce836303dc01d80bf02eb12dc087825f12b503de0d0880a814314540d8403b81ee030c0ff803b014219dc0ba41ff84d600ee0508677007606840cb84bd134d028607b80c30141035659a848f1659028607b81ff032e09dc050847f0455028613b826b03fe065c094820301ee07fc0d0812709b21a541a386130f0a340c372837108de11ac3db852b094612bc22290ad054e1c343648ce1058a166412d80a11f2a03545c8427781ee07fc0cb81a104ee11fc2254277840607fc0cb81a1097a09d64f689d903e227a2101c0f703fe065c2bf8203045709ac094420381ee07fc0cb81a10afe112a0ffc0f7018600ea0fbcbfb13bd07c6247870483bf15f401082f083631ed40d3415784d6233207bc1f104d6136433b8157036203dc0ef41f182ae136433b81b101ee066458b40f78606047c6468a3b032e181c40d8877083e0a8c18b82770a5a03dc0f882951932144a0f8c4d70641077e25d84b7156906c60ab8197007505d61368a0a82af055c25e84b7139d055e13584bd096e279c0d088be826f09a44da40db915e06844e5826d1359036625d898c80c31904395403f986a18e45c980d90e1900ee030803b0cee054c34a834701b6047c51d81690f860c5c18f803e81b709cc17b80da825312ec25e89d280c301840a981990f5d036e08b8cfa80c3452c01d8677041e2bc40b4833f045609cc18b803f97da312c068403b80760bfc030803f0afe036c08dc4b712b5036e030803f01b615fc0d88267021f12dc48640db825200ea01fc03b05fe136433b81a700c205940af82f705b6067c01f865502360b0486b80db021e04dc5fd843f164104de25b8ae8823713645ec403f85fe067c51d82f70cee136401f90d70c86067c08d89610e0a250208dc2db033e036c087c10f026e13cc25b832f1219043e133890281b706c452d8a6d02ce29a201fc3711a06184c3b4846f063e09dc01f840f0a564124289406180760bfc26c8677034e0bdc0d680db0dc2083c030810f0236067c43a87b70c421fd209dc4bb1229046e24785df15d62fec590410f85fe435a030c28100760bfc26c8677034e083c22880db0dc206b40ba816502be0bdc11e8d6b1bfe38bc02580fd021e1c3c2db871500c2046c0ff8874823719540cf8f49026e43143d38ea480c313643708e2f00c204ea06dc03b05fe)) (q (ReplayFast.packedGroup 6 0x38c7a941cd85ee073211bd1b30eba1aba10bc3b52326152c14540738dae01ca08ac2fd050e045427e863f046e085a117c22f04da09a411f432d801e09e613c826d0ab90b3613c826505990c9e7fe908506450c9621a812a8643064c466431f811213240cc81f6846729a426189b480f701ec1fc8325062600842be823314190c5605181a68477003c373422f845e09ac11d43098fb21f6c2e385cf1e950bfe72381f31a610b7633882dc85eb08a41fd41bf88b206fc7e4829285db0f1c3af8fa105410b46221869509961f5c23c8829096a15cc16884390e62152c5df4017802e2b42007c017001d0b1e00b82c685d3005c28d40ed802e03b216ec01714550b5e00b894c859b005c56742c5802e10ca160c01716610a9e00b8a048547005c4bb42a1802e1262149c01709350a0e00b898884ff005c589427b802e237213cc017163909de00b8b0a84eb005c5814273802e24e2133c017122108fe00b8aa48477005c51b422f802e29aa10fc01713d5086600b89f2841f005c4fc4203802e27fa0fbc017118507c600b89c083bb005c4cc41d1802e275a0cec0171649062e00b899c8313005c4b6417d916a005c0d189dc82df2314261898a82db320c35c41679e863edc7a4415585ae1212014c64d0051054e13d8484828f19245e241438a4242fa09dc01703462c72095c6d709cd047e34c869b0a11046e0c9856309b6068c08d811f04c623c421088ca8237046c47281a504da246a08fc26311dd046e368811b023b0dc488b411b8c1e477a08bc01711ed040600b810113d6005c00784c91639040600b8101022e068c39b41178346132400b88548203005c0d1800e81ef0e4c5a786a108cd039e35d821f0871036606c881105263b7c3348f5481b3178c3c582931e7219bc77040d58816463a066c37b0c36033441e83c51df503361e890fc815f005c2cf80ae818b005c22d8b1b15aa0bb453540c381862a1c2f48a528187179c2f58a58817f005c493899d11ba0d7c4c14079802e01e2052c36903ba42e462340a383360664050c01712be005c13688f68113005c4cd406f802e23744cc8167129900ee1df806e8033249c00bc01902a60064044818900761ecc05080bf002e00ec5fd80a309760292051c03b041d0286066803b8076028400b827f07ca031200bc0d5007602841a480bf03320f9400b80d90186039c302812115c604ac7ff846f01462a647f48447057604740a3813a81cf028401d83e51dad0366050803b03320f943d44017802e0a82044c019011203561078283219d033600b87a48113006404481990076005c26c80a107ca3b5c5ec80c5897224ca044c019033202fc066808903120a0c062826681130a0400b8965011202fa066c01709b21b948e480a10b263b5a062c35711aa255c217822e81130a0c04440bf8142006440c403b8432006401d40a592a2113449e403b807612dc46c84b911ae0a0c0a9403b814a10c401d80bf018a2fec25c80cd148a054a066c03b219e11fc3fc8944818b02fc00b87a50076005c3fc84b912f902fe0668431017e03545fd84b90b4e30b409984b712e6252406280d881ab005c25b898e818b00ec00b84d90f063e1c35885ff0ece26dc59140a5814a031425b81530506248a062c0c5014a18b425b815301421ec44bf40c5814a005c05084b702a61ec44c740a58b56029413382650ff61ea2052c80b0cba09d40cf80170f52022625c80a512f900a60aa8484802f1a5c044802900760dc45d8811701ee006400b82150686136407380d502de13545ae80c5060617ec57c80d706de050c41240d581aa03dc26c8019034d035606a8089005200ec1b88019042a0d0c0b6811f16ba0d9c3868cbb02f90356073811b0d2e0224014803b06e22ec408b80191032005c06a8bbb02a503560c581010972137425d80d482031e1c7bb81f10275039e00c81d1005200ec418811b0d2e02241b88bb1022e00640a9803b003220645dd818b033a039c080419d8076006440c87871eee06740f8ca4b0519067600c813b84da23a208dc697011200a401d83711762045c07b8019002e08541a184d9023605bc26a8b5d0276031418185fb15f2035c64e836e818b1b9c0ce80c516b21ab209dc029011200ec10a834306e2046c0b78b5d0d2e14340c48bb101ee006400b883103e2164c21287ab0e1a035c09d8b36823703dc00c84d90236069a0f8c4b9097a278a08bc34305ee1e4c08b8273220a311c184411b805200ec07b823b005200ec044869702da3dfc07b80191776206441884b914322c340f88ae6821f429c46a40298032043c014826d11cd043e00c80f7005224c2080c4b9232a2882073c4b91dae25e423f81f11289022638980f7011208ec05040898112028436586370545022600c821901ee13648778089017e086407b80e703ee269a073c02901ee02845dd8930811303dc05088b70476086405080f7103209e446a802901ee07c44988089128100a608084bd09760a0411f80a1003200a407388c680530dcc3658bdd06961b1c37486310051040600c827701cf00640c48275033e028408780e7097609b447d40e7821e0cb411f86cb02020994467820301ce2462087c01901ee046c11f810f0f5d046e07b811a85470a8c53280a0854703dc584423f803208fc13c829584da23e213cc0f712c108fe00c823f02a5) (ReplayFast.packedGroup 6 0xe741f8438d9e76074478e436b86d63bfc78e827f1ad50dae1b58ef90456356a1b5c0e5031235920a2c14506d50be6518807900b608ba0f8c4c903e104060808018843f06dc113867483e307c4037826d043d063e0c7801883fb125417c846c82b7056c0fe438782d203321c0c40d1ef50dfe6cc8d170406366a1becd73059a356a1bdc08b08020fc207cc6bb01f10dde8368304831b063400c436f89963f4a1b4c039074e13d461243658cb60acc3c8434580120ea20e1c1c30ea90d060d2801881f71edc07d433d909e104a0b6c6cd071903de113816c80ef0e4c34a80f70362119c1f580770c750ad61a082b5066b132409d42b5866a006419e895b06c6132c0cf8959099a259426788d50dae169415a85f712810cd605188b70fa6258400c84cb033e12941b1833506ca089c26689650c4a25642d2829906890d9621a9008866b025419a833d12b50cd600c8959099a25942d284cb033e25843128363094a128c19a8167068a137c36f80f705310cd600c84cf11aa13344b283610996067c8cf87c50e3e0d8c251822719ba042409380a3126222dc19a8176868b132c266834486c7255c051882e868b059c26f8f170aae3c6a1a0c0a3116d0cf600c84c3033622da0b6c3610c4a16940b6432d84e218aa0b8c17302e20aea195c039032103c647580f111f90c7e113843e80bb0174846830684c723ac131891a858b0efc16242a1877e0a82182c3bf093d0bce1df838e85d30efc80e418987920622168c3cb03110b361e38188853310a40c4427f878a062213bc3c3031108ae1e78188844f12440c4421789120622101c3d3031107461e88188837b0f340c441b78ab206220d9cfbd037900a62688028835f00fc2c041ad807e085a0cbc6cd05a1065628181b2827704ec4b1417585e608420a3c4d1028d015602a8210828710b4108413f8b2604fa08dc00909a502f608f85da815341bc86d80cc807f02a40cd8197015220dc0d7811b178600fc3f5843b0dfd00fe0d780a902ea046c0db8319061a20dc28e86d1007e134431c8697178606543cd80bd0876033205ec1430179065616b8227173e07420bac0a9036e0c6c368803f09a218e40b481b9035a0f9c25584430bad046e054811b01521b4431c8689032a20dc28e803f02ea089a0cac0a9036e0c6c41b851d0da213442218b9f032907468218688832f068c05440e587820622054c01903a2065c054820304560392101c197172e07460d7832c8153003c0d782cd032e02a426481d081cb130426482028153099426881af0c721a5c262827705ae130413f403f86060a640d780a9007e01e2054c299003206bc14c80a901c909668b1907281cb0964186831701ca18e434885411c3615a214cc6390da20ba414c811b0a3a150441b909e85d318e436881b7062e0c3428e82e906061a42174c11b0a8215a4305883885af110c3789073028206c20f2c2fd03c90b2e3198778858310dc21a8018857f238c13588ea854f15e425a42a391e2169447e4283832e028a13dc47d09020bc213ac55300ca194a074c0e90c2909ce40788de84cf17f455c4261868a033606683e9031108660c4856d019908460078018841f00ac7e690a307fa3f4a030c061044902a600786e300f202a411741bd9cce422c12840a1870e062200cc019014106260ce8189037907de265844301ea1e748fd41bd837a09d20cec1a500dd066622188ba831309b447681a30312003c0ce8197099206620eec1f71eae07747b441f783ee197c3358f4883ef3d643308f3a83bb19947a341c386c23ddc3e08d070d6a44cc09986231006067a0dec1a5034625520ccc219034622e20c8c3a709de0e920c5c963022f132445b40bf86e2470a044c75d0a5e1a2c7f283eb074d00f619e803d21ee1484165406f833201ba00cc199003101be0d0801983ee13240fb801900de02243c281c280df083c16b806f022e064413d81bd03ba07dc1398335031602fc044418b899207da05fc2bf03160ba405f83650421083e08b801903ee1324130808880df067c00c8191037a07dc1338273054601bc1418785041d0a8e08b80191461099e0cf81f7041e06f40ee819104f60b8416b8117003209861a083628033006408bc191034d00660fb82a703ee06f413080190dba130c1418117042a210c28784c70545045e1338269022d0a9e367820e84c3098c08b41c389860a0a0c8c191014106f60508191037a0a8c26381f6837b07dc0d381c3003213240448bb90379070e0d381f706ca070c1828341041f132404441c38db20c7a0dec26104cd02b602f8fca8153068c054869706e22ec436281bd03863ec42d680ad041e2e5c26382c0841f02a434b837117621b140de81c31f6216b4056820f098a0a9a12bc30d04ad0246048832a8437086c8fc809304a23e5c7cc86c285970b2c5c640c381860da454841fd891607cc1be41e98cb207a40fe43698d3a030c54285ed14ad0d9e06f906686bf0da48d143298652157216cc36905b10d763f18355a2fe010c7bd43519af216f46bd415187462e6c0a8434d8dc20b1c8df42ed88ae0bb2057c6e1015d0d262c68760868f00e484443458ace20ec2b6433f9d8a0cfc77285c91db90cfe762833f0b863b6a19fc5bf1d890ce62c8839520ad0cbe07f857b20c234ea0cad1ff03290a1e1b6870a847f0c345594017802e)))) (q (q (q (ReplayFast.packedGroup 6 0x133403742098d9a01ba0fbc4cf00dd064e0c9806e83e31b5c03741cd8da201ba0d7c6db00dd0696273806e83431394037419b89c601ba0cbc4e100dd061603784e5034d02fe05f806e812f025c2e385cf1e6a08ac6b7409786fe061474d8f21012e357a0c2c5c51e2e080c6b1414ba11604c6733825481e301bc26580f50cf60962076c541100e3dac2da40e989ea0ea2062c05f208102b602c8fca814b094c056825080df01bc05240c383d21a1c00ac1850412005205ac69708720b5a052c0a5050607c2057c009212502961088278810f053405a407980be3f0203ac08f010e3eb200cc26b00a9005e00b801900ea069411286de80eb006400b800f02961b5410987b90c9a1fb41d685b500ea05a429b830f173e068c27282610e461fbc04f4075829614dc24b4019803201bc0d74019802e01bc3714017802e06840d18078802f00640d2801901ea003c1ed87ad05a6038c00c819307ce03a47a18f530cd6199400b8f651ece0bdc0b283810b3d005e0708eeb1b8e19c4139400f8f4201d400780170a6a03c200bc00f09ca01d2007c0a503461e84052856d0342014400b800f08860be4235816501da0314771400f8f4203b4052800f0f42014400b8f5705f20b1a052c0af003201d400b87a10296200c1aa917f0c9e41d40cd83b90722004405283fd00a20dba052d17f1ef60d542658051014902be0a58019032e052c09881cd0262064c03a80170f42052c17b90751f8a069c278874b015e438c1dc86090d4e41e432780c31f2207741398dc8839b41d43ea83b8826301d414180170f42052c0e68165026215b40d384f120ea1d320e6c075002e1e840e6856d001202bc0d3c101031e04141688f3a831f080c0c48f0682030df46b540af89e21d2c5a386a720ea18240618f471afa080c7ab407580ea03d43d0819d00a2063c03a87ad0506069c007810103ee05a417c80ae83ef04043d080750f5a067400b814b03ee0dac1a38b47075246cc7cb830883ef063c14181a7001e0bdc1a682c71e5e08ac6be4101802e110c080816508d50406221801720ba1e8403a819d029605ac09380c5079903c611d8018813f015413482be80eb052c0cb9075029601d416a82fb050604040a5907500ea0b5404f80cd05f60c3c00b87a10326068c40180f105520ee400483a9046e1b7c3f682d9173d051647d84c9115903c683a84f50a960ea41d187ed20f21b7c7c88f87178501d683a864f08f60aa41dc809f00e9029637783a7071e415203ac7a10c9a051403a81a503460a0c0668623014a0b6c17b80f10e461ff419d8aed045606f469840a5986e029440640f1919603c4456409f8f4215b203ac28300de1b8400781a6802f052c00b805100ea132c272809f1006193c88583b9001245b4044c0cd0112048609081f7195e080c5b641f7845606f45ba4121879e2dc204fc01700ea139426587a10296027c242907508920b5417b81690c3a14bc10c409f802e027c351807509ca193c8b6910b07720334004823681bf0fdc0c6409f802e01d40d287a10b3e1ee436f4075802e1e8400c800f013e167c3dc8074813f003c283807583421b8200bc075031e027c17d8315013e0bec17b80750f5a1e84007836701be03b400b822f042a0d7c1dc409f80ea1e8404f8019001e167c02882f8813f41d40a582d50c9e191c1c882cf00ea1e842f9816b0242049c04f8695061613b204fce3515b6317c19440758f42052c265821f013e068c07a90730c8e193c3ef9075077200240cd816b024e0b3c0fb861915b638d462f87ad1f2e08e479180748473096c03a41f79f520d2421d419b8886132c0a5907305ee05fc0b281f708bd027e3d0814b013e0bdc17d81a30b3e47d48c184cb20ea066c242830f089212fc7d4419b87720aa43d682bd0cce1e24188834b1f2e1c1a04fc21f0f42052c0b581a3033606948b482b7019a41d416a86470c9e0ee4098829b053a308424e831906360c74276830b013e3eac27b837b04722f0a15bc5230a8a159210fc14b032f05a42f9418d831a0d044ab418d84da23ba050c8ef014223ca02ac0190336036c0c6891300aa067c1a089050032066c06d8197122e087c2bf89011faa1d543e08820843f087c00c427186f2036a0cbc019032e0de20e1c1c31fa9015602a83411209015600c8055043f24540cd84c901b5015610f890100320154481819b08fe036c0c6c4c312190156489821f120209c44668055122e46f43e686fb031a2f8c06d418d84e20634466405586e60152138c91300320d640cd80da843f244c00c82eb0336087c481862904e20adc190421f81b6244c1758019032623342648357122a245c26686cd0e82139c31187cf0eb21bdc10f82c1098e242203ac07511c90fee10a856f04a102be06280ae8207118c08142a781220a9a1fcc26d04c504762a0856d0ad2448c7dd806d02390fc66be81891e1d0d9629f836487d313b48c943e792c20994494411d977e04745cf427f81ca09fc6b441758c2605d21f2c04900750f861a9905507a713d41e8c38f00220ee21e7ccab03a233121e6c3cd1a9e3b340e886211dc50f366a78ebf04fe3b321e5c4e501990f2636b8c5a878f1b3408e43c59c22348c0f68e14878739948c986c8878340c403443bf877e3bf41018f00877f0b440c48f328123024425a43a584fe08ac77e438f89ee) (ReplayFast.packedGroup 6 0x11c433883050f021e642b58001000617246e68ddf06ee0aac86240c1817603040458410811311c4182877d1f4e14446fb8de31bb637447f690c5006e36041558e09018a11546d282f3009e000c1bb40318a22081467c8031202e0fcc1108585018237dc7f68d8080ff11c40ae83df00fa0f7400b80cf02c637d470083f50112376467c80310ed61bd403f408982c611c40ae83df00fa0f7400b80cf1bea38040448e0307ea373c0b880590a6244ec070880881130e24337808881c3380428b8beb075a11c45208de1055a014c07083050cba19bc3348e031c0a3eac27683ef0e6503863be877b1f4e1c5484e82e8819f115c176802f05421df47d3871105e6142c28f85171c6239e486a8281039502d67718deb05da3afa049c4ab027d02460d1843a81133e84182407b88be0484005876c80e3087c03d807102c6056409290730a9e0244028856d0242022427680cd07a20d72048c07102b2087c839854f024a049c0b1816500f603d40d1801705060ebc3608173012203340eb8399023e039c27683ef0b62063419f8935084e131c76388c4812305cc2a7905322fe101c34a87290d0101c603d844308d202441cd9053088611a4048839b1ef614bc10f83ad07b20ebc08f809300e2120c067816b1fca0fbc39a801b02fe053c11c8f5e81273dec22184690a5e02441d6811f073601ec07a821f002e0a0c128872502e63f941f7808b0d02142430085d90126459c1844093843e3df4153834f0e4608d2048c44308d23dec03d821f00a215b4195845f0242002c00480eb1fc901ee221821f00f62ebc7bd846900a215b41cf82d70a9e3094044407b81ea110c10f816302b2049c08c907300f632841c98077080e033203dc159043e41cc2a78163002e01442b68121019a0af41ce83eb0a1202d47cc8308802f087c04981510122005c2218ca108ce3dec028856d05e2058c090401782a2005c2c98093033a01ea00bc19d02a2005c2c8809300f7068c04f4017833a087c0d280930dbe005c03d80e102a20024006800b0126152c1dc82bb072e0982070c151043e06942d186970122074c224827d024501ee0a8819d043e069404986df002e168c34b80910326068c05f8cc901c20c5c2f0879501f6061c03d83b3011903ee0a8821f0956100c0dc8545019901ee00b8151016e067410f81a501261b7c2d18cc906320c3420980450461005e00b81510b2e3e6c1f5857501f6087c0d28009033a024c36f87ed05060d3c0d1810d0d7a01ec256410d817e2f0a07dc19d043e05440d280930dbe1a5c1f581870fda15d4141834f034605143f083711785005e0ce821f02a2069404986df0122005c0c981a3050643640ca80fb0292043402a826b031504360088795021a02320a4c01702a2024407d819d043e069404986df032a436400d814907661e520a4c01702a2024407d90d90036067410f81a501261b7c34b81450956068c14180bb08260ebc8d9414582a2087c091c12f028903ee0918af9054a165c1f580fa828b024c00d83af027e15b48d980cc825f05cc7c44091843e05440d28093002e06740d185290d421b7c34b812f1cd2167c832861721b20d0c224814502b2052414f81c1011a006c3b182c9012104be0ce821f02a2069404986a10dbe1a5c294844305ae192482890d90e8604bc0d8856d00b202220a8c1a3031a0a0c0d1819d02a220ba0abc18d084e25620a8c1a3050645240d18147898e063209fc21f221606e2086c14701c1025e0d1828c8127087c095819d03460a0c09f4017843e069404981b50126014400b8169019a048420182bd236600241dc809302d203340288017024214ac10f82f10892074c2078553012d024e0d1821f002e06940af816502d20b6c0c9819d05062ebc1d68151019a05f4201852b081e0e5c1d7845d023e006c0b982f109da112428481d30f2a15d404980e11fde1b7c18181e503160cdc1c1810d02ad054610f81a50d0e05420bec0cd0d2a087c1d68397075e0d243b187e882a314843f94145843e433200bc19d03460a0c10f8017025604fe0c5802184da051200bc16502d2064c0ce81a30506005c0cc821f034a1a943508f7b02a20eb429583ab04721a542be8021027e16642b8857520f206345e182b9098e22ac46288c9116e073c0be413f8afa008429583ab0016087c2f88449027d06660b48017043e069435281650d423dec0a880cd075a1d3a0a8c1510431005e0b4821f002e15b409080cd03322e6a00bc7e702be05a417c80cd0a560ebc08f85950ae6005c12b82510736033c27642578b360d0c29585950aea30fa00bc16905f2033429585950aea42fc2cd81650326068c79f8f7b075641e400b8257187d005e0ce8017060d0be63f3874e85cf087c7f242d98a4601b43464075962a29a458882e7001e2ba2037c07500dd069e0d3806e85a70f2c03741c3838601ba167c55b00dd0b1e1e3806e823b047403742bf879201ba15ec36f00dd05b60b6806e84eb09d403742b78b7201ba0d6c1ad00dd01ce039806e853b1fac037429b864a01ba145c33900dd09e6193806e825704ac0374273908e01ba082c10500dd09a626d806e84b70a2c0374253977e01ba128c80300dd03d607a806e8427084c037423b864601ba11cc6ff00dd08de621806e845f415c03742259f5a01ba10fc4cb00dd068e0d1806e8423)) (q (ReplayFast.packedGroup 6 0x2e021807f00fa00140058091074a3bd2005c7e5043e01ec0c8800b00120ee407584f507463f941ae407f99be326c29286f280fb010c6ab8d6d0a4a151403e80ef074d01f62928b7b000a436c7e1800907520af41fe80f10c41010e00285550086355c5bd81a31ad206f46b0807d1aea45a468d808507fa020483a80991a8201fc238821f041e12d40f7847d0ea63492042c52f020e0e9c00580090fca03ac173407d9ad206f46b08b7b000a01f404c8083851e02042a7919300f60ee4004819081030ff41f4407d9ad206f46b081a316f6155400285d300fa0ff483a8d4100fe11c410f820f096a07bc23e80611a4901fe0cf8ead08e6349203ecd690cd62dec2aa80051f9a34cc3ee845120ea07bc09b8d1b0fca087c03d40618cbe00e2021c04300c101ee1f086ee8087074410185551e2a010c1dd824107763a8475691930fca076471480990816370432d83c11b39010e10181d11e2a332c002821f041e39d41038043088612d41fe83d3107d010e3ee90751d4203546ce821f08e2332c00283fd096a13b423e80991c520acc32d873b0e7a1c64834920f00d237ec6e0804301d20aa203ac3b7076a13d41a240618aaa0efa02bc1bd045635c2029c33109e5013e15e81d88073174c1b24037809e00dc01c404f806e3d4201cc5c51eb900de2e585c11ea500c683a83fa805f04040c78f3b05a23bfa016c26511c9009e000906e803b00740578fc2803b1f743f280510886087c09084b507a60e9c1a9800900f500060d18001000f00e402c83d901010006017816902ba00040138007005a015c01882ad180e301400e4031805e05a40ae8001004e001c016805718ea31cc00e402d805a068401380011d49001e01681a1004e0004752802d034200040ae80071c5d007604984ec800f06ac01681a1003a00040b181690326068c2388053005e003c6ff80fd000e04f438d873d0062251c3de80370196234a01bcdb30e3a36fa018c56d05b24552017c3dd0059001e0178006805b009c00e800102ba05a40b18193034611c400b802d006e013c78a8e991be6389405980310a2e014c65983f700f9013e01b802d002e009c00e800102ba058c238806100ea013c6fe8e2b1e7a014c28b83f500f9013e0008017005a013a03ec02f01fa42d41744061805a005c013800100c201d675085bf1d450186016800102ba05a40308ed3055a38aa030c16902ba000400b8061055a16fc76840618b7e38a202bca27055a0abc7164037805a005c013801d0002058c0ae81690326068c23887bd006209dc01b804fa19217ba01bd0c91e6900c674c8f171be638940598dbb00a614f407e824520b604f2016d0c90062057400b8027000205a40d18037005a0b5476580b3129d00de10f81a50066152435d85b11f321a6c823839109d900ce10f91ed0aee03e40d24031804e00040ae81690402005c0d1802d0cda02cc474402d8b9e1734799402782c605740b48283033a068c02b90c5001e053c03e81710576009c01683df23f6087c018803f05961904030812b0d1e3e5c30f4031827239bc123824b0a9a087c0d2801723f600c411c87b90d76167c06c816e80633e642d88f9704361b7c34d824f01820d2c357402d89f6009e862800f07ba005c1ef8308803b00040d1801d0066009c00b8ef11dfa444c2e48efa803b00040d1801d1de2009e0008104803b108c00b841901bd00060ae816902c6064c0d184710002003c8628027005a379470c8e87003a0acc8858ebc803b014c88e8e4f035203f402c80810066364400e90af0e2e1c6c282873d010a36c46008ee7047a00dc75d402d804e068c02c8001010200cc00e800f218a44740b1815d032611c401680311c8238346c381ab00a603f4156813d0e2e1c6c282873d010a36a46008ee7047a398401bc53d03b500c60d1816302ba0004007802723f64474862802d006208140f590c91d2500c622988f2805b372c6ea8ddd03d603ca013c1a300b200040408033001e431488e8163059a009c864802d0342381c00081a302c6447400790c500b202040198027219200b40d091fb02d2067423884570062442c348403180ea00c417782e315e900c652f82e5150900b616680e523f6005c20c80ff1bea039422b8285005a363c17a8e9c805b07ac0504027a192000416680e502c605a42388273016900060ae816902c611c41ef807d07ba005c0008027019e379c2e78de8804f00040b483df07ba005c75c8eb70b923ad2000c3dd002e05c403e83df075a01640ae81630326068c238803100fe000464b8e1f01fa00dc74981ab055a014c85783770e2e197433786691e0e3c0c782847b09da3f046db804f0a0a009c0168d971cba022c404913a809f005c03e81630506068c04180850576365c0a790d91fae03047af816d044500de238816302ba0f7c1ee8017006201fc0b880011c3e03f41d690c50556053c15d8083011236dc397804f0e2e0ddc3378f03006e39740d4802d0a0902261ee83df02720c22000c3ad08e219c4182877d0ef61c447e385b70e2a390c2e58e5f1c4203f438e8e95218a00dc1558f09215e0a2422c8001022101fe6f68def0b9237c2018c3dd002e05c403e83df075a058c8fd815d0506064c0d18471019e01fc3388511060a1df43c08fa71f8e1e642b580310112031417990130c7a03fc01b8dde818b) (ReplayFast.packedGroup 6 0x2eca001c1a3087615b48a78db9000e356c0258545194e014483a90db1d2e11c410f806d09da0b2c78880150cb60acc39d873d0e3241a409e80031aed001e60b8c15003e389c00882c1000e38cc2a28fc50ada432486d80091a4e087c0368fd31c5e06245a38e22800f38bc00f8e2700220b0416682031c46001c69340118082374c0088d27004a38cc717801f1c4e00f41f18e2305ba05a470e40418022058c6934011804a38cc00f8e2700ce004201ece2f004a38cc16682031c460da46934025803e389c0d1843b003e0f6c713401f80fe009400f8423007703d486d4025803e38cc0de8e2e803f0094711802b003e04d4693401f87e600ac0128e2307260adc01e8e33042212942118e67041a385c02680411b06105400f803b0dfa1c042db870903ce0b142d4810b1c7101060128e2316aa011201ec02507ae388a012c03d0346010403f802b004a0e1421182b7046e20ec10882750abe3e9470b8da71c72091420d814b124101061ef8024807b03947174035815a0332012c5cf1c65004669380430022305c60a80411c7a13b42388d2707aa388c0128e2f058200d4047820d1b4e012451c83e51ba61c0c3bf8165060a19c470e4011808238f42a78d2707aa388c0128e2f0582155460a8c171cce0ef470b8011008e14ec0fd81c5147238ec6e985d5020600f401a865d016a12d2022c5c91c6d010e1018e2e80830f741ed8e331a4e083471783db1c6619941ee83d51c4614e42888be10f2e1dfc0208e171cce11c418240419a4e38bc33282b0807b38cc7118511004a019470b81fb018900d67fb91eb1c7216f471b402b843e0ada014c1a31785005601e802b0aa600d40038043002a00a416080ca807b010c01a8395000e0054014802b058214241f580cb007a105201ac043002a00a401580350aa62c141608386806b010c00a8029058203340008b52805315141eb8225045e0fac2b0874e802b068c02182c1002a00ac014819d008a082c06580650aa6079404f4015833a010c1eb8545005200ac16080150a123dac2b38035007b005c7334035a192030a00ac3d721920b0400a91f303460a0c88f40158582158c291852107ae420c2088a47046e00f4864801507da0ebc020801b006a0172020c0ab013d00f61f68e6700ca431429b8035015600f436f864d147d00f610486af21f2064c12f40358036053c0bc81a3017500a60158043058202dc0538035008215143ca8411148e3dac11b84b309621584284884100ae399c03290c50a6e4374014803d0dbd017686c830680af148c16780b11082148c86482df012501060158041008b05a40008e671609010601a80430582033201ac0070056010c1eb80b7014e0e5420280351cce218c1c9804107620304733819b0c110106207804307ae0b0405b80a7072a101401a8fcb061100d610f83ad075e047c40f402b808600ac03d83970f6e017420280a7006a087c1d7881e806b01ec3db805d0162103c021806f00ae0a5c7c3872300820e5c1ca8007006a020428480452116026c181809d153a0fe204dc7a306021aa413c80e281030b042a5830880bb01ec3db8043072a0b0404083ad07620172040c5090f2a026a02ec07b0f6e010c0378057052e3e1c0208723072e001c01a82c1077a3f2c137819d03460c0c0c9815f00ba08b4040814d0592027636f86848103068c0ce80dd04aa0fe202ec19d236242cc02e801a80f7010c160806f070e015a037c2c10a8a0f5c293850907d60cf47b5405783460674021805700b20f6400081931cce02b41fc825500de037202bc0430582033401a8c36808b142428081c88087068c022911d00850116005804500ae0004021c00b008a010a02bd07520de464c75681a3033e01ec85880b308e60b341018d58808b41d486485450ad2149c00a81b503d1002e16181a3001500de13d8eac8017001c83a815b001615f420484030a56027401b80450392428c3ca82bd0a9e2d240678ead033e015c06c4037a0ea001c065400b80160c240d08036801741d4003815b001613dc1ce853310c6032c732854b01aa02042d88235047600fc04f400ba1c600240098e65043e41d4003815b0752002c7e98465024245e406440d99d3607cc0fa40cf969206f410681f481970cbc57685cf05fd001e0d18006818b14ec0268be10cc600ea060c11f077a142400983eb089d01862398060816b0844869407f834601fa010c1f103460082059d0b1078a11cc6b88ea903da39ea057c19f119623a447e88e705460cb2050c4f919e9024e19985e4803b0074066408b8342436c0d340898326235203dd0b100f6080c1e240578456015c0de84731a45021610f815480e30674038407f833a055c0c6842700fb09b4478407b9a42347c1668d2280870614066400b87d60fb428483b300350016002800b04fe35840c48f14801706840028d7903123d02002c00b008601fc03e907500f6021475381f320ea3a9c00281a31e6608ac78f83fd010202640448ead033e11cc71840898a7e0014238821f096a11f471882b30cb61cec38c8771241e18bc70091691e99021603d800b008601fc002854521b63f0c8b18009168e0af4036862080f7010c780854522c6388486d847100fa41d474a800b00fe00142b6865d00da13b404c85690a4e211472f85d303da0d92036c21f05960fac8f6806d0a11))) (q (q (ReplayFast.packedGroup 6 0xee00f858b03c100e62d191cc803f0e5400f8283004b003c01280bf00590096002800f0a020a1c15b86bd0a9e008c10a8b788047003c0b68021804200ba00fc00f003e2a740164021834609942fc84c91161007e00281a3001e0adc35f83970582152c2da801f004201e402f80d108290086002800f072e0adc35f854b0b6a085404683af0365007e0fe80d7010d00560d18015118e130c4c6401583460ccc00a869f0f7e1bec26481a3115623143e788b2803b068c017837504ca0f9c0b0831f123100560d18248801f064c017800f034601f2007c1a3050600bc13688ad034600bc141803b002a003c1368024801f00140d1802f003e003c15b826b0042164c02a400f834600bc00f8d890f9a1bec3e4879f0b4a0a6400788df036e17442be8d030f75003e00f8023034600bc00f800f127609ac3fc801c801f068c07b819f0afe003c45985dd125d008e0d1802f0386068c14a4021800a0b041c98a4700ee04642344003800a0adc001401f800a01cc15f8605053600840f8812b0626161c00f800707fe008c2a180bc802b00ec00a8283007207fc01740398506068c40281a3005e36243e686fb007222fc45984c11faa231c14e88c48073068c1368242802b0a0c0d18193005e0a3400a803b00720d0c01e80410346130c4bf4041834600bc1988265000236242d2882d02261f1409982db0e3e00ac0b581a10212005c0bb809509863e34491403d834645240174039805e09ac00ec1a300aa0a0c0a18270802b068c05181a3032600bc14681a3007600e40c9802f002a09b447940158346067c02080150986007200acbfb0986068c01788b5007a09ac00a80db0d32016a020c005034600bc1ba84c302520a6c26088c68077068c096802e8073068c01c898f0346028c126402d805a00ba01cc0390b4a0a64017876f1b1100e60d1897f01461ffa017c1a3033a0a0c45b87d3034600ec0ce8043005e010436f839304ce00e2017c1a3033a00ec0218965005e067c4b0819311aa03dc4ac4041800a068c0ce804312ca00bc0cf803b12c2189415b822712b216940b3403b800a068c0ce804312ca010415b803b12b101060ce81f10276068c0ce8040805f068c017819d008625940c988d512b2169402280388087068c017819d008e1eb41048042808f068c002802f033a23ac00a838b0c8a0b1c09d8213014213fc1da82c116a60e4c3a34045800a11243238152807b068c456402f833a068c04481a3128200bc4b2803d058201141608001007e15b40d08010808b068c0cf80a3116e011c022895a808f085c23b40458346132409d821d02ea25841708930807b068c14188b7005e259411c8334805f00140d1819d005e00f414d8042807b00bc0ce81a312b200f40f88043827601061418116807b068c01dc19311aa000c099882c805f064c0d1819d12b225041ad85a50d6e1f2c39388d5021e341c0cf8133050600ac017829080730054475402f834201c2015c02b000500760d1801c805b0dd400540278582046a011c1f10ea100860f88f5a800b06740d1800503ee025c15a40058016068c15a81a3000a06342638022800b068c01380050422008c198821f033e129c016802f13420d644a9805b127e1f3c175875700a61c7c010402f834608447e884c9134500b60d180a3042200140d18382804f068c002821101a5008e0d180a304222324002c1a301460ad48a4821f00463dcc063813103460ad40118f73018e0d843ba87cb0e4e0604002821f026609b41088fb721e215440cd8115004b132447d40058346087c0cf82110336065c79882750b9e173412a80051f4a0262011c1a3056a09b41b080230e4e1f2c8d088f08047068c10f819f0c460d8410881830302031c09984730336065c12e82750b9e173412a80051f4a3d02010c1330042066c0014021858216ca00fc0070d25007640988aa8017068c1fc802d04c5001e00e800705b6007c17e8303034606b41da800b09fe00540c980ae803f41bc00ec01f0342087c00e801f00a219f40d7828305ae057c1658015004208ca00ec0070002007200fc001000e002c008c21f034a014400181a708fa0ff425a801119b1002e0d1843b0039001e343815f0005001679d84731eb1000e0138003007600140038f27045635ca003c203037a3592002c03b071a35aa001c051000e000c017800b19b235ac79d801f1e9202441fe8409081641d40028d9f1d4a07ec32d87390e7a3f1c83481bb00d239dc6e1804f02f5007e66c801e8017000c0058011005e007e028808280232e241018cec8017000c01781a3000e007c239819f043e1214839844902f61d2c06a800500161d74004907521c600441a88d728023080c73e8da11d56146411480228017007c239802f03ba002c008401f9afe080c7ac40118022080c6be8d371a3a19440df40119eae39f46d08e07045206fa005c6ef001641d400882031d5600e47ab40119ae635f40308d448007000c0048fc48007000c86d80070a8a0094238801103f23d22008cf470ada19746b585d320ea3a940f98364800700440018545003e00962918568803f062486d821f0ada0b2c2388b890cba15140d18051000e0fc422a82930ef616dc21d907500da00546a284ed0cb635fa008c56d000e424c5a383fd22de01448a7917121b6087c12c82bd00d62e245e98c6703aa) (ReplayFast.packedGroup 4 0x7340038690802700140d1800f00160044009819f1d5a07f41e1836d06e20072009c0050d2e0b5a008c00b0026005400d801f00e206848858010803f002c8c9401b801606b400740158cf215b2009c00b001e464c7f8917f00560e742d1400b800a003c1608269056e002c1c98013002a006c35e848d181e071c55c865680370014007801b1fde05b4141802080370014160800b0726004c00782b70d7e00d401280ec802b00141c982b704d20b040b680150d76006c00f802309ea148c5a94023800a186438682f703c5007e27f8fdd16a5006e16791030b22074a00ac00506da0e4c16085010d921074143864b091a1e5429182ce8027002c0078269058201c2005c1a30016004c007819305063f6c8dc80228027002c009800f05821a5c7e58005030e0504019400b805e003c0b682690582007c005819300361064145901b0afa074c8b384610506005200dc005001e0adc00586bf016e029c00d83af005a009673382150149002e1418005001e1a5c01d812f003e09a40178375057600f4013801b004a0ebc0328b591fd6002a013c2c1004e02dc00b8418807b0014007802f06ea3fbc005403b803e0b042558a470826164405c8024803f007c14183950049007e002800f003e1a5c0ef8005072a003c01d870d042a0adc35f84490365)) (q (ReplayFast.packedGroup 3 0xc01f801880070014000800f005e0dd41e1837100510006002800f0d2e002c00381ad0ada000c00980091fe23ab423e86c9061a0c6418d800105a6428c01b87f68013002400680010012003c00581ad0022000a006c00b20de022c0544009800e002c03a8005000e002c8518013001e000c00a800d001202dc1d0808500721b2411f8409002d0056003800b0026003c0d6856d23660c24005800f0342000a009c00f0016000c00386bf21c6002400983a900622e7a009c00f0016438c0d6800300b200462b682d28007000c7f8806321c6094a003c00b000e15b4003800b0022003c08e825a800f0044005800f0026) (ReplayFast.packedGroup 1 0x1a3033a000c000836280070a0c00181a32291000e0d181470003068c0178001001e000c13480188007068c0178001001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28101 : (runProg 6 (evenMask 217) (s28101,get4 s28101 0) p28101).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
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
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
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
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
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
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h46 h56 h64 h76 h80 h84 h99 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s28101 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4126 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1002 24),Z5176,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1954,Z6254,Z1954,Z1954⟩,⟨Z2982,Z7278,Z2982,Z2982⟩⟩,⟨⟨(R Z190 u84 84),Z4546,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1307,(R Z5388 u84 84),Z1307,Z1307⟩,⟨(R u99 Z2233 99),Z6520,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3089,(R Z7560 u64 64),Z3089,Z3089⟩⟩,⟨⟨(R u65 Z440 65),(R Z4800 u8 8),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1452,Z5711,Z1452,Z1452⟩,⟨(R u113 Z2514 113),Z6692,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3353,Z7754,Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R (R Z4877 u8 8) u103 103),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R Z1654 u88 88),Z6018,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u56 Z2748 56),Z6912,(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3730⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4182,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1095,Z5282,Z1095,Z1095⟩,⟨(R (R Z2001 u37 37) u47 47),Z6362,(R (R Z2001 u37 37) u47 47),(R (R Z2001 u37 37) u47 47)⟩,⟨Z2998,Z7357,Z2998,Z2998⟩⟩,⟨⟨Z277,Z4687,Z277,Z277⟩,⟨Z1355,Z5441,Z1355,Z1355⟩,⟨(R Z2268 u12 12),Z6558,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3195,(R Z7613 u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4818 u8 8) u103 103),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u93 Z1494 93),Z5751,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2549 113),(R Z6772 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3460,Z7804,Z3460,Z3460⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z4902 u8 8),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1757,(R Z6076 u108 108),Z1757,Z1757⟩,⟨Z2787,(R Z7026 u64 64),Z2787,Z2787⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4295 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1155 24),(R Z5331 u84 84),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z2082 u120 120),(R Z6400 u64 64),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3035,Z7491,Z3035,Z3035⟩⟩,⟨⟨Z297,(R Z4762 u8 8),Z297,Z297⟩,⟨Z1395,Z5542,Z1395,Z1395⟩,⟨(R u46 (R u45 Z2335 45) 46),(R Z6626 u64 64),(R u46 (R u45 Z2335 45) 46),(R u46 (R u45 Z2335 45) 46)⟩,⟨Z3258,(R Z7705 u108 108),Z3258,Z3258⟩⟩,⟨⟨(R u76 Z542 76),(R Z4838 u8 8),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1530 93),Z5844,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2602 113),Z6813,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3547,(R (R Z7826 u64 64) u108 108),Z3547,Z3547⟩⟩,⟨⟨Z926,(R Z5083 u84 84),Z926,Z926⟩,⟨Z1829,Z6138,Z1829,Z1829⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z7153 u108 108),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4383,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z5357 u84 84),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2171,Z6440,Z2171,Z2171⟩,⟨Z3055,Z7527,Z3055,Z3055⟩⟩,⟨⟨(R Z350 u103 103),(R Z4782 u8 8),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1417,Z5644,Z1417,Z1417⟩,⟨(R u80 Z2470 80),Z6658,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3313,Z7721,Z3313,Z3313⟩⟩,⟨⟨(R u76 Z599 76),(R Z4856 u8 8),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1569 29),Z5978,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2662,Z6858,Z2662,Z2662⟩,⟨Z3632,(R Z7847 u64 64),Z3632,Z3632⟩⟩,⟨⟨(R Z984 u84 84),Z5138,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1856,Z6202,Z1856,Z1856⟩,⟨Z2942,Z7221,Z2942,Z2942⟩,(R Z3999 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4135,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1006 24),Z5192,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1962,Z6270,Z1962,Z1962⟩,⟨Z2986,Z7284,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z226 65),Z4599,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1323,(R Z5405 u84 84),Z1323,Z1323⟩,⟨Z2244,(R Z6530 u64 64),Z2244,Z2244⟩,⟨(R Z3099 u108 108),Z7580,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z459,(R Z4804 u8 8),Z459,Z459⟩,⟨(R u29 Z1469 29),Z5718,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z6700 u64 64),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3373,Z7760,Z3373,Z3373⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z4884 u8 8),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1733,(R Z6026 u64 64),Z1733,Z1733⟩,⟨Z2769,Z6951,Z2769,Z2769⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4235,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1114,Z5310,Z1114,Z1114⟩,⟨(R u56 Z2036 56),(R Z6374 u108 108),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3009,(R Z7378 u108 108),Z3009,Z3009⟩⟩,⟨⟨Z285,Z4731,Z285,Z285⟩,⟨Z1359,Z5464,Z1359,Z1359⟩,⟨(R u109 Z2321 109),(R Z6568 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3206,Z7621,Z3206,Z3206⟩⟩,⟨⟨Z502,(R Z4823 u8 8),Z502,Z502⟩,⟨(R u93 Z1498 93),Z5797,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2553 113),Z6793,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3467,Z7808,Z3467,Z3467⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5066,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1762 u97 97),Z6084,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u56 Z2797 56),Z7085,(R u56 Z2797 56),(R u56 Z2797 56)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4322,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1190,(R Z5335 u84 84),Z1190,Z1190⟩,⟨(R u109 Z2121 109),Z6412,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3042,Z7496,Z3042,Z3042⟩⟩,⟨⟨Z314,(R Z4767 u8 8),Z314,Z314⟩,⟨Z1403,Z5567,Z1403,Z1403⟩,⟨(R u46 (R u45 Z2339 45) 46),(R Z6634 u108 108),(R u46 (R u45 Z2339 45) 46),(R u46 (R u45 Z2339 45) 46)⟩,⟨Z3263,Z7709,Z3263,Z3263⟩⟩,⟨⟨(R u76 Z547 76),(R Z4842 u8 8),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1534 93),Z5861,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2612 113),(R Z6832 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3581,(R (R Z7832 u64 64) u108 108),Z3581,Z3581⟩⟩,⟨⟨(R Z932 u84 84),Z5090,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1833,Z6150,Z1833,Z1833⟩,⟨(R u56 Z2852 56),(R Z7171 u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩,Z3884⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z4430,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R Z5366 u84 84),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R (R Z2184 u108 108) u110 110),(R Z6448 u64 64),(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩,⟨Z3062,Z7541,Z3062,Z3062⟩⟩,⟨⟨Z383,(R (R Z4787 u8 8) u84 84),Z383,Z383⟩,⟨Z1424,Z5656,Z1424,Z1424⟩,⟨(R u49 Z2490 49),Z6666,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3317,(R Z7726 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z4860 u8 8) u103 103),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1590 93),Z5990,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z6864 u108 108),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,⟨Z3639,(R Z7852 u64 64),Z3639,Z3639⟩⟩,⟨⟨(R u24 Z990 24),Z5142,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1870 u108 108),Z6210,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2959,Z7242,Z2959,Z2959⟩,(R Z4011 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4147,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1042,Z5213,Z1042,Z1042⟩,⟨(R Z1971 u110 110),Z6284,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2990,Z7314,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z239 65),(R Z4643 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1337,(R Z5415 u84 84),Z1337,Z1337⟩,⟨Z2250,(R Z6542 u108 108),Z2250,Z2250⟩,⟨(R Z3103 u108 108),(R Z7587 u64 64),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4808 u8 8),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1486 93),Z5732,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2525 49),(R Z6708 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3413,(R Z7768 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4889 u8 8),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1737,Z6038,Z1737,Z1737⟩,⟨Z2779,Z6982,Z2779,Z2779⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4261 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1142 u88 88),(R Z5318 u84 84),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u56 Z2047 56),Z6382,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3026,Z7383,Z3026,Z3026⟩⟩,⟨⟨Z289,(R Z4754 u8 8),Z289,Z289⟩,⟨Z1370,Z5476,Z1370,Z1370⟩,⟨(R u109 Z2325 109),Z6608,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3211,(R Z7629 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z510,(R Z4827 u8 8),Z510,Z510⟩,⟨(R u29 Z1503 29),Z5809,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2557 113),Z6800,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3493,(R Z7817 u64 64),Z3493,Z3493⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5075 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u99 Z1801 99),Z6094,(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨(R (R Z2834 u103 103) u120 120),Z7118,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4342,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1195 u88 88),(R Z5342 u84 84),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2136,(R Z6424 u108 108),Z2136,Z2136⟩,⟨Z3046,Z7514,Z3046,Z3046⟩⟩,⟨⟨(R Z323 u8 8),(R Z4771 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1408,Z5580,Z1408,Z1408⟩,⟨(R u109 Z2420 109),(R Z6642 u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3296,(R Z7713 u108 108),Z3296,Z3296⟩⟩,⟨⟨Z556,(R Z4847 u8 8),Z556,Z556⟩,⟨(R u29 Z1554 29),Z5956,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2616 113),Z6840,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3596,(R Z7836 u64 64),Z3596,Z3596⟩⟩,⟨⟨Z941,Z5099,Z941,Z941⟩,⟨Z1837,Z6162,Z1837,Z1837⟩,⟨(R (R u56 Z2861 56) u64 64),Z7183,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩,(R Z3979 u8 8)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z4474,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R u29 Z1255 29),(R Z5375 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2189,Z6504,Z2189,Z2189⟩,⟨Z3072,(R Z7545 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u80 Z390 80),(R (R (R Z4791 u8 8) u84 84) u103 103),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R Z1437 u12 12),Z5669,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u49 Z2497 49),Z6674,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3321,(R Z7741 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4868 u8 8) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1594 93),(R Z6002 u108 108),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2708 113),Z6872,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3691⟩,⟨⟨(R u24 Z994 24),Z5150,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6220,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2969,Z7252,Z2969,Z2969⟩,(R Z4023 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4163,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1077 93),Z5259,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1976 u110 110),Z6350,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2994,Z7343,Z2994,Z2994⟩⟩,⟨⟨(R Z268 u8 8),Z4667,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1349,Z5432,Z1349,Z1349⟩,⟨(R Z2264 u12 12),Z6550,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7605 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4814 u8 8),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1490 93),Z5740,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2529 49),(R Z6730 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3427,(R Z7800 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z4895 u8 8),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1752,Z6058,Z1752,Z1752⟩,⟨(R Z2783 u120 120),(R Z7009 u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4273 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1146,(R Z5324 u84 84),Z1146,Z1146⟩,⟨(R (R Z2077 u103 103) u120 120),Z6392,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3031,(R Z7394 u64 64),Z3031,Z3031⟩⟩,⟨⟨Z293,(R Z4758 u8 8),Z293,Z293⟩,⟨Z1388,Z5522,Z1388,Z1388⟩,⟨(R u46 (R u45 Z2331 45) 46),Z6616,(R u46 (R u45 Z2331 45) 46),(R u46 (R u45 Z2331 45) 46)⟩,⟨(R (R Z3237 u47 47) u61 61),Z7692,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R Z533 u12 12),(R Z4833 u8 8),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1509 29),(R Z5823 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2577 49),Z6807,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3500,(R Z7821 u108 108),Z3500,Z3500⟩⟩,⟨⟨Z904,(R Z5079 u84 84),Z904,Z904⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),Z6114,(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7136 u64 64),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,Z3868⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z4367,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R Z1199 u88 88),(R Z5350 u84 84),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2152,Z6432,Z2152,Z2152⟩,⟨Z3050,(R Z7521 u64 64),Z3050,Z3050⟩⟩,⟨⟨Z343,(R Z4777 u8 8),Z343,Z343⟩,⟨Z1412,Z5620,Z1412,Z1412⟩,⟨Z2435,(R (R Z6650 u64 64) u108 108),Z2435,Z2435⟩,⟨Z3303,(R (R Z7717 u64 64) u108 108),Z3303,Z3303⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z4851 u8 8) u103 103),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1565 29),Z5966,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u56 Z2645 56),Z6846,(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3616,(R Z7842 u64 64),Z3616,Z3616⟩⟩,⟨⟨Z960,Z5127,Z960,Z960⟩,⟨(R u99 Z1848 99),Z6182,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u113 Z2928 113),Z7209,(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z3990 u8 8)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4515,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u93 Z1292 93),(R Z5380 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2212 u41 41) u47 47),Z6512,(R (R Z2212 u41 41) u47 47),(R (R Z2212 u41 41) u47 47)⟩,⟨Z3080,Z7552,Z3080,Z3080⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4796 u8 8) u84 84),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1443,Z5699,Z1443,Z1443⟩,⟨(R u113 Z2508 113),Z6682,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3335,(R Z7747 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R u80 Z708 80),(R Z4873 u8 8),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u80 Z1642 80),Z6010,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2726 113),(R Z6877 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3724⟩,⟨⟨Z998,Z5160,Z998,Z998⟩,⟨Z1940,Z6238,Z1940,Z1940⟩,⟨Z2975,Z7269,Z2975,Z2975⟩,(R Z4042 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4130,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1003,Z5177,Z1003,Z1003⟩,⟨Z1956,Z6262,Z1956,Z1956⟩,⟨Z2983,Z7280,Z2983,Z2983⟩⟩,⟨⟨Z194,Z4547,Z194,Z194⟩,⟨Z1311,(R (R Z5392 u84 84) u103 103),Z1311,Z1311⟩,⟨(R u99 Z2235 99),Z6522,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3091,(R Z7563 u64 64),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z441 65),(R Z4801 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u76 Z1455 76),Z5712,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u113 Z2515 113),Z6694,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3355,Z7756,Z3355,Z3355⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R (R Z4878 u8 8) u103 103),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6020,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u56 Z2749 56),(R Z6931 u64 64),(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4183,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1107 24),Z5292,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2030,Z6364,Z2030,Z2030⟩,⟨Z2999,(R Z7361 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z281,Z4699,Z281,Z281⟩,⟨Z1356,Z5454,Z1356,Z1356⟩,⟨(R u109 Z2318 109),Z6560,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3197,(R Z7614 u108 108),Z3197,Z3197⟩⟩,⟨⟨(R u76 Z499 76),(R Z4819 u8 8),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1495 93),Z5780,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2550 113),Z6773,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3463,Z7805,Z3463,Z3463⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z4903 u8 8),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R Z1759 u97 97),Z6078,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u56 Z2792 56),Z7029,(R u56 Z2792 56),(R u56 Z2792 56)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4306 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1158 24),(R (R Z5332 u84 84) u103 103),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z2110 109),Z6406,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3037,Z7493,Z3037,Z3037⟩⟩,⟨⟨Z298,(R Z4763 u8 8),Z298,Z298⟩,⟨Z1400,Z5552,Z1400,Z1400⟩,⟨(R u46 (R u45 Z2336 45) 46),(R Z6628 u64 64),(R u46 (R u45 Z2336 45) 46),(R u46 (R u45 Z2336 45) 46)⟩,⟨Z3259,Z7706,Z3259,Z3259⟩⟩,⟨⟨(R u76 Z543 76),(R Z4839 u8 8),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1531 93),Z5845,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2603 113),Z6815,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3564,(R (R Z7829 u64 64) u108 108),Z3564,Z3564⟩⟩,⟨⟨Z927,(R Z5085 u84 84),Z927,Z927⟩,⟨Z1830,(R Z6142 u108 108),Z1830,Z1830⟩,⟨(R u56 Z2846 56),(R (R Z7157 u64 64) u108 108),(R u56 Z2846 56),(R u56 Z2846 56)⟩,Z3881⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4386,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u56 (R u24 Z1208 24) 56),(R Z5358 u84 84),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2172,Z6442,Z2172,Z2172⟩,⟨Z3056,(R Z7530 u64 64),Z3056,Z3056⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4784 u8 8) u84 84),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1418,Z5645,Z1418,Z1418⟩,⟨(R u80 Z2471 80),Z6660,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R Z3314 u120 120),(R Z7722 u64 64),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4857 u8 8),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1580 93),Z5980,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2668,Z6859,Z2668,Z2668⟩,⟨Z3633,(R Z7848 u64 64),Z3633,Z3633⟩⟩,⟨⟨(R Z985 u84 84),Z5139,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1857,Z6204,Z1857,Z1857⟩,⟨Z2946,Z7222,Z2946,Z2946⟩,(R Z4002 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4139,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1007 24),(R Z5193 u84 84),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1963,Z6272,Z1963,Z1963⟩,⟨Z2987,Z7285,Z2987,Z2987⟩⟩,⟨⟨(R u65 Z227 65),Z4603,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1327,(R Z5409 u84 84),Z1327,Z1327⟩,⟨Z2245,(R Z6532 u64 64),Z2245,Z2245⟩,⟨Z3100,(R Z7581 u108 108),Z3100,Z3100⟩⟩,⟨⟨Z466,(R (R Z4805 u8 8) u103 103),Z466,Z466⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5720,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2522,Z6702,Z2522,Z2522⟩,⟨Z3375,Z7761,Z3375,Z3375⟩⟩,⟨⟨(R u80 Z805 80),(R Z4886 u8 8),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1734,(R Z6028 u64 64),Z1734,Z1734⟩,⟨Z2770,Z6954,Z2770,Z2770⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4247,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1127,(R Z5313 u84 84),Z1127,Z1127⟩,⟨(R u56 Z2038 56),(R Z6376 u108 108),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3018,(R Z7379 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z286,(R Z4751 u8 8),Z286,Z286⟩,⟨Z1360,Z5466,Z1360,Z1360⟩,⟨(R u109 Z2322 109),(R Z6602 u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3207 u110 110),(R Z7622 u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z503,(R Z4824 u8 8),Z503,Z503⟩,⟨(R u93 Z1499 93),Z5802,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2554 113),Z6795,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3488,Z7810,Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5071,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1763 u97 97),Z6086,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2807,Z7087,Z2807,Z2807⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4326,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1192,(R Z5338 u84 84),Z1192,Z1192⟩,⟨(R u109 Z2122 109),Z6418,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3043,Z7498,Z3043,Z3043⟩⟩,⟨⟨Z315,(R (R Z4768 u8 8) u84 84),Z315,Z315⟩,⟨Z1404,Z5572,Z1404,Z1404⟩,⟨(R u109 Z2409 109),(R Z6636 u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3291,Z7710,Z3291,Z3291⟩⟩,⟨⟨(R u76 Z548 76),(R Z4843 u8 8),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1535 93),Z5866,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6833,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,⟨Z3582,Z7833,Z3582,Z3582⟩⟩,⟨⟨(R Z933 u84 84),Z5091,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1834,Z6154,Z1834,Z1834⟩,⟨(R u56 (R u24 Z2853 24) 56),Z7178,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩,Z3885⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z4442,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R Z5368 u84 84),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R (R Z2185 u108 108) u110 110),Z6494,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3066,Z7542,Z3066,Z3066⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z4788 u8 8) u84 84),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1426,Z5660,Z1426,Z1426⟩,⟨(R u49 Z2492 49),Z6668,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3318,(R Z7729 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4861 u8 8),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1591 93),Z5992,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2678 u84 84),(R (R Z6868 u64 64) u108 108),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3641⟩,⟨⟨Z991,Z5143,Z991,Z991⟩,⟨(R u109 Z1905 109),Z6212,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2962,(R Z7247 u64 64),Z2962,Z2962⟩,(R Z4013 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4151,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1051 29),Z5215,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1972 u110 110),Z6288,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2991,(R Z7319 u64 64),Z2991,Z2991⟩⟩,⟨⟨Z244,Z4651,Z244,Z244⟩,⟨Z1343,Z5422,Z1343,Z1343⟩,⟨Z2253,(R Z6544 u108 108),Z2253,Z2253⟩,⟨(R Z3104 u108 108),Z7591,(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4810 u8 8),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u93 Z1487 93),Z5733,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2526 49),(R Z6710 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3417,(R Z7797 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4891 u8 8),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1749,Z6046,Z1749,Z1749⟩,⟨Z2780,(R Z6991 u64 64),Z2780,Z2780⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4262 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1143 u88 88),(R Z5320 u84 84),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2052 u8 8),Z6384,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z3028,(R Z7387 u64 64),Z3028,Z3028⟩⟩,⟨⟨Z290,(R Z4755 u8 8),Z290,Z290⟩,⟨Z1380,Z5478,Z1380,Z1380⟩,⟨(R u109 Z2326 109),Z6610,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z7631 u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z512,(R Z4829 u8 8),Z512,Z512⟩,⟨(R u29 Z1504 29),Z5810,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2558 113),Z6801,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3495,(R Z7818 u108 108),Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5076 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u99 Z1811 99),(R Z6098 u64 64),(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨(R Z2835 u120 120),(R Z7121 u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4347,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1196 u88 88),(R Z5345 u84 84),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u46 Z2149 46),Z6426,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3047,(R Z7515 u108 108),Z3047,Z3047⟩⟩,⟨⟨Z329,(R Z4772 u8 8),Z329,Z329⟩,⟨Z1409,Z5598,Z1409,Z1409⟩,⟨(R u109 Z2421 109),(R Z6644 u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3297,(R Z7714 u108 108),Z3297,Z3297⟩⟩,⟨⟨Z557,(R Z4848 u8 8),Z557,Z557⟩,⟨(R u29 Z1555 29),Z5958,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 (R u99 Z2617 99) 113),(R Z6841 u108 108),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,⟨Z3613,(R Z7839 u64 64),Z3613,Z3613⟩⟩,⟨⟨Z945,Z5100,Z945,Z945⟩,⟨Z1838,(R Z6166 u64 64),Z1838,Z1838⟩,⟨(R u49 Z2895 49),(R Z7187 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z3983 u8 8)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z4495,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R u93 Z1281 93),(R Z5376 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2199,(R Z6506 u108 108),Z2199,Z2199⟩,⟨(R Z3075 u64 64),(R Z7546 u108 108),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z392,(R (R Z4792 u8 8) u84 84),Z392,Z392⟩,⟨(R Z1439 u12 12),Z5675,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u49 Z2505 49),Z6676,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3323,Z7742,Z3323,Z3323⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4869 u8 8),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1595 93),(R Z6004 u108 108),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2713 113),(R Z6873 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3713⟩,⟨⟨(R u24 Z995 24),Z5152,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1924,Z6224,Z1924,Z1924⟩,⟨Z2970,(R Z7265 u108 108),Z2970,Z2970⟩,(R Z4027 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4167,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u93 Z1082 93),Z5261,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1987,Z6352,Z1987,Z1987⟩,⟨Z2995,(R Z7346 u108 108),Z2995,Z2995⟩⟩,⟨⟨(R Z270 u8 8),Z4671,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1352,Z5433,Z1352,Z1352⟩,⟨(R Z2265 u12 12),Z6552,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7606,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z495,(R Z4815 u8 8),Z495,Z495⟩,⟨(R u93 Z1491 93),Z5744,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2530 49),Z6759,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3428,(R Z7801 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z4896 u8 8),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1753,Z6062,Z1753,Z1753⟩,⟨(R Z2784 u120 120),Z7010,(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4275 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1147 u88 88),(R Z5325 u84 84),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z2079 u103 103) u120 120),Z6394,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z3032,(R Z7396 u64 64),Z3032,Z3032⟩⟩,⟨⟨Z294,(R Z4759 u8 8),Z294,Z294⟩,⟨Z1391,Z5527,Z1391,Z1391⟩,⟨(R u46 (R u45 Z2332 45) 46),Z6618,(R u46 (R u45 Z2332 45) 46),(R u46 (R u45 Z2332 45) 46)⟩,⟨Z3242,Z7693,Z3242,Z3242⟩⟩,⟨⟨(R Z534 u12 12),(R Z4835 u8 8),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1527 93),(R Z5829 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2579 49),Z6810,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3503,(R (R Z7822 u64 64) u108 108),Z3503,Z3503⟩⟩,⟨⟨Z906,(R (R Z5080 u84 84) u103 103),Z906,Z906⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6118,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R Z2839 u103 103),(R Z7145 u108 108),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4378,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1200,(R Z5352 u84 84),Z1200,Z1200⟩,⟨Z2156,Z6434,Z2156,Z2156⟩,⟨Z3051,Z7523,Z3051,Z3051⟩⟩,⟨⟨Z347,(R Z4778 u8 8),Z347,Z347⟩,⟨Z1413,Z5633,Z1413,Z1413⟩,⟨(R u46 Z2446 46),(R (R Z6652 u64 64) u108 108),(R u46 Z2446 46),(R u46 Z2446 46)⟩,⟨Z3309,Z7718,Z3309,Z3309⟩⟩,⟨⟨(R u76 Z594 76),(R Z4852 u8 8),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1566 29),Z5968,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u56 Z2646 56),(R Z6847 u64 64),(R u56 Z2646 56),(R u56 Z2646 56)⟩,⟨Z3618,Z7844,Z3618,Z3618⟩⟩,⟨⟨Z962,Z5131,Z962,Z962⟩,⟨(R u99 Z1850 99),Z6192,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u113 Z2933 113),Z7210,(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R Z3991 u8 8)⟩⟩,⟨⟨⟨Z180,Z4518,Z180,Z180⟩,⟨(R u93 Z1293 93),(R Z5381 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u99 Z2229 99),Z6514,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3083,Z7555,Z3083,Z3083⟩⟩,⟨⟨Z406,(R (R Z4797 u8 8) u84 84),Z406,Z406⟩,⟨(R u76 Z1445 76),Z5708,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u113 Z2510 113),Z6684,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3339,(R Z7748 u108 108),Z3339,Z3339⟩⟩,⟨⟨Z714,(R Z4874 u8 8),Z714,Z714⟩,⟨(R u80 Z1644 80),Z6012,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2731,(R Z6880 u64 64),Z2731,Z2731⟩,Z3725⟩,⟨⟨Z999,Z5163,Z999,Z999⟩,⟨Z1943,Z6242,Z1943,Z1943⟩,⟨Z2976,(R Z7273 u108 108),Z2976,Z2976⟩,(R Z4043 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4131,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1004,Z5185,Z1004,Z1004⟩,⟨Z1957,(R Z6266 u108 108),Z1957,Z1957⟩,⟨Z2984,Z7281,Z2984,Z2984⟩⟩,⟨⟨(R u1 Z195 1),Z4551,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1321,(R Z5400 u84 84),Z1321,Z1321⟩,⟨(R Z2238 u108 108),Z6524,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3093,(R Z7565 u64 64),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z446 65),(R Z4802 u8 8),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u76 Z1458 76),Z5715,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u113 Z2517 113),Z6696,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3357,Z7757,Z3357,Z3357⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4880 u8 8) u103 103),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1712,Z6022,Z1712,Z1712⟩,⟨(R u56 Z2750 56),Z6946,(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4187,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1108 24),Z5295,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2031,Z6370,Z2031,Z2031⟩,⟨Z3005,(R Z7370 u108 108),Z3005,Z3005⟩⟩,⟨⟨Z282,Z4703,Z282,Z282⟩,⟨Z1357,Z5459,Z1357,Z1357⟩,⟨(R u109 Z2319 109),Z6562,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3199,(R (R Z7617 u64 64) u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u76 Z500 76),(R Z4820 u8 8),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1496 93),Z5781,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2551 113),Z6774,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3464,Z7806,Z3464,Z3464⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5058,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R Z1760 u97 97),Z6080,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u56 Z2795 56),Z7048,(R u56 Z2795 56),(R u56 Z2795 56)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4314,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1167,(R Z5333 u84 84),Z1167,Z1167⟩,⟨(R u109 Z2115 109),Z6408,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3038,(R Z7494 u108 108),Z3038,Z3038⟩⟩,⟨⟨Z299,(R Z4765 u8 8),Z299,Z299⟩,⟨Z1401,Z5554,Z1401,Z1401⟩,⟨(R u46 (R u45 Z2337 45) 46),(R Z6630 u108 108),(R u46 (R u45 Z2337 45) 46),(R u46 (R u45 Z2337 45) 46)⟩,⟨Z3260,Z7707,Z3260,Z3260⟩⟩,⟨⟨(R u76 Z545 76),(R Z4840 u8 8),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1532 93),Z5846,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 (R u99 Z2604 99) 113),(R Z6817 u64 64),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,⟨Z3572,(R Z7830 u108 108),Z3572,Z3572⟩⟩,⟨⟨(R Z930 u84 84),(R Z5086 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1831,Z6146,Z1831,Z1831⟩,⟨(R u56 (R u24 Z2847 24) 56),Z7165,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩,Z3882⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z4395,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R Z5360 u84 84),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2182,Z6444,Z2182,Z2182⟩,⟨Z3060,(R Z7539 u108 108),Z3060,Z3060⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4785 u8 8) u84 84),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1420,Z5653,Z1420,Z1420⟩,⟨(R u80 Z2481 80),Z6662,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R Z3315 u120 120),Z7723,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4858 u8 8),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1581 93),Z5986,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2675 u120 120),(R Z6862 u64 64),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3635,(R Z7850 u64 64),Z3635,Z3635⟩⟩,⟨⟨(R Z986 u84 84),(R Z5140 u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1860,(R Z6206 u108 108),Z1860,Z1860⟩,⟨Z2953,Z7238,Z2953,Z2953⟩,(R Z4006 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4143,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1008 24),(R Z5194 u84 84),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1966,Z6274,Z1966,Z1966⟩,⟨Z2988,Z7310,Z2988,Z2988⟩⟩,⟨⟨(R u65 Z232 65),Z4614,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1330,(R Z5410 u84 84),Z1330,Z1330⟩,⟨Z2247,Z6538,Z2247,Z2247⟩,⟨(R Z3101 u108 108),Z7582,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z478,(R Z4806 u8 8),Z478,Z478⟩,⟨(R u93 Z1484 93),Z5722,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2523 49),Z6704,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3382,(R Z7762 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u80 Z807 80),(R Z4887 u8 8),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1735,Z6030,Z1735,Z1735⟩,⟨Z2777,(R Z6958 u64 64),Z2777,Z2777⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4254 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1128,(R Z5314 u84 84),Z1128,Z1128⟩,⟨(R u56 Z2042 56),Z6378,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3020,(R Z7381 u108 108),Z3020,Z3020⟩⟩,⟨⟨Z287,(R (R Z4752 u8 8) u84 84),Z287,Z287⟩,⟨Z1368,Z5471,Z1368,Z1368⟩,⟨(R u109 Z2323 109),(R Z6604 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3208 u110 110),Z7625,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z504,(R Z4825 u8 8),Z504,Z504⟩,⟨(R u29 Z1501 29),Z5805,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2555 113),Z6798,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3489,(R Z7811 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5073 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u99 Z1799 99),Z6088,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2828,(R Z7094 u64 64),Z2828,Z2828⟩,Z3856⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4334,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1193,(R Z5339 u84 84),Z1193,Z1193⟩,⟨(R u109 Z2128 109),Z6420,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3044,(R Z7500 u64 64),Z3044,Z3044⟩⟩,⟨⟨Z320,(R Z4769 u8 8),Z320,Z320⟩,⟨Z1406,Z5578,Z1406,Z1406⟩,⟨(R u109 Z2411 109),(R Z6638 u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3293,(R Z7711 u64 64),Z3293,Z3293⟩⟩,⟨⟨Z551,(R Z4844 u8 8),Z551,Z551⟩,⟨(R u93 Z1536 93),Z5867,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2614 113),Z6834,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3585,Z7834,Z3585,Z3585⟩⟩,⟨⟨Z934,Z5093,Z934,Z934⟩,⟨Z1835,Z6156,Z1835,Z1835⟩,⟨(R u56 (R u24 Z2856 24) 56),Z7180,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩,Z3886⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4451,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u56 (R u24 Z1219 24) 56),(R Z5370 u84 84),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R Z2187 u110 110),Z6496,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3067,Z7543,Z3067,Z3067⟩⟩,⟨⟨Z386,(R (R Z4789 u8 8) u84 84),Z386,Z386⟩,⟨Z1428,Z5661,Z1428,Z1428⟩,⟨(R u49 Z2494 49),(R Z6670 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3319,Z7730,Z3319,Z3319⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4863 u8 8),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1592 93),Z5998,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2679 u84 84) u120 120),Z6869,(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩,Z3680⟩,⟨⟨Z992,Z5145,Z992,Z992⟩,⟨(R u109 Z1906 109),Z6214,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2965,Z7249,Z2965,Z2965⟩,(R Z4015 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4155,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1070 93),Z5230,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1974 u110 110),(R Z6290 u64 64),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2992,Z7326,Z2992,Z2992⟩⟩,⟨⟨Z247,Z4655,Z247,Z247⟩,⟨Z1347,(R Z5423 u103 103),Z1347,Z1347⟩,⟨Z2254,Z6546,Z2254,Z2254⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7592,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4811 u8 8),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1488 93),Z5735,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2527 49),(R Z6712 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3422,(R Z7798 u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u80 Z811 80),(R Z4892 u8 8),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1750,Z6048,Z1750,Z1750⟩,⟨(R Z2781 u120 120),(R Z6994 u108 108),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4266 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1144 u88 88),(R Z5321 u84 84),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2067,Z6386,Z2067,Z2067⟩,⟨Z3029,Z7390,Z3029,Z3029⟩⟩,⟨⟨Z291,(R Z4756 u8 8),Z291,Z291⟩,⟨Z1382,Z5492,Z1382,Z1382⟩,⟨(R (R u109 Z2328 109) u110 110),Z6612,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z7689,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z524,(R (R Z4830 u8 8) u103 103),Z524,Z524⟩,⟨(R u29 Z1506 29),Z5814,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2575,Z6803,Z2575,Z2575⟩,⟨Z3496,(R Z7819 u108 108),Z3496,Z3496⟩⟩,⟨⟨Z883,(R Z5077 u84 84),Z883,Z883⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),Z6102,(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7127 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4358,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1197 u88 88),(R Z5347 u84 84),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2150,Z6428,Z2150,Z2150⟩,⟨Z3048,Z7516,Z3048,Z3048⟩⟩,⟨⟨Z332,(R Z4773 u8 8),Z332,Z332⟩,⟨Z1410,Z5603,Z1410,Z1410⟩,⟨(R u109 Z2424 109),(R Z6646 u108 108),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3300,(R Z7715 u108 108),Z3300,Z3300⟩⟩,⟨⟨Z558,(R Z4849 u8 8),Z558,Z558⟩,⟨(R u29 Z1556 29),Z5962,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2628,Z6842,Z2628,Z2628⟩,⟨Z3614,Z7840,Z3614,Z3614⟩⟩,⟨⟨Z957,Z5104,Z957,Z957⟩,⟨(R u99 Z1845 99),Z6178,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u113 Z2921 113),Z7205,(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R (R Z3986 u8 8) u84 84)⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4503,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u93 Z1286 93),(R Z5377 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R (R Z2210 u35 35) u41 41) u47 47),(R Z6508 u108 108),(R (R (R Z2210 u35 35) u41 41) u47 47),(R (R (R Z2210 u35 35) u41 41) u47 47)⟩,⟨(R Z3077 u64 64),(R Z7547 u108 108),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u80 Z394 80),(R (R Z4793 u8 8) u84 84),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1440,Z5690,Z1440,Z1440⟩,⟨(R u113 Z2506 113),Z6678,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3328,Z7743,Z3328,Z3328⟩⟩,⟨⟨Z671,(R Z4870 u8 8),Z671,Z671⟩,⟨Z1606,Z6006,Z1606,Z1606⟩,⟨(R u113 Z2714 113),Z6875,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3719⟩,⟨⟨(R u24 Z996 24),Z5155,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1936,Z6226,Z1936,Z1936⟩,⟨Z2972,Z7266,Z2972,Z2972⟩,(R Z4031 u8 8)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4171,Z35,Z35⟩,⟨(R u93 Z1083 93),Z5263,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R (R Z1998 u35 35) u37 37) u47 47),Z6358,(R (R (R Z1998 u35 35) u37 37) u47 47),(R (R (R Z1998 u35 35) u37 37) u47 47)⟩,⟨Z2996,(R Z7352 u64 64),Z2996,Z2996⟩⟩,⟨⟨Z275,Z4675,Z275,Z275⟩,⟨Z1353,Z5434,Z1353,Z1353⟩,⟨(R Z2266 u12 12),Z6554,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3158,Z7607,Z3158,Z3158⟩⟩,⟨⟨(R u76 Z496 76),(R Z4816 u8 8),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u93 Z1492 93),Z5745,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2531 49),(R Z6763 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3430,(R (R Z7802 u64 64) u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u80 Z817 80),(R Z4897 u8 8),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨Z1755,Z6070,Z1755,Z1755⟩,⟨Z2785,(R Z7017 u108 108),Z2785,Z2785⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4278 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1148,(R Z5328 u84 84),Z1148,Z1148⟩,⟨(R (R Z2080 u103 103) u120 120),Z6396,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z3033,(R Z7397 u64 64),Z3033,Z3033⟩⟩,⟨⟨Z295,(R (R Z4760 u8 8) u103 103),Z295,Z295⟩,⟨Z1393,Z5537,Z1393,Z1393⟩,⟨(R u46 (R u45 Z2333 45) 46),Z6620,(R u46 (R u45 Z2333 45) 46),(R u46 (R u45 Z2333 45) 46)⟩,⟨Z3244,Z7695,Z3244,Z3244⟩⟩,⟨⟨(R Z536 u12 12),(R Z4836 u8 8),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1528 93),(R Z5831 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2588 49),(R Z6811 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3505,(R Z7823 u108 108),Z3505,Z3505⟩⟩,⟨⟨Z907,(R Z5081 u84 84),Z907,Z907⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),Z6126,(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,⟨(R u56 Z2841 56),(R Z7151 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4381,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1202 24),(R Z5353 u84 84),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2160 u41 41),Z6436,(R Z2160 u41 41),(R Z2160 u41 41)⟩,⟨Z3052,Z7525,Z3052,Z3052⟩⟩,⟨⟨(R Z348 u103 103),(R Z4779 u8 8),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1414,Z5635,Z1414,Z1414⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6654,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨(R Z3311 u120 120),Z7719,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4853 u8 8),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1567 29),Z5974,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u56 Z2647 56),(R Z6856 u108 108),(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3619,(R Z7845 u64 64),Z3619,Z3619⟩⟩,⟨⟨Z979,Z5133,Z979,Z979⟩,⟨(R u99 Z1851 99),Z6194,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u113 Z2934 113),Z7217,(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z3994 u8 8)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4527,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u93 Z1299 93),(R Z5383 u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u99 Z2230 99),Z6516,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3085,(R Z7556 u64 64),Z3085,Z3085⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4798 u8 8) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u76 Z1449 76),(R Z5709 u103 103),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u113 Z2511 113),(R Z6688 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3351,(R Z7749 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R Z722 u110 110),(R Z4875 u8 8),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u80 Z1648 80),Z6014,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2734,(R Z6882 u64 64),Z2734,Z2734⟩,Z3726⟩,⟨⟨(R u24 Z1000 24),(R Z5165 u103 103),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1951,Z6244,Z1951,Z1951⟩,⟨Z2978,(R Z7274 u108 108),Z2978,Z2978⟩,(R Z4047 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4134,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1005,Z5186,Z1005,Z1005⟩,⟨Z1960,(R Z6268 u108 108),Z1960,Z1960⟩,⟨Z2985,(R Z7282 u64 64),Z2985,Z2985⟩⟩,⟨⟨(R u65 Z221 65),Z4595,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1322,(R Z5401 u84 84),Z1322,Z1322⟩,⟨Z2243,Z6528,Z2243,Z2243⟩,⟨Z3096,Z7578,Z3096,Z3096⟩⟩,⟨⟨Z455,(R Z4803 u8 8),Z455,Z455⟩,⟨(R Z1461 u84 84),Z5716,(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u113 Z2519 113),(R Z6698 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3359,(R Z7758 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z776,(R (R Z4882 u8 8) u103 103),Z776,Z776⟩,⟨Z1723,Z6024,Z1723,Z1723⟩,⟨Z2768,Z6949,Z2768,Z2768⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4194,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1111 24),Z5300,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u56 Z2033 56),Z6372,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z3006,(R Z7376 u64 64),Z3006,Z3006⟩⟩,⟨⟨Z283,Z4707,Z283,Z283⟩,⟨Z1358,Z5462,Z1358,Z1358⟩,⟨(R u109 Z2320 109),(R Z6566 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3205 u110 110),Z7618,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u76 Z501 76),(R Z4821 u8 8),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1497 93),(R Z5791 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2552 113),(R Z6778 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3465,(R Z7807 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R u80 Z827 80),Z5062,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R Z1761 u97 97),Z6082,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u56 Z2796 56),(R Z7067 u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩,Z3850⟩⟩,⟨⟨⟨Z88,Z4318,Z88,Z88⟩,⟨Z1187,(R Z5334 u84 84),Z1187,Z1187⟩,⟨(R u109 Z2116 109),Z6410,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3041,Z7495,Z3041,Z3041⟩⟩,⟨⟨Z300,(R Z4766 u8 8),Z300,Z300⟩,⟨Z1402,(R Z5561 u103 103),Z1402,Z1402⟩,⟨(R u46 (R u45 Z2338 45) 46),(R Z6632 u108 108),(R u46 (R u45 Z2338 45) 46),(R u46 (R u45 Z2338 45) 46)⟩,⟨Z3261,Z7708,Z3261,Z3261⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4841 u8 8) u103 103),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1533 93),Z5851,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2605 113),Z6831,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3575,(R (R Z7831 u64 64) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R Z931 u84 84),(R Z5087 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1832,Z6148,Z1832,Z1832⟩,⟨(R u56 (R u24 Z2850 24) 56),(R Z7169 u64 64),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩,Z3883⟩⟩,⟨⟨⟨Z141,Z4415,Z141,Z141⟩,⟨(R u24 Z1212 24),(R Z5363 u84 84),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z6446 u64 64),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3061,Z7540,Z3061,Z3061⟩⟩,⟨⟨(R u80 Z381 80),(R (R Z4786 u8 8) u84 84),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1422,Z5654,Z1422,Z1422⟩,⟨(R (R Z2482 u108 108) u110 110),Z6664,(R (R Z2482 u108 108) u110 110),(R (R Z2482 u108 108) u110 110)⟩,⟨(R Z3316 u120 120),Z7725,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4859 u8 8),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1583 93),Z5988,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2676 u84 84) u120 120),(R Z6863 u108 108),(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩,⟨Z3637,(R Z7851 u64 64),Z3637,Z3637⟩⟩,⟨⟨Z988,Z5141,Z988,Z988⟩,⟨Z1863,(R Z6208 u108 108),Z1863,Z1863⟩,⟨Z2958,Z7240,Z2958,Z2958⟩,(R Z4007 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4146,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1009,(R Z5198 u84 84),Z1009,Z1009⟩,⟨Z1969,Z6278,Z1969,Z1969⟩,⟨Z2989,Z7312,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z233 65),Z4619,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1335,(R Z5411 u84 84),Z1335,Z1335⟩,⟨Z2248,Z6540,Z2248,Z2248⟩,⟨(R Z3102 u108 108),Z7583,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z482 u12 12),(R Z4807 u8 8),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u93 Z1485 93),Z5723,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2524 49),(R Z6706 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3412,(R Z7767 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z4888 u8 8),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1736,Z6034,Z1736,Z1736⟩,⟨Z2778,Z6963,Z2778,Z2778⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4258 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1140,(R Z5317 u84 84),Z1140,Z1140⟩,⟨(R u56 Z2044 56),Z6380,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3023,(R (R Z7382 u64 64) u108 108),Z3023,Z3023⟩⟩,⟨⟨Z288,(R Z4753 u8 8),Z288,Z288⟩,⟨Z1369,Z5474,Z1369,Z1369⟩,⟨(R u109 Z2324 109),Z6606,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3209 u110 110),(R Z7626 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z505,(R Z4826 u8 8),Z505,Z505⟩,⟨(R u29 Z1502 29),Z5808,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2556 113),(R Z6799 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3491,(R Z7816 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5074 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u99 Z1800 99),Z6090,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2831,(R Z7106 u64 64),Z2831,Z2831⟩,Z3857⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4338 u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1194,(R Z5340 u84 84),Z1194,Z1194⟩,⟨(R Z2133 u97 97),(R Z6422 u108 108),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3045,Z7512,Z3045,Z3045⟩⟩,⟨⟨(R Z321 u8 8),(R Z4770 u8 8),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1407,Z5579,Z1407,Z1407⟩,⟨(R u109 Z2412 109),(R Z6640 u108 108),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3294,(R Z7712 u108 108),Z3294,Z3294⟩⟩,⟨⟨Z554,(R Z4846 u8 8),Z554,Z554⟩,⟨Z1552,Z5954,Z1552,Z1552⟩,⟨(R u113 (R u99 Z2615 99) 113),(R Z6838 u64 64),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,⟨Z3586,Z7835,Z3586,Z3586⟩⟩,⟨⟨Z936,Z5095,Z936,Z936⟩,⟨Z1836,Z6158,Z1836,Z1836⟩,⟨(R u56 (R u24 Z2859 24) 56),Z7182,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩,(R Z3978 u8 8)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4458,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R Z5373 u84 84),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R (R Z2188 u108 108) u110 110),Z6502,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3068,Z7544,Z3068,Z3068⟩⟩,⟨⟨(R u80 Z388 80),(R (R Z4790 u8 8) u84 84),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1431,Z5666,Z1431,Z1431⟩,⟨(R u49 Z2496 49),(R Z6672 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3320,(R Z7731 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4865 u8 8),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1593 93),Z6000,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2680 u84 84) u120 120),Z6870,(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩,Z3684⟩,⟨⟨Z993,Z5146,Z993,Z993⟩,⟨(R u109 Z1917 109),Z6218,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2968,Z7251,Z2968,Z2968⟩,(R (R Z4019 u8 8) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4159 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1076 93),Z5258,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1975 u110 110),(R Z6292 u64 64),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2993,(R Z7331 u64 64),Z2993,Z2993⟩⟩,⟨⟨Z267,Z4663,Z267,Z267⟩,⟨Z1348,Z5430,Z1348,Z1348⟩,⟨Z2259,Z6548,Z2259,Z2259⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7596 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4812 u8 8),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1489 93),Z5736,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2528 49),Z6723,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3424,(R Z7799 u108 108),Z3424,Z3424⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R Z4893 u8 8),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨Z1751,Z6050,Z1751,Z1751⟩,⟨(R Z2782 u120 120),Z6995,(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4270 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1145 u88 88),(R Z5322 u84 84),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2069,Z6390,Z2069,Z2069⟩,⟨Z3030,(R Z7391 u64 64),Z3030,Z3030⟩⟩,⟨⟨Z292,(R Z4757 u8 8),Z292,Z292⟩,⟨Z1383,Z5496,Z1383,Z1383⟩,⟨(R u46 (R u45 Z2330 45) 46),Z6614,(R u46 (R u45 Z2330 45) 46),(R u46 (R u45 Z2330 45) 46)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z7691,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z531,(R Z4831 u8 8),Z531,Z531⟩,⟨(R u29 Z1507 29),(R Z5820 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2576 49),(R Z6805 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3498,(R Z7820 u108 108),Z3498,Z3498⟩⟩,⟨⟨Z894,(R Z5078 u84 84),Z894,Z894⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u103 103),Z6106,(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103)⟩,⟨(R (R Z2837 u103 103) u120 120),Z7131,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4362,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1198 u88 88),(R Z5349 u84 84),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2151,Z6430,Z2151,Z2151⟩,⟨Z3049,Z7517,Z3049,Z3049⟩⟩,⟨⟨Z340,(R Z4775 u8 8),Z340,Z340⟩,⟨Z1411,Z5606,Z1411,Z1411⟩,⟨(R Z2433 u103 103),(R Z6648 u108 108),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3302,(R Z7716 u108 108),Z3302,Z3302⟩⟩,⟨⟨Z564,(R Z4850 u8 8),Z564,Z564⟩,⟨(R u29 Z1557 29),Z5964,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u56 Z2641 56),Z6843,(R u56 Z2641 56),(R u56 Z2641 56)⟩,⟨Z3615,(R Z7841 u64 64),Z3615,Z3615⟩⟩,⟨⟨Z959,Z5110,Z959,Z959⟩,⟨(R u99 Z1847 99),Z6180,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u113 Z2927 113),Z7207,(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R (R Z3987 u8 8) u84 84)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4513,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u93 Z1287 93),(R Z5379 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R (R Z2211 u35 35) u41 41) u47 47),Z6510,(R (R (R Z2211 u35 35) u41 41) u47 47),(R (R (R Z2211 u35 35) u41 41) u47 47)⟩,⟨Z3079,(R (R Z7551 u64 64) u108 108),Z3079,Z3079⟩⟩,⟨⟨(R u80 Z397 80),(R (R Z4794 u8 8) u84 84),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u76 Z1442 76),Z5695,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u113 Z2507 113),Z6680,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3333,Z7745,Z3333,Z3333⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R Z4871 u8 8),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6008,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2719 113),Z6876,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3722⟩,⟨⟨Z997,Z5158,Z997,Z997⟩,⟨Z1937,(R Z6232 u64 64),Z1937,Z1937⟩,⟨Z2973,Z7267,Z2973,Z2973⟩,(R Z4039 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4179,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1088 93),Z5280,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R (R Z1999 u35 35) u37 37) u47 47),Z6360,(R (R (R Z1999 u35 35) u37 37) u47 47),(R (R (R Z1999 u35 35) u37 37) u47 47)⟩,⟨Z2997,Z7356,Z2997,Z2997⟩⟩,⟨⟨Z276,Z4683,Z276,Z276⟩,⟨Z1354,Z5436,Z1354,Z1354⟩,⟨(R Z2267 u12 12),Z6556,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7612 u108 108),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z497 76),(R Z4817 u8 8),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u93 Z1493 93),Z5746,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2532 49),Z6769,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3452,Z7803,Z3452,Z3452⟩⟩,⟨⟨(R u80 Z819 80),(R Z4901 u8 8),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1756,(R Z6074 u108 108),Z1756,Z1756⟩,⟨(R Z2786 u120 120),(R (R Z7021 u64 64) u108 108),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4294 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1154 24),(R Z5330 u84 84),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z6398 u64 64),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z3034,Z7490,Z3034,Z3034⟩⟩,⟨⟨Z296,(R Z4761 u8 8),Z296,Z296⟩,⟨Z1394,Z5540,Z1394,Z1394⟩,⟨(R u46 (R u45 Z2334 45) 46),Z6624,(R u46 (R u45 Z2334 45) 46),(R u46 (R u45 Z2334 45) 46)⟩,⟨Z3246,(R Z7696 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u76 Z541 76),(R Z4837 u8 8),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1529 93),Z5842,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2590 49),Z6812,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3506,(R Z7825 u108 108),Z3506,Z3506⟩⟩,⟨⟨Z908,(R Z5082 u84 84),Z908,Z908⟩,⟨Z1818,Z6130,Z1818,Z1818⟩,⟨(R u56 Z2843 56),(R Z7152 u108 108),(R u56 Z2843 56),(R u56 Z2843 56)⟩,Z3879⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z4382,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u24 Z1203 24),(R Z5356 u84 84),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2170,Z6438,Z2170,Z2170⟩,⟨Z3054,Z7526,Z3054,Z3054⟩⟩,⟨⟨(R Z349 u103 103),(R Z4781 u8 8),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1415,Z5636,Z1415,Z1415⟩,⟨Z2469,Z6656,Z2469,Z2469⟩,⟨(R Z3312 u120 120),Z7720,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4854 u8 8),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1568 29),Z5976,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2652,Z6857,Z2652,Z2652⟩,⟨Z3620,Z7846,Z3620,Z3620⟩⟩,⟨⟨Z980,Z5136,Z980,Z980⟩,⟨(R u99 Z1854 99),Z6196,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u113 Z2939 113),Z7219,(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R Z3998 u8 8)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4535,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1304,(R Z5385 u84 84),Z1304,Z1304⟩,⟨(R u99 Z2232 99),Z6518,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3087,Z7559,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z434 65),(R Z4799 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u76 Z1451 76),Z5710,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u113 Z2512 113),Z6690,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3352,(R (R Z7753 u64 64) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z724,(R (R Z4876 u8 8) u103 103),Z724,Z724⟩,⟨(R u80 Z1651 80),Z6016,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u56 Z2736 56),(R Z6883 u64 64),(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z3729⟩,⟨⟨(R u24 Z1001 24),Z5173,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1953,Z6252,Z1953,Z1953⟩,⟨Z2979,(R (R Z7277 u64 64) u108 108),Z2979,Z2979⟩,Z4123⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28101 ok28101)
