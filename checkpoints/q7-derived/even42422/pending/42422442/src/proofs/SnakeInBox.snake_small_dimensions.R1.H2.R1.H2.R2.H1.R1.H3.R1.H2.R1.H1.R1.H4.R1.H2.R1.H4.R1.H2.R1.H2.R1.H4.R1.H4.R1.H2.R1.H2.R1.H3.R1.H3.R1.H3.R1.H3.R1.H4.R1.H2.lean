import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s27955 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3342703) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128105521160329) (lf 918820091125661724) (lf 128105521160329) (lf 128105521160329)) (node (lf 8486466154191170060422) (lf 1135023662652096590) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241449) (lf 134151559610406) (lf 15638241449) (lf 15638241449))) (node (node (lf 9597722763) (lf 107214062026798) (lf 9597722763) (lf 9597722763)) (node (lf 8781442908838841073806) (lf 1134993975838097438) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 61028331806795) (lf 6493884492663606050824) (lf 61028331806795) (lf 61028331806795)) (lf 16309182643)) (node (node (lf 12147925139) (lf 1135007172595253302) (lf 12147925139) (lf 12147925139)) (node (lf 135802102669463) (lf 9297978762848117375020) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 9002803818478277361676) (lf 118211661586583) (lf 118211661586583)) (lf 3187075)) (node (node (lf 1581215) (lf 7084261378811794538524) (lf 1581215) (lf 1581215)) (node (lf 9298023808193998979228) (lf 9298023803242437673012) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1585320401457348688) (lf 6493992585651732906004) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3359035))) (node (node (node (lf 1089541) (lf 92369916755996) (lf 1089541) (lf 1089541)) (node (lf 8633859947400709554314) (lf 92369580572702) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 110514274869385) (lf 698139315632504846) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429720636300764741676) (lf 9002947953457562779696) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 95118293049477) (lf 783720904101576748) (lf 95118293049477) (lf 95118293049477)) (node (lf 106114751766697) (lf 95668786544686) (lf 106114751766697) (lf 106114751766697)) (node (lf 53331750412361) (lf 8560081958509419560968) (lf 53331750412361) (lf 53331750412361)) (lf 1135041812513980596)) (node (node (lf 12282159251) (lf 1008911876090257472) (lf 12282159251) (lf 12282159251)) (node (lf 12416639157) (lf 1008900880974069804) (lf 12416639157) (lf 12416639157)) (node (lf 680011) (lf 114358605185036) (lf 680011) (lf 680011)) (lf 3375377)) (node (node (lf 1351717) (lf 963862689703706652) (lf 1351717) (lf 1351717)) (node (lf 1564847) (lf 7896071254737473241142) (lf 1564847) (lf 1564847)) (node (lf 1925315) (lf 8707601875600417259542) (lf 1925315) (lf 1925315)) (lf 3227975))) (node (node (node (lf 13221798021) (lf 85767142006812) (lf 13221798021) (lf 13221798021)) (node (lf 103915728511117) (lf 7527055295275178770462) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758980235) (lf 882795697320525860) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 108864805060676) (lf 1957999) (lf 1957999))) (node (node (lf 5301985295) (lf 1135001675037114412) (lf 5301985295) (lf 5301985295)) (node (lf 29140480991253) (lf 963875884648546368) (lf 29140480991253) (lf 29140480991253)) (node (lf 16309215443) (lf 130851011411976) (lf 16309215443) (lf 16309215443)) (lf 7986913337)) (node (node (lf 1515657) (lf 954875276826345539) (lf 1515657) (lf 1515657)) (node (lf 94905178124558540946620442) (lf 7379562416274619760686) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389402717) (lf 6789149494732342476814) (lf 8389402717) (lf 8389402717)) (lf 3440927)) (node (node (lf 8412526040113556504708) (lf 7084333436405832597532) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1614019) (lf 7822320312737077985344) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 127553416003606) (lf 15638241477) (lf 15638241477)) (lf 3391829))) (node (node (node (lf 11208351879) (lf 878307491057238046) (lf 11208351879) (lf 11208351879)) (node (lf 61026184060943) (lf 7379562407478526738462) (lf 61026184060943) (lf 61026184060943)) (node (lf 112713566560397) (lf 12349300792) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040730801) (lf 134153707094086) (lf 16040730801) (lf 16040730801))) (node (node (lf 5436219407) (lf 819754099167117364) (lf 5436219407) (lf 5436219407)) (node (lf 9002857884217955877012) (lf 7084333445201925619756) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470204565) (lf 8707538819708075819020) (lf 134704470204565) (lf 134704470204565)) (lf 139104127525053)) (node (node (lf 10537312397) (lf 1008922877850550356) (lf 10537312397) (lf 10537312397)) (node (lf 4094074925) (lf 1008901980485697582) (lf 4094074925) (lf 4094074925)) (node (lf 14832738461) (lf 8560117990604973473806) (lf 14832738461) (lf 14832738461)) (lf 3375405)) (node (node (lf 101716168335525) (lf 7379517370382741323804) (lf 101716168335525) (lf 101716168335525)) (node (lf 117111747289221) (lf 9298167925027583557696) (lf 117111747289221) (lf 117111747289221)) (node (lf 6912794663) (lf 127554355527716) (lf 6912794663) (lf 6912794663)) (lf 3440993)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 8560118005452542083208) (lf 9298077833243826683932) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259987013) (lf 9298167936022699835476) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449976939) (lf 101166881374256) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624270987) (lf 107215269986368) (lf 13624270987) (lf 13624270987)) (node (lf 1450033) (lf 9298122870339612098590) (lf 1450033) (lf 1450033)) (node (lf 61029271330887) (lf 9002641686692668473352) (lf 61029271330887) (lf 61029271330887)) (lf 8389566549)) (node (node (lf 12147990677) (lf 918839888039215168) (lf 12147990677) (lf 12147990677)) (node (lf 7010591510958326464662) (lf 7822284272944942678060) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951430) (lf 101164465455116) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3293443)) (node (node (lf 1843357) (lf 7822131141761518780444) (lf 1843357) (lf 1843357)) (node (lf 4362592287) (lf 8265060178308352278580) (lf 4362592287) (lf 4362592287)) (node (lf 876579) (lf 96766955749396) (lf 876579) (lf 876579)) (lf 3375425))) (node (node (node (lf 2483200005) (lf 783715955829489692) (lf 2483200005) (lf 2483200005)) (node (lf 26941055082509) (lf 1134999475678314526) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107132035269) (lf 792711607997562894) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104127639725) (lf 134152230699056) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 774704907278172292) (lf 864785697394393132) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 864788446912544936) (lf 864790095776448564) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6510223437) (lf 9002839845076273135624) (lf 6510223437) (lf 6510223437)) (lf 1135041811574325428)) (node (node (lf 12282159239) (lf 1135014321366990912) (lf 12282159239) (lf 12282159239)) (node (lf 106115288703145) (lf 9298122878036193493036) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810635) (lf 130851279847436) (lf 1810635) (lf 1810635)) (lf 3522833)) (node (node (lf 88255274414894044026257412) (lf 6641602571436743295004) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11806208975238779568176) (lf 8265042165009354391606) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1597603) (lf 6789194535126662774806) (lf 1597603) (lf 1597603)) (lf 3457353))) (node (node (node (lf 2617319431) (lf 1008892084880957468) (lf 2617319431) (lf 2617319431)) (node (lf 130303739076749) (lf 8264925058224903012382) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551710789) (lf 891803996086911014) (lf 59928551710789) (lf 59928551710789)) (node (lf 1958123) (lf 127556503011396) (lf 1958123) (lf 1958123))) (node (node (lf 96217938911367) (lf 864786796906020910) (lf 96217938911367) (lf 96217938911367)) (node (lf 64324987297813) (lf 1008916278968844360) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 6493893502061884063756) (lf 1744981) (lf 1744981)) (lf 958569)) (node (node (lf 253979) (lf 1008918479804039244) (lf 253979) (lf 253979)) (node (lf 1548443) (lf 7896071250339426730030) (lf 1548443) (lf 1548443)) (node (lf 6241820701) (lf 7231916388498450808846) (lf 6241820701) (lf 6241820701)) (lf 3178789)) (node (node (lf 10847144912192639614982) (lf 7822203199355556839452) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1613893) (lf 7822338327135587500096) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 135249997512726) (lf 15906676901) (lf 15906676901)) (lf 3408215))) (node (node (node (lf 13356032135) (lf 89620801503262) (lf 13356032135) (lf 13356032135)) (node (lf 91277957880799342247591950) (lf 7896071241543333707806) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 130306960662733) (lf 13154607172) (lf 130306960662733) (lf 130306960662733)) (node (lf 15638077617) (lf 134154378182736) (lf 15638077617) (lf 15638077617))) (node (node (lf 5436219401) (lf 98961281540148) (lf 5436219401) (lf 5436219401)) (node (lf 31339772698647) (lf 7822203208151649861676) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098995421161226388) (lf 8707601870102859120652) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 139104060407996)) (node (node (lf 1302559) (lf 1008923975214694486) (lf 1302559) (lf 1302559)) (node (lf 8389107757) (lf 9298122879135705120814) (lf 8389107757) (lf 8389107757)) (node (lf 6510338135) (lf 107761669537806) (lf 6510338135) (lf 6510338135)) (lf 3359023)) (node (node (lf 97318121824393) (lf 9297978754052024352796) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412670170696942895236) (lf 1135017065582280776) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257831) (lf 135250937036836) (lf 15638257831) (lf 15638257831)) (lf 3539297)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 3154485291) (lf 9298113862040845713436) (lf 3154485291) (lf 3154485291)) (node (lf 57729259986953) (lf 698134917183275016) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943819) (lf 7305793455477668479024) (lf 16040943819) (lf 16040943819))) (node (node (lf 1946263557) (lf 13087604814) (lf 1946263557) (lf 1946263557)) (node (lf 4362477613) (lf 864785697729937452) (lf 4362477613) (lf 4362477613)) (node (lf 100949364581849158054887438) (lf 78074452492296) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 139104664576213)) (node (node (lf 14295670933) (lf 105558351306816) (lf 14295670933) (lf 14295670933)) (node (lf 9076653869361651826838) (lf 7527172396562072010796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553853078) (lf 7305793435686459179020) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3482023)) (node (node (lf 303139) (lf 774711505353801756) (lf 303139) (lf 303139)) (node (lf 12953575607) (lf 1135006070466002996) (lf 12953575607) (lf 12953575607)) (node (lf 1990885) (lf 101165002326036) (lf 1990885) (lf 1990885)) (lf 3506497))) (node (node (node (lf 10000343173) (lf 864776894858919964) (lf 10000343173) (lf 10000343173)) (node (lf 90671650296583557193433100) (lf 7084324430306089467934) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1044949476249747652) (lf 936833944174329870) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906676909) (lf 114361557975096) (lf 15906676909) (lf 15906676909))) (node (node (lf 7527046286980775231620) (lf 900827139401121836) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7717969971) (lf 1135006073419169844) (lf 7717969971) (lf 7717969971)) (node (lf 15101206733) (lf 7674737322161552801800) (lf 15101206733) (lf 15101206733)) (lf 16577880247)) (node (node (lf 118209782145171) (lf 109956397858883) (lf 118209782145171) (lf 118209782145171)) (node (lf 864792845495992488) (lf 810743595673223214) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1826971) (lf 6493929531958414721038) (lf 1826971) (lf 1826971)) (lf 3375389)) (node (node (lf 99517145063557) (lf 7527046286976412385308) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953559217) (lf 9298077847537477845046) (lf 12953559217) (lf 12953559217)) (node (lf 7047258149) (lf 9076590800270807924758) (lf 7047258149) (lf 7047258149)) (lf 3490125))) (node (node (node (lf 2617434119) (lf 107213659291678) (lf 2617434119) (lf 2617434119)) (node (lf 8707655931444491223180) (lf 810734799580200990) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928820162573) (lf 828759096714264624) (lf 59928820162573) (lf 59928820162573)) (node (lf 1958063) (lf 135253084520516) (lf 1958063) (lf 1958063))) (node (node (lf 95668115988618) (lf 918829992434565166) (lf 95668115988618) (lf 95668115988618)) (node (lf 134702591025331) (lf 123156577386574) (lf 134702591025331) (lf 134702591025331)) (node (lf 12544200348022960848916) (lf 8559928838321111941132) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 1693418338862825528)) (node (node (lf 1269907) (lf 117653516173379) (lf 1269907) (lf 1269907)) (node (lf 1466539) (lf 8265042160611307880494) (lf 1466539) (lf 1466539)) (node (lf 15101305045) (lf 8560081961807954444302) (lf 15101305045) (lf 15101305045)) (lf 3309861)) (node (node (lf 100616656707719) (lf 7084360458003596869660) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681115943859833552900) (lf 954868679756595264) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9003074085041038983332) (lf 96768029491236) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3359067))) (node (node (node (lf 11342520455) (lf 963857187447791646) (lf 11342520455) (lf 11342520455)) (node (lf 131403519221927) (lf 8265042151815214858270) (lf 131403519221927) (lf 131403519221927)) (node (lf 121509793800333) (lf 1044943973456347206) (lf 121509793800333) (lf 121509793800333)) (node (lf 130857723101360) (lf 134155988795496) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1225023082331226120) (lf 1008913530995081268) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 65424633159703) (lf 7084360466799689891884) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 7674593209172499939340) (lf 65426780905495) (lf 65426780905495)) (lf 16510730430)) (node (node (lf 10551960982613777399822) (lf 1135024762163740739) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953559197) (lf 819754093462863924) (lf 12953559197) (lf 12953559197)) (node (lf 6376054815) (lf 114358739402766) (lf 6376054815) (lf 6376054815)) (lf 3178801)) (node (node (lf 128104447402121) (lf 7822284264148849655836) (lf 128104447402121) (lf 128104447402121)) (node (lf 98531217785703672605851654) (lf 1008918473160114252) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 9076590809066900946982) (lf 16577781959) (lf 16577781959)) (lf 3211625)))) (node (node (node (node (lf 1597579) (lf 3383707) (lf 1597579) (lf 1597579)) (node (lf 15772000427) (lf 783718704742776862) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874249) (lf 698136016963354636) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792429613) (lf 8560181059691454447664) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 42334217805837) (lf 123156577386563) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702701) (lf 1135001675372658732) (lf 11879702701) (lf 11879702701)) (node (lf 1712209) (lf 7231916385199915925512) (lf 1712209) (lf 1712209)) (lf 139104664461493)) (node (node (lf 1237015) (lf 963875884313002048) (lf 1237015) (lf 1237015)) (node (lf 4362543159) (lf 7822338316140471222316) (lf 4362543159) (lf 4362543159)) (node (lf 1007709) (lf 108861046964236) (lf 1007709) (lf 1007709)) (lf 3178761)) (node (node (lf 1351843) (lf 864783497901375516) (lf 1351843) (lf 1351843)) (node (lf 12819292335) (lf 7379562420672666271798) (lf 12819292335) (lf 12819292335)) (node (lf 1990887) (lf 127553281785876) (lf 1990887) (lf 1990887)) (lf 3293509))) (node (node (node (lf 11074117765) (lf 918823944650850332) (lf 11074117765) (lf 11074117765)) (node (lf 95119232770189) (lf 9297933719155262193694) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044949476249731208) (lf 1071941932995690510) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 139104127590573) (lf 130854232637496) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5301723147) (lf 963864884029186092) (lf 5301723147) (lf 5301723147)) (node (lf 12282388627) (lf 1008906383364194358) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 8707800026287440527368) (lf 5839167571) (lf 5839167571)) (lf 16577650871)) (node (node (lf 1237129) (lf 1135017068199903304) (lf 1237129) (lf 1237129)) (node (lf 516147) (lf 7527091332868290822190) (lf 516147) (lf 516147)) (node (lf 999920077649821850) (lf 6493992582353198022670) (lf 999920077649821850) (lf 999920077649821850)) (lf 3490077)) (node (node (lf 125905692565637) (lf 8264916049926136627228) (lf 125905692565637) (lf 125905692565637)) (node (lf 565315) (lf 9298122883533751631926) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 108861718052886) (lf 7852564517) (lf 7852564517)) (lf 3440975))) (node (node (node (lf 10134560903) (lf 810737553727979550) (lf 10134560903) (lf 10134560903)) (node (lf 1433647) (lf 7084369466302363254814) (lf 1433647) (lf 1433647)) (node (lf 100344827939107644646129676) (lf 11812429872) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040960209) (lf 8707800060372300988486) (lf 16040960209) (lf 16040960209))) (node (node (lf 3288457229) (lf 1008901980485607470) (lf 3288457229) (lf 3288457229)) (node (lf 6936804533563976614036) (lf 1135024765116842070) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 117112149942421) (lf 7674512144379207122956) (lf 117112149942421) (lf 117112149942421)) (lf 2072701)) (node (node (lf 10478164980977407000588) (lf 138549404860494) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362575925) (lf 8265060175009817395246) (lf 4362575925) (lf 4362575925)) (node (lf 14832804045) (lf 7231952417295469838350) (lf 14832804045) (lf 14832804045)) (lf 3227943)) (node (node (lf 8486285992611741450374) (lf 7896017197248293535772) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125908377215173) (lf 8265096213702441074752) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047274535) (lf 8707691955289546227748) (lf 7047274535) (lf 7047274535)) (lf 3539291))) (node (node (node (lf 13490266249) (lf 1134993975838007326) (lf 13490266249) (lf 13490266249)) (node (lf 131403384971431) (lf 9298077834343338311710) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707800064226900869260) (lf 1071971070926241872) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16443662547) (lf 135255768875116) (lf 16443662547) (lf 16443662547))) (node (node (lf 1220629) (lf 864791188510081078) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 7084369473998944649260) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104419007622332438) (lf 7674638245168773726220) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 1024097)) (node (node (lf 8191210140077751713934) (lf 756691609286066204) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980091061) (lf 864790089736650804) (lf 16980091061) (lf 16980091061)) (node (lf 1827031) (lf 130851414065166) (lf 1827031) (lf 1827031)) (lf 3359031)) (node (node (lf 128105521160357) (lf 7527172387765978988572) (lf 128105521160357) (lf 128105521160357)) (node (lf 118210990497927) (lf 8265105227498765598796) (lf 118210990497927) (lf 118210990497927)) (node (lf 1621353597059760200) (lf 114360350015526) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3244397))))) (node (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 6789194545579406164104) (lf 7822338307344378200092) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1035945575395639430) (lf 1008923970718318670) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638012073) (lf 135251071254566) (lf 15638012073) (lf 15638012073))) (node (node (lf 11476770955) (lf 98967322124340) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959783715651726) (lf 8265096195010743402526) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 61028331806791) (lf 6789032397843495747592) (lf 61028331806791) (lf 61028331806791)) (lf 1108019665060905138)) (node (node (lf 14295408787) (lf 900825489529700416) (lf 14295408787) (lf 14295408787)) (node (lf 135801968418983) (lf 7379562415175108132908) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804653068487) (lf 7231952416195958210572) (lf 135804653068487) (lf 135804653068487)) (lf 3195139)) (node (node (lf 1843359) (lf 7379409283991684235292) (lf 1843359) (lf 1843359)) (node (lf 1564735) (lf 8265042163909842763828) (lf 1564735) (lf 1564735)) (node (lf 15101321425) (lf 90169885884436) (lf 15101321425) (lf 15101321425)) (lf 3391803))) (node (node (node (lf 2483101701) (lf 107213659275292) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 954855490583167006) (lf 1417261) (lf 1417261)) (node (lf 128107132035271) (lf 738675560569667598) (lf 128107132035271) (lf 128107132035271)) (node (lf 16980484331) (lf 127555160834096) (lf 16980484331) (lf 16980484331))) (node (node (lf 112710479093893) (lf 878297596391964716) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879686313) (lf 1008901985317683246) (lf 11879686313) (lf 11879686313)) (node (lf 5436465225) (lf 9002803816279254106120) (lf 5436465225) (lf 5436465225)) (lf 1135041812513849524)) (node (node (lf 14429642899) (lf 1008913531800387648) (lf 14429642899) (lf 14429642899)) (node (lf 106115288719529) (lf 1135001672419491884) (lf 106115288719529) (lf 106115288719529)) (node (lf 104576584825608356753915930) (lf 9002947933666353479692) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3408145)) (node (node (lf 10773348927599370608674) (lf 1008898685977493532) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1564831) (lf 8265006136212335362102) (lf 1564831) (lf 1564831)) (node (lf 1925283) (lf 6494001593950499291158) (lf 1925283) (lf 1925283)) (lf 3260743))) (node (node (node (lf 1105927) (lf 954848888547205148) (lf 1105927) (lf 1105927)) (node (lf 130304007577741) (lf 783713201815928862) (lf 130304007577741) (lf 130304007577741)) (node (lf 15772246155) (lf 891802896575283236) (lf 15772246155) (lf 15772246155)) (node (lf 61030076637231) (lf 114362363281476) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 25840603750411) (lf 1135001672419401772) (lf 25840603750411) (lf 25840603750411)) (node (lf 64324987412517) (lf 1008911880922333248) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430134419) (lf 134149546344456) (lf 14430134419) (lf 14430134419)) (lf 974953)) (node (node (lf 101165137297544) (lf 963882476215304259) (lf 101165137297544) (lf 101165137297544)) (node (lf 1564861) (lf 7527136368864564609070) (lf 1564861) (lf 1564861)) (node (lf 6510321693) (lf 91268994875406) (lf 6510321693) (lf 6510321693)) (lf 3473695)) (node (node (lf 1368103) (lf 7379481341585722294300) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 8265042170506912530496) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 129752439291926) (lf 15638241445) (lf 15638241445)) (lf 3424597))) (node (node (node (lf 13355835527) (lf 900827138461597726) (lf 13355835527) (lf 13355835527)) (node (lf 61026049810471) (lf 7527136360068471586846) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886871693) (lf 891820488761327684) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906709713) (lf 127557308317776) (lf 15906709713) (lf 15906709713))) (node (node (lf 3288440841) (lf 864790095440904244) (lf 3288440841) (lf 3288440841)) (node (lf 9002857885867424645268) (lf 7379481350381815316524) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269653364932) (lf 6493992581253686394892) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 139104597410012)) (node (node (lf 12684861581) (lf 1135023665269669972) (lf 12684861581) (lf 12684861581)) (node (lf 4094074909) (lf 1135002771931119662) (lf 4094074909) (lf 4094074909)) (node (lf 16980353181) (lf 8781478919489890746382) (lf 16980353181) (lf 16980353181)) (lf 3391789)) (node (node (lf 92919941079177) (lf 7527091322972686172188) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412670172896167502018) (lf 8265060189303468556360) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040927463) (lf 129753378816036) (lf 16040927463) (lf 16040927463)) (lf 3473761)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (node (lf 8560118009301034123400) (lf 1008892084881047580) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 40136939708425) (lf 9298167937122211463254) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 8707691961886615994416) (lf 16040960235) (lf 16040960235))) (node (node (lf 7453250302387237781643) (lf 109962438402120) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737416622125) (lf 9298167906335885885470) (lf 35737416622125) (lf 35737416622125)) (node (lf 61028197523471) (lf 6493893499862860808200) (lf 61028197523471) (lf 61028197523471)) (lf 8389566517)) (node (node (lf 14295474325) (lf 918839882200670272) (lf 14295474325) (lf 14295474325)) (node (lf 9076653869361651925158) (lf 7896071249239915102252) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999917328870719638) (lf 8560117989505461846028) (lf 999917328870719638) (lf 999917328870719638)) (lf 3326211)) (node (node (lf 1843393) (lf 7895918118056491204636) (lf 1843393) (lf 1843393)) (node (lf 4228309039) (lf 9298077846437966217268) (lf 4228309039) (lf 4228309039)) (node (lf 106994141370981130044981282) (lf 8707655917696434176020) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408193))) (node (node (node (lf 4630683653) (lf 810737553593761820) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416805) (lf 6420241643651337650206) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912455598217) (lf 828747553117241358) (lf 114912455598217) (lf 114912455598217)) (node (lf 130307900154029) (lf 135251742343216) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 918820095354028164) (lf 864785690951942188) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1466419) (lf 918833291304992820) (lf 1466419) (lf 1466419)) (node (lf 6510223433) (lf 7674728314962298044424) (lf 6510223433) (lf 6510223433)) (lf 2023543)) (node (node (lf 14429642887) (lf 918844286085726280) (lf 14429642887) (lf 14429642887)) (node (lf 12953526453) (lf 9298167914032467279916) (lf 12953526453) (lf 12953526453)) (node (lf 1810587) (lf 134149814779916) (lf 1810587) (lf 1810587)) (lf 3162391)) (node (node (lf 99517413531813) (lf 6715389547731715719196) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575609) (lf 9298059833138968330294) (lf 12953575609) (lf 12953575609)) (node (lf 8929278100447367282850) (lf 7305703369191469744150) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375437))) (node (node (node (lf 4764803079) (lf 1008913529384468508) (lf 4764803079) (lf 4764803079)) (node (lf 130304812884109) (lf 9297942726354516951070) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928820162629) (lf 936839992360697894) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943791) (lf 129755526299716) (lf 16040943791) (lf 16040943791))) (node (node (lf 783713206178758790) (lf 864786790463569966) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93091568025198314593337380) (lf 112161460961356) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 46734814781461) (lf 7305550241306580729868) (lf 46734814781461) (lf 46734814781461)) (lf 958521)) (node (node (lf 221195) (lf 1135019267223158860) (lf 221195) (lf 221195)) (node (lf 1564851) (lf 8265006131814288850990) (lf 1564851) (lf 1564851)) (node (lf 8389369933) (lf 7305703364793423233038) (lf 8389369933) (lf 8389369933)) (lf 3195173)) (node (node (lf 88859811120685952352403462) (lf 7895990175650529263644) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 46734412161093) (lf 7896125303430559924288) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 91270471270436) (lf 16443547845) (lf 16443547845)) (lf 3424599))) (node (node (node (lf 7305658333200028598407) (lf 86866653634590) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 91277957943850287122169870) (lf 8265006123018195828766) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510062301325) (lf 13154345028) (lf 121510062301325) (lf 121510062301325)) (node (lf 130857723298000) (lf 135253889826896) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1225005487863463944) (lf 954862087988478004) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 65424767508519) (lf 7895990184446622285868) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269653250196) (lf 9002749775282748817420) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 1139544861982818492)) (node (node (lf 10551816850382935736334) (lf 1008923970718318659) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8389107741) (lf 9298167915131978907694) (lf 8389107741) (lf 8389107741)) (node (lf 6510338127) (lf 8707745986390446866446) (lf 6510338127) (lf 6510338127)) (lf 3457327)) (node (node (lf 128104984289447) (lf 7379562406379015110684) (lf 128104984289447) (lf 128104984289447)) (node (lf 8412670172895966150788) (lf 8265096218100487585864) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577847527) (lf 6789194543922755797030) (lf 16577847527) (lf 16577847527)) (lf 3162467)))) (node (node (node (node (lf 1597575) (lf 3473789) (lf 1597575) (lf 1597575)) (node (lf 3020251147) (lf 8265105201110486532124) (lf 3020251147) (lf 3020251147)) (node (lf 57729796874309) (lf 698136016694919176) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943787) (lf 107763951239216) (lf 16040943787) (lf 16040943787))) (node (node (lf 3020136461) (lf 116559508168788) (lf 3020136461) (lf 3020136461)) (node (lf 1369129474381430828) (lf 918828893258481708) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 100949364644900102929465358) (lf 90169080578056) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 139104664576181)) (node (node (lf 99516339626117) (lf 107215269249088) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515577) (lf 900814488709169196) (lf 1515577) (lf 1515577)) (node (lf 778333) (lf 107761535320076) (lf 778333) (lf 778333)) (lf 3514795)) (node (node (lf 319523) (lf 783718704608559132) (lf 319523) (lf 319523)) (node (lf 12953575599) (lf 8265096207105371308084) (lf 12953575599) (lf 12953575599)) (node (lf 1876163) (lf 107762072190996) (lf 1876163) (lf 1876163)) (lf 3522881))) (node (node (node (lf 11074084997) (lf 878307490923020316) (lf 11074084997) (lf 11074084997)) (node (lf 90673421238059478307651620) (lf 7527046288075924013086) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 936859236700815496) (lf 936826796073680910) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16980484301) (lf 9002947957855609290808) (lf 16980484301) (lf 16980484301))) (node (node (lf 918828892453707908) (lf 918828892922937388) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12282405043) (lf 864791195288076342) (lf 12282405043) (lf 12282405043)) (node (lf 15101206729) (lf 108860778528776) (lf 15101206729) (lf 15101206729)) (lf 135805995245751)) (node (node (lf 118208171532423) (lf 109964249645128) (lf 118208171532423) (lf 118208171532423)) (node (lf 516157) (lf 8264952088618760306734) (lf 516157) (lf 516157)) (node (lf 1728715) (lf 7305586271203111387150) (lf 1728715) (lf 1728715)) (lf 3391773)) (node (node (lf 125906229469349) (lf 774704903049543708) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953526449) (lf 1008906378532208694) (lf 12953526449) (lf 12953526449)) (node (lf 7315693637) (lf 7305739397988488773654) (lf 7315693637) (lf 7315693637)) (lf 3539277))) (node (node (node (lf 4764917767) (lf 774708756708950046) (lf 4764917767) (lf 4764917767)) (node (lf 8707709976289488486540) (lf 7822230222052832739358) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928551661581) (lf 882802294390292528) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943791) (lf 8707908145663846449220) (lf 16040943791) (lf 16040943791))) (node (node (lf 95668115988614) (lf 95668451000366) (lf 95668115988614) (lf 95668115988614)) (node (lf 134702322573477) (lf 138549740404814) (lf 134702322573477) (lf 134702322573477)) (node (lf 12544308438262509879316) (lf 8707502790911056789516) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1024123)) (node (node (lf 1269899) (lf 123156241842254) (lf 1269899) (lf 1269899)) (node (lf 1400987) (lf 9298059828740921819182) (lf 1400987) (lf 1400987)) (node (lf 15101305037) (lf 8707655914397899292686) (lf 15101305037) (lf 15101305037)) (lf 3326245)) (node (node (lf 127005875314855) (lf 7379508363183486566428) (lf 127005875314855) (lf 127005875314855)) (node (lf 117111747322053) (lf 963875879145553984) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892455) (lf 8707655926492527198244) (lf 1892455) (lf 1892455)) (lf 3391835))) (node (node (node (lf 13490004103) (lf 1008893184392585246) (lf 13490004103) (lf 13490004103)) (node (lf 105015240155279) (lf 918821190637289502) (lf 105015240155279) (lf 105015240155279)) (node (lf 130305886822541) (lf 1071965573368102982) (lf 130305886822541) (lf 130305886822541)) (node (lf 130857454665904) (lf 135255500439656) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 1225023082331209736) (lf 1135006073083625524) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 93696104730989123407855654) (lf 7527082324569524437036) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104422856248672326) (lf 91268860657676) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 16510599358)) (node (node (lf 86441664369572064459407374) (lf 1135030262339436640) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16980123837) (lf 8264961099116549947444) (lf 16980123837) (lf 16980123837)) (node (lf 6375989279) (lf 9076734911060837531662) (lf 6375989279) (lf 6375989279)) (lf 3244337)) (node (node (lf 97318121808009) (lf 7896071240443822080028) (lf 97318121808009) (lf 97318121808009)) (node (lf 98531217821732469624815622) (lf 1135019264605536332) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 101166210285606) (lf 16577781927) (lf 16577781927)) (lf 3309929)))) (node (node (node (node (lf 1335443) (lf 138551552344099) (lf 1335443) (lf 1335443)) (node (lf 11745452171) (lf 810740302507048990) (lf 11745452171) (lf 11745452171)) (node (lf 12101532530700077006856) (lf 639588121155059724) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 68726792233005) (lf 8707755012281399296048) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95118293049483) (lf 123158389915744) (lf 95118293049483) (lf 95118293049483)) (node (lf 106114751783081) (lf 810743601713020974) (lf 106114751783081) (lf 106114751783081)) (node (lf 44535523156041) (lf 7305703361494888349704) (lf 44535523156041) (lf 44535523156041)) (lf 139104664330421)) (node (node (lf 47832447049751) (lf 963875879145463872) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543157) (lf 7896125292435443646508) (lf 4362543157) (lf 4362543157)) (node (lf 778323) (lf 8560181039900245147660) (lf 778323) (lf 778323)) (lf 3211529)) (node (node (lf 1368227) (lf 900812294920405020) (lf 1368227) (lf 1368227)) (node (lf 12819292319) (lf 7527136373262611120182) (lf 12819292319) (lf 12819292319)) (node (lf 1892547) (lf 129752305074196) (lf 1892547) (lf 1892547)) (lf 3342661))) (node (node (node (lf 13221601413) (lf 918820090991370268) (lf 13221601413) (lf 13221601413)) (node (lf 130303739125925) (lf 6641611579735509680158) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663051) (lf 792718756500865044) (lf 1663051) (lf 1663051)) (node (lf 130307497500845) (lf 134152767569976) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 2080497671) (lf 1008900885470511148) (lf 2080497671) (lf 2080497671)) (node (lf 16308953267) (lf 900825489865244736) (lf 16308953267) (lf 16308953267)) (node (lf 14430150867) (lf 9002947931467330224136) (lf 14430150867) (lf 14430150867)) (lf 1112522164304265398)) (node (node (lf 1515671) (lf 1135017070347386952) (lf 1515671) (lf 1515671)) (node (lf 516139) (lf 819750794927980590) (lf 516139) (lf 516139)) (node (lf 1810525) (lf 90169483231246) (lf 1810525) (lf 1810525)) (lf 3522845)) (node (node (lf 8412526040113757855906) (lf 9297933718055750565916) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 581699) (lf 9298167919530025418806) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 8560181045397803286550) (lf 6778560549) (lf 6778560549)) (lf 3457359))) (node (node (node (lf 11208302727) (lf 819744752982736926) (lf 11208302727) (lf 11208302727)) (node (lf 26941189349415) (lf 819741998834958366) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912724082885) (lf 1044931880975925296) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040960177) (lf 127556637229126) (lf 16040960177) (lf 16040960177))) (node (node (lf 5435940877) (lf 1008913530592428078) (lf 5435940877) (lf 5435940877)) (node (lf 9002857885867424759972) (lf 1135030262674980960) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007206597) (lf 8707529812508821061644) (lf 134705007206597) (lf 134705007206597)) (lf 8389566573)) (node (node (lf 10478164998020038606868) (lf 138546787237955) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575917) (lf 9298077843139431333934) (lf 4362575917) (lf 4362575917)) (node (lf 16980353237) (lf 7305739393590442262542) (lf 16980353237) (lf 16980353237)) (lf 3260711)) (node (node (lf 8486322021408760414342) (lf 8264952078723155656732) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 117111478853765) (lf 9298113881832055013440) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449927751) (lf 107763145932836) (lf 7449927751) (lf 7449927751)) (lf 3318163))) (node (node (node (lf 900812293645844612) (lf 94569275613228) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 131403384938639) (lf 954849988058923038) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132620) (lf 15570526312) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443662515) (lf 135256305746036) (lf 16443662515) (lf 16443662515))) (node (node (lf 29139004465171) (lf 100060793167926) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802102669491) (lf 7379517379178834346028) (lf 135802102669491) (lf 135802102669491)) (node (lf 12618104422856248573974) (lf 96766418878476) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 1024065)) (node (node (lf 1302685) (lf 6346391615862070296604) (lf 1302685) (lf 1302685)) (node (lf 12684992669) (lf 7822284277342989189172) (lf 12684992669) (lf 12684992669)) (node (lf 14967038111) (lf 134149948997646) (lf 14967038111) (lf 14967038111)) (lf 3424567)) (node (node (lf 128104447385737) (lf 900805692616146972) (lf 128104447385737) (lf 128104447385737)) (node (lf 1035945575462789314) (lf 9298122895628379537484) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257865) (lf 127554489745446) (lf 15638257865) (lf 15638257865)) (lf 3342701))))) (node (node (node (node (node (lf 1138821) (lf 3252619) (lf 1138821) (lf 1138821)) (node (lf 8560118009301034123428) (lf 7896125283639350624284) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1646665) (lf 1135024762163740750) (lf 1646665) (lf 1646665)) (node (lf 1049465172316979368) (lf 7305739412282139934768) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13624254603) (lf 100066833752118) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715618958) (lf 9298113863140357341214) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535523106831) (lf 7674476113383164837896) (lf 44535523106831) (lf 44535523106831)) (lf 2007157)) (node (node (lf 99516339626131) (lf 900825483422752832) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802505322663) (lf 7527136367765052981292) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976533143) (lf 7305739392490930634764) (lf 122609976533143) (lf 122609976533143)) (lf 3219847)) (node (node (lf 15101075615) (lf 7526983236581629083676) (lf 15101075615) (lf 15101075615)) (node (lf 4362592311) (lf 918833285265195060) (lf 4362592311) (lf 4362592311)) (node (lf 15101305041) (lf 91269397528596) (lf 15101305041) (lf 15101305041)) (lf 3506491))) (node (node (node (lf 4630585349) (lf 774708756574732316) (lf 4630585349) (lf 4630585349)) (node (lf 24741897609229) (lf 963862689837924382) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614601) (lf 747682759824424974) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726093) (lf 129754184122416) (lf 15906726093) (lf 15906726093))) (node (node (lf 112711552835717) (lf 810742501865848876) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953460909) (lf 1135002774884286510) (lf 12953460909) (lf 12953460909)) (node (lf 6510223439) (lf 7674674271766769500168) (lf 6510223439) (lf 6510223439)) (lf 1103514964915290292)) (node (node (lf 12282224791) (lf 1135012670153392192) (lf 12282224791) (lf 12282224791)) (node (lf 12953526455) (lf 8265096202707324796972) (lf 12953526455) (lf 12953526455)) (node (lf 1827037) (lf 127552744914956) (lf 1827037) (lf 1827037)) (lf 3457297)) (node (node (lf 10773348923200854310916) (lf 1134999475544096796) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1581121) (lf 9298023804341949300790) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 7305658333195195957270) (lf 1990851) (lf 1990851)) (lf 3293511))) (node (node (node (lf 1006706695) (lf 963856087936163868) (lf 1006706695) (lf 1006706695)) (node (lf 103915460010125) (lf 7822203200455068467230) (lf 103915460010125) (lf 103915460010125)) (node (lf 1053954476615417994) (lf 11007123492) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1648378493627318318) (lf 8560226106682844512324) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 43433863667727) (lf 810743601377476654) (lf 43433863667727) (lf 43433863667727)) (node (lf 31339638464533) (lf 1135012670488936512) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309182611) (lf 135249057988616) (lf 16309182611) (lf 16309182611)) (lf 974905)) (node (node (lf 1269787) (lf 1008918477656555596) (lf 1269787) (lf 1269787)) (node (lf 1548467) (lf 864786791201767470) (lf 1548467) (lf 1548467)) (node (lf 6241820749) (lf 9002758783581515202574) (lf 6241820749) (lf 6241820749)) (lf 3490079)) (node (node (lf 30239724199943) (lf 7527055294175667142684) (lf 30239724199943) (lf 30239724199943)) (node (lf 1663171) (lf 9298059838636526469184) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 130851950936086) (lf 16443613413) (lf 16443613413)) (lf 3539285))) (node (node (node (lf 11208417415) (lf 918823944785068062) (lf 11208417415) (lf 11208417415)) (node (lf 61026049777679) (lf 864777995108745246) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323589) (lf 936856485035114564) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906709681) (lf 129756331606096) (lf 15906709681) (lf 15906709681))) (node (node (lf 5435924489) (lf 864790088998453300) (lf 5435924489) (lf 5435924489)) (node (lf 1499191) (lf 7527055302971760164908) (lf 1499191) (lf 1499191)) (node (lf 990909030104334484) (lf 6789140486433576091660) (lf 990909030104334484) (lf 990909030104334484)) (lf 139104597409980)) (node (node (lf 14832345229) (lf 1135023662652096579) (lf 14832345229) (lf 14832345229)) (node (lf 8389107765) (lf 8265096203806836424750) (lf 8389107765) (lf 8389107765)) (node (lf 9298167940976408625308) (lf 9002839848374808018958) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3457325)) (node (node (lf 128104447402149) (lf 819740899323330588) (lf 128104447402149) (lf 128104447402149)) (node (lf 7822338331541218279556) (lf 9298077857433082495048) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577798375) (lf 130852890460196) (lf 16577798375) (lf 16577798375)) (lf 3490145)))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (node (lf 8560118009301034107016) (lf 1134992876326469660) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57729796874311) (lf 85221681618958) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726091) (lf 9002839867066505691184) (lf 15906726091) (lf 15906726091))) (node (node (lf 1155085) (lf 109964250382408) (lf 1155085) (lf 1155085)) (node (lf 3288719405) (lf 783720904437121068) (lf 3288719405) (lf 3288719405)) (node (lf 100949364644900102929465414) (lf 7305550239107557474312) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7852433461)) (node (node (lf 12147925125) (lf 918841539252813888) (lf 12147925125) (lf 12147925125)) (node (lf 9076653869361651925142) (lf 8265006130714777223212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553951382) (lf 8707691942095406694412) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3350935)) (node (node (lf 123158188507292) (lf 8264852999531353325596) (lf 123158188507292) (lf 123158188507292)) (node (lf 4228309023) (lf 963869282075787316) (lf 4228309023) (lf 4228309023)) (node (lf 1892581) (lf 9002803822876323872788) (lf 1892581) (lf 1892581)) (lf 3440961))) (node (node (node (lf 4630814725) (lf 819744752848519196) (lf 4630814725) (lf 4630814725)) (node (lf 59926672416781) (lf 6641602572536254922782) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595131529) (lf 882790748645785614) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980484325) (lf 107764488110136) (lf 16980484325) (lf 16980484325))) (node (node (lf 918828891447050372) (lf 878307491996762156) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3691421747) (lf 98967321428020) (lf 3691421747) (lf 3691421747)) (node (lf 123709085556937) (lf 107761266884616) (lf 123709085556937) (lf 123709085556937)) (lf 7986667575)) (node (node (lf 14429905047) (lf 918844280247222339) (lf 14429905047) (lf 14429905047)) (node (lf 12416622761) (lf 6715425586424339398702) (lf 12416622761) (lf 12416622761)) (node (lf 1827027) (lf 9003074034455920082956) (lf 1827027) (lf 1827027)) (lf 3277079)) (node (node (lf 95119098552453) (lf 7084324429206577840156) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575601) (lf 918834384776822838) (lf 12953575601) (lf 12953575601)) (node (lf 7315726437) (lf 96767089967126) (lf 7315726437) (lf 7315726437)) (lf 3391821))) (node (node (node (lf 2617368583) (lf 1134996726765027356) (lf 2617368583) (lf 2617368583)) (node (lf 6936768500368374268044) (lf 7084360459103108497438) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388872717) (lf 11141341222) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958119) (lf 130855037943876) (lf 1958119) (lf 1958119))) (node (node (lf 86871016292486) (lf 878307492130979886) (lf 86871016292486) (lf 86871016292486)) (node (lf 93091568025198314593337364) (lf 1008918477992099916) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 7674485122781442850828) (lf 64327135043605) (lf 64327135043605)) (lf 7852597305)) (node (node (lf 1286299) (lf 1135019264605519939) (lf 1286299) (lf 1286299)) (node (lf 1564843) (lf 9298023799943902789678) (lf 1564843) (lf 1564843)) (node (lf 6241755165) (lf 7674638246268285353998) (lf 6241755165) (lf 6241755165)) (lf 3227941)) (node (node (lf 100617059377319) (lf 8264925057125391384604) (lf 100617059377319) (lf 100617059377319)) (node (lf 97926681079912863791333380) (lf 8265060184905422045248) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 8707610890496253411364) (lf 16443547813) (lf 16443547813)) (lf 3473751))) (node (node (node (lf 1122313) (lf 107212987547678) (lf 1122313) (lf 1122313)) (node (lf 91277957943850287122137102) (lf 9298023791147809767454) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306155323533) (lf 936857584546742342) (lf 130306155323533) (lf 130306155323533)) (node (lf 130857723297968) (lf 129757942218856) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 1225023080049508360) (lf 1008905283517022260) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 65424767508503) (lf 8264925065921484406828) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 6494001588452941152268) (lf 1761367) (lf 1761367)) (lf 16577847487)) (node (node (lf 10551960965571011592206) (lf 1008923977362178134) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953559221) (lf 7379517383576880857140) (lf 12953559221) (lf 12953559221)) (node (lf 6510338079) (lf 7674737325460087685134) (lf 6510338079) (lf 6510338079)) (lf 3506479)) (node (node (lf 101716168335497) (lf 7527136358968959959068) (lf 101716168335497) (lf 101716168335497)) (node (lf 1630279) (lf 9298167929425630068808) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 96768163708966) (lf 16040911047) (lf 16040911047)) (lf 3309923)))) (node (node (node (node (lf 1204363) (lf 3506557) (lf 1204363) (lf 1204363)) (node (lf 11745468587) (lf 9298122869240100470812) (lf 11745468587) (lf 11745468587)) (node (lf 44535120437257) (lf 936833943771676680) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071986469458493610) (lf 8560172052492199690288) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 5167620109) (lf 123156577386531) (lf 5167620109) (lf 5167620109)) (node (lf 97318524526761) (lf 94569274916908) (lf 97318524526761) (lf 97318524526761)) (node (lf 100949364644900102929432590) (lf 91268592222216) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 134706483601589)) (node (node (lf 117110136348821) (lf 954868685058244672) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737953558581) (lf 8265042159511796252716) (lf 35737953558581) (lf 35737953558581)) (node (lf 761939) (lf 8707745985290935238668) (lf 761939) (lf 761939)) (lf 3547567)) (node (node (lf 352291) (lf 810740302372831260) (lf 352291) (lf 352291)) (node (lf 12953575583) (lf 8265105214304626065460) (lf 12953575583) (lf 12953575583)) (node (lf 1876131) (lf 108861583835156) (lf 1876131) (lf 1876131)) (lf 3547567))) (node (node (node (lf 13221568645) (lf 900809546141335580) (lf 13221568645) (lf 13221568645)) (node (lf 90673421238059478307651596) (lf 774706002561171486) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1044945627757707400) (lf 10403037198) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16980484269) (lf 127555697705016) (lf 16980484269) (lf 16980484269))) (node (node (lf 1171471) (lf 918841537910636588) (lf 1171471) (lf 1171471)) (node (lf 12148170899) (lf 918834390816620598) (lf 12148170899) (lf 12148170899)) (node (lf 123159329734856) (lf 114358336749576) (lf 123159329734856) (lf 123159329734856)) (lf 16577781975)) (node (node (lf 1237141) (lf 1008916278633300040) (lf 1237141) (lf 1237141)) (node (lf 499755) (lf 7084369475098456277038) (lf 499755) (lf 499755)) (node (lf 1728667) (lf 7674521152677973508110) (lf 1728667) (lf 1728667)) (lf 3440925)) (node (node (lf 99517413499013) (lf 7822194192156302082076) (lf 99517413499013) (lf 99517413499013)) (node (lf 869299194305118384) (lf 1135007169977630774) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315693605) (lf 101165136543766) (lf 7315693605) (lf 7315693605)) (lf 3359055))) (node (node (node (lf 4765048839) (lf 783715955963707422) (lf 4765048839) (lf 4765048839)) (node (lf 8707709974640019669132) (lf 8264952079822667284510) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344237589254090412032012) (lf 891809493645049904) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911023) (lf 114362497499206) (lf 16040911023) (lf 16040911023))) (node (node (lf 783713206178758790) (lf 107214061289518) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702859493557) (lf 1008922876038611028) (lf 134702859493557) (lf 134702859493557)) (node (lf 102762974726246480931749908) (lf 9002650696090946486284) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1007731)) (node (node (lf 1286173) (lf 123151745400899) (lf 1286173) (lf 1286173)) (node (lf 855787295240175770) (lf 918829986730311726) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 16980386013) (lf 9002803819577788989454) (lf 16980386013) (lf 16980386013)) (lf 3162407)) (node (node (lf 100617059360903) (lf 7527082315773431414812) (lf 100617059360903) (lf 100617059360903)) (node (lf 125907840344261) (lf 1008911876090347584) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449944167) (lf 9002803831672416895012) (lf 7449944167) (lf 7449944167)) (lf 3440987))) (node (node (node (lf 11342520453) (lf 1008913529518686238) (lf 11342520453) (lf 11342520453)) (node (lf 131403519221903) (lf 7822338308443889827870) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898132676) (lf 13959913552) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 129757943038128) (lf 130857722298476) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 1543675923) (lf 1135014320561684532) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 8264952087519248678956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12617996332616565440534) (lf 8707610877302113878028) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 15973728446)) (node (node (lf 10671546511) (lf 1135030259721961539) (lf 10671546511) (lf 10671546511)) (node (lf 12685058221) (lf 9297978767246163886132) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 127552879132686) (lf 15101321431) (lf 15101321431)) (lf 3424565)) (node (node (lf 128104984289445) (lf 8265006121918684200988) (lf 128104984289445) (lf 128104984289445)) (node (lf 98531217821735768159698950) (lf 8265096220299510841420) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15503777959) (lf 107763280150566) (lf 15503777959) (lf 15503777959)) (lf 3178861)))) (node (node (node (node (lf 1597587) (lf 734173611149213724) (lf 1597587) (lf 1597587)) (node (lf 15772016811) (lf 819747501761806366) (lf 15772016811) (lf 15772016811)) (node (lf 114912455614661) (lf 936833944040112140) (lf 114912455614661) (lf 114912455614661)) (node (lf 13429788191944845590604) (lf 9002902917461288992816) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 112710479093899) (lf 138549740724348) (lf 112710479093899) (lf 112710479093899)) (node (lf 11879702697) (lf 864786797241565230) (lf 11879702697) (lf 11879702697)) (node (lf 53331750412365) (lf 7674638242969750470664) (lf 53331750412365) (lf 53331750412365)) (lf 134705544077493)) (node (node (lf 10256632915856606773254) (lf 1008911876090232867) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1405158271937331252) (lf 8265060173910305767468) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 778315) (lf 8707754992490189996044) (lf 778315) (lf 778315)) (lf 3293449)) (node (node (lf 1400995) (lf 918826693429919772) (lf 1400995) (lf 1400995)) (node (lf 1564855) (lf 864791189248278582) (lf 1564855) (lf 1564855)) (node (lf 1892515) (lf 134150351650836) (lf 1892515) (lf 1892515)) (lf 3162439))) (node (node (node (lf 11074183301) (lf 918841536836894748) (lf 11074183301) (lf 11074183301)) (node (lf 97318390243469) (lf 6715398556030482104350) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302231115) (lf 10403102742) (lf 5302231115) (lf 5302231115)) (node (lf 139104127393965) (lf 135252279214136) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3154370575) (lf 1008900880973979692) (lf 3154370575) (lf 3154370575)) (node (lf 8929043885775664726162) (lf 918839888374759488) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309199059) (lf 127552476479496) (lf 16309199059) (lf 16309199059)) (lf 974965)) (node (node (lf 1220745) (lf 112155421147203) (lf 1220745) (lf 1220745)) (node (lf 1007679) (lf 8264961095818015064110) (lf 1007679) (lf 1007679)) (node (lf 6510321749) (lf 9002749776382260445198) (lf 6510321749) (lf 6510321749)) (lf 3359007)) (node (node (lf 8412490009117514285188) (lf 6641611578635998052380) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 614467) (lf 7527172407557188288576) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 9076689879462610255894) (lf 15906709733) (lf 15906709733)) (lf 3539279))) (node (node (node (lf 13355786375) (lf 864780749256523806) (lf 13355786375) (lf 13355786375)) (node (lf 26941189316623) (lf 8264961087021922041886) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082829) (lf 1071953478740197424) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040927441) (lf 129755660517446) (lf 16040927441) (lf 16040927441))) (node (node (lf 3288457225) (lf 1135002774548742190) (lf 3288457225) (lf 3288457225)) (node (lf 9002857885867424759956) (lf 6641611587432091074604) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330671253) (lf 6493929530858903093260) (lf 121510330671253) (lf 121510330671253)) (lf 114852565098911132447113276)) (node (node (lf 10478164998020038606860) (lf 138551552344142) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575901) (lf 954858784151945262) (lf 4362575901) (lf 4362575901)) (node (lf 14832803997) (lf 7674674275065304383502) (lf 14832803997) (lf 14832803997)) (lf 3309863)) (node (node (lf 8486322024707295297670) (lf 9297969746852769595420) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907571875973) (lf 8265105220901695832128) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449927719) (lf 108862657576996) (lf 7449927719) (lf 7449927719)) (lf 3375457))) (node (node (node (lf 1138699) (lf 107213927809068) (lf 1138699) (lf 1138699)) (node (lf 7010555477762724118670) (lf 963857187447881758) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854107422429315212) (lf 15838961772) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16577880275)) (node (node (lf 29139004465157) (lf 1008906383028650038) (lf 29139004465157) (lf 29139004465157)) (node (lf 135802505339063) (lf 7527091331768779194412) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038389123694614) (lf 8560081960708442816524) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 8389402689)) (node (node (lf 12953313437) (lf 6420178592157042720796) (lf 12953313437) (lf 12953313437)) (node (lf 16980091053) (lf 7896071253637961613364) (lf 16980091053) (lf 16980091053)) (node (lf 1826975) (lf 135249460641806) (lf 1826975) (lf 1826975)) (lf 3211577)) (node (node (lf 128105521225897) (lf 8265042150715703230492) (lf 128105521225897) (lf 128105521225897)) (node (lf 963880284776317062) (lf 9298167931624653324364) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257833) (lf 129753513033766) (lf 15638257833) (lf 15638257833)) (lf 3244399))))) (node (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (node (lf 8560081976655523119240) (lf 8265060165114212745244) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 44535120453701) (lf 1135030259721961550) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925227) (lf 7674674293757002055728) (lf 1925227) (lf 1925227))) (node (node (lf 11476787339) (lf 105564391891008) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 8265105202209998159902) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028197556295) (lf 76974940848136) (lf 61028197556295) (lf 61028197556295)) (lf 7852679253)) (node (node (lf 117110136283283) (lf 900827140743299136) (lf 117110136283283) (lf 117110136283283)) (node (lf 135801968320663) (lf 864785691690139692) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 7674674273965792755724) (lf 135804116066455) (lf 135804116066455)) (lf 3260675)) (node (node (lf 1581213) (lf 711654508266242076) (lf 1581213) (lf 1581213)) (node (lf 4362592303) (lf 7896125296833490157620) (lf 4362592303) (lf 4362592303)) (node (lf 123709958095056) (lf 6789194534027151147028) (lf 123709958095056) (lf 123709958095056)) (lf 3350935))) (node (node (node (lf 2483134469) (lf 878296495806578716) (lf 2483134469) (lf 2483134469)) (node (lf 59926403964965) (lf 1008898686111711262) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595147913) (lf 792718756098211854) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726061) (lf 130853695766576) (lf 15906726061) (lf 15906726061))) (node (node (lf 112711552966797) (lf 819749701120606252) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953460905) (lf 819754099502661684) (lf 12953460905) (lf 12953460905)) (node (lf 5436448841) (lf 101164197019656) (lf 5436448841) (lf 5436448841)) (lf 9298262528114529304756)) (node (node (lf 14429708439) (lf 1135012667535679552) (lf 14429708439) (lf 14429708439)) (node (lf 12416639145) (lf 8265105209906579554348) (lf 12416639145) (lf 12416639145)) (node (lf 1810643) (lf 129751768203276) (lf 1810643) (lf 1810643)) (lf 3490065)) (node (node (lf 10773348927598900822020) (lf 6420241642551826022428) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362543153) (lf 7527172402059630149686) (lf 4362543153) (lf 4362543153)) (node (lf 1990819) (lf 91269531746326) (lf 1990819) (lf 1990819)) (lf 3342663))) (node (node (node (lf 1543577607) (lf 1008895937198424092) (lf 1543577607) (lf 1543577607)) (node (lf 130304812884133) (lf 7895990176750040891422) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679437) (lf 1071946881670430756) (lf 1679437) (lf 1679437)) (node (lf 13503516619794991923246) (lf 8707800059272789360708) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 96217938911371) (lf 819750794189783086) (lf 96217938911371) (lf 96217938911371)) (node (lf 64325255864357) (lf 109962437705800) (lf 64325255864357) (lf 64325255864357)) (node (lf 8929188018558074372242) (lf 8707908112678497615880) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 7986815033)) (node (node (lf 237595) (lf 1008918473160097859) (lf 237595) (lf 237595)) (node (lf 1548459) (lf 7822284274044454305838) (lf 1548459) (lf 1548459)) (node (lf 8389369941) (lf 6789194530728616263694) (lf 8389369941) (lf 8389369941)) (lf 3522847)) (node (node (lf 10847144907794593103878) (lf 783712102304301084) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1728707) (lf 918839882334961728) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 134150485868566) (lf 15906676933) (lf 15906676933)) (lf 3359063))) (node (node (node (lf 13355901063) (lf 918821190502998046) (lf 13355901063) (lf 13355901063)) (node (lf 91276186993368266130636814) (lf 7822284265248361283614) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912724033677) (lf 13153894427) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906513073) (lf 130855843250256) (lf 15906513073) (lf 15906513073))) (node (node (lf 5436219405) (lf 900818892459933748) (lf 5436219405) (lf 5436219405)) (node (lf 31339772796967) (lf 783720898397323308) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269653364884) (lf 90169349013516) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 139104597278908)) (node (node (lf 8117414155484147122316) (lf 1135023667417153620) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094009373) (lf 8265105211006091182126) (lf 4094009373) (lf 4094009373)) (node (lf 1826911) (lf 9076626824669780443150) (lf 1826911) (lf 1826911)) (lf 3506477)) (node (node (lf 101716705222823) (lf 8264961085922410414108) (lf 101716705222823) (lf 101716705222823)) (node (lf 8412634141899923931268) (lf 1008916274136858696) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257863) (lf 134151425392676) (lf 15638257863) (lf 15638257863)) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 8265096193911231774748) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 96767426125872) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726059) (lf 9076626843361478115376) (lf 15906726059) (lf 15906726059))) (node (node (lf 1946263563) (lf 112161461657676) (lf 1946263563) (lf 1946263563)) (node (lf 4362477615) (lf 810742502201393196) (lf 4362477615) (lf 4362477615)) (node (lf 100948774286038799349235726) (lf 7674485120582419595272) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 68727329169461)) (node (node (lf 14295408773) (lf 105564055650368) (lf 14295408773) (lf 14295408773)) (node (lf 9076626847213796245654) (lf 9298023798844391161900) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108003719927611542) (lf 9002839847275296391180) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3449251)) (node (node (lf 1335331) (lf 9297870667660967264284) (lf 1335331) (lf 1335331)) (node (lf 4228243487) (lf 1008905279020580916) (lf 4228243487) (lf 4228243487)) (node (lf 1925349) (lf 7674674278363839266836) (lf 1925349) (lf 1925349)) (lf 3473729))) (node (node (node (lf 9463472261) (lf 864780749122306076) (lf 9463472261) (lf 9463472261)) (node (lf 59926403915789) (lf 6715389548831227346974) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035209) (lf 891797947900542990) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676941) (lf 108863999754296) (lf 15906676941) (lf 15906676941))) (node (node (lf 918828892453707914) (lf 900814488306286627) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3691405331) (lf 1008905283852566580) (lf 3691405331) (lf 3691405331)) (node (lf 14027432137) (lf 8707745983091911983112) (lf 14027432137) (lf 14027432137)) (lf 16577880279)) (node (node (lf 118208171532435) (lf 918844288233209928) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953526441) (lf 7084360467899201519662) (lf 12953526441) (lf 12953526441)) (node (lf 1827019) (lf 81373390077966) (lf 1827019) (lf 1827019)) (lf 3293463)) (node (node (lf 125905692598437) (lf 7379472334386467536924) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953559225) (lf 8265060179407863906358) (lf 12953559225) (lf 12953559225)) (node (lf 7047258181) (lf 8707655918795945803798) (lf 7047258181) (lf 7047258181)) (lf 3457357))) (node (node (node (lf 4764852231) (lf 1134992876326379548) (lf 4764852231) (lf 4764852231)) (node (lf 8707709976289488486564) (lf 7527082316872943042590) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59929625501773) (lf 828759092217905179) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040911023) (lf 134153572876356) (lf 16040911023) (lf 16040911023))) (node (node (lf 95667109314694) (lf 900827139535339566) (lf 95667109314694) (lf 95667109314694)) (node (lf 101716973740197) (lf 1135019267558703180) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308438262509879364) (lf 78074720927756) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 860217)) (node (node (lf 1302683) (lf 116553870327875) (lf 1302683) (lf 1302683)) (node (lf 1564827) (lf 7527172397661583638574) (lf 1564827) (lf 1564827)) (node (lf 8389369885) (lf 96766553096206) (lf 8389369885) (lf 8389369885)) (lf 3260709)) (node (node (lf 127005338443943) (lf 9297942725255005323292) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926681115941660810297348) (lf 9298077853035035983936) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 6789194542823244169252) (lf 15369543845) (lf 15369543845)) (lf 3539287))) (node (node (node (lf 1188989884648439812) (lf 954849988058832926) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 97318524477583) (lf 7527172388865490616350) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306960629957) (lf 13288824902) (lf 130306960629957) (lf 130306960629957)) (node (lf 1071986469257216176) (lf 130857453863016) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 1225023082331226124) (lf 1008905279020490804) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 30239992635415) (lf 9297942734051098345516) (lf 30239992635415) (lf 30239992635415)) (node (lf 47834326425623) (lf 7305658327697637818380) (lf 47834326425623) (lf 47834326425623)) (lf 16510730462)) (node (node (lf 10551960982613777399830) (lf 1135024764781297750) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559213) (lf 7527091336166825705524) (lf 12953559213) (lf 12953559213)) (node (lf 6376054863) (lf 108861181181966) (lf 6376054863) (lf 6376054863)) (lf 3522863)) (node (node (lf 128105521160359) (lf 864776895597117468) (lf 128105521160359) (lf 128105521160359)) (node (lf 47834058006599) (lf 963882476215320652) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911015) (lf 8707655927592038826022) (lf 16040911015) (lf 16040911015)) (lf 3178857)))) (node (node (node (node (lf 1335435) (lf 3539325) (lf 1335435) (lf 1335435)) (node (lf 11611234443) (lf 9298167905236374257692) (lf 11611234443) (lf 11611234443)) (node (lf 57729259970569) (lf 10402988040) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 108863462883376) (lf 1941613) (lf 1941613))) (node (node (lf 5167751181) (lf 123156577935456) (lf 5167751181) (lf 5167751181)) (node (lf 106114751783085) (lf 1008900885806055468) (lf 106114751783085) (lf 106114751783085)) (node (lf 100949364644899552838074382) (lf 6789194527430081380360) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 139104664461525)) (node (node (lf 7822230220957683957892) (lf 954868679756505152) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3825655861) (lf 918828887218683948) (lf 3825655861) (lf 3825655861)) (node (lf 761931) (lf 7674737324360576057356) (lf 761931) (lf 761931)) (lf 3383707)) (node (node (lf 417827) (lf 819747501627588636) (lf 417827) (lf 417827)) (node (lf 1581247) (lf 9298167918430513791028) (lf 1581247) (lf 1581247)) (node (lf 1925351) (lf 9002947938064399990804) (lf 1925351) (lf 1925351)) (lf 3195205))) (node (node (node (lf 10000375941) (lf 900805692213452828) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292621) (lf 8264916051025648255006) (lf 97318390292621) (lf 97318390292621)) (node (lf 1044949476249747592) (lf 1044920335231418382) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906480301) (lf 129754720993336) (lf 15906480301) (lf 15906480301))) (node (node (lf 2080497675) (lf 94568939372588) (lf 2080497675) (lf 2080497675)) (node (lf 16308936883) (lf 100066833055798) (lf 16308936883) (lf 16308936883)) (node (lf 1728595) (lf 8560226073697495678984) (lf 1728595) (lf 1728595)) (lf 16577781943)) (node (node (lf 10134659209) (lf 1008916280780783688) (lf 10134659209) (lf 10134659209)) (node (lf 1007677) (lf 7379517380278345973806) (lf 1007677) (lf 1007677)) (node (lf 1663131) (lf 82472901722126) (lf 1663131) (lf 1663131)) (lf 3473693)) (node (node (lf 125906229502117) (lf 7895981168451274506268) (lf 125906229502117) (lf 125906229502117)) (node (lf 1597507) (lf 8265096208204882935862) (lf 1597507) (lf 1597507)) (node (lf 7852564549) (lf 107762206408726) (lf 7852564549) (lf 7852564549)) (lf 3408207))) (node (node (node (lf 9597689991) (lf 783713201077731358) (lf 9597689991) (lf 9597689991)) (node (lf 8707709976289488437388) (lf 9297969747952281223198) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114947084) (lf 936845489918836784) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960233) (lf 8560226107782356140102) (lf 16040960233) (lf 16040960233))) (node (node (lf 1006739465) (lf 1008901984982138926) (lf 1006739465) (lf 1006739465)) (node (lf 134702322458773) (lf 1008923975550238806) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470319301) (lf 6493920523659648335884) (lf 134704470319301) (lf 134704470319301)) (lf 1007723)) (node (node (lf 10478020865789331144716) (lf 123158389325902) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548349) (lf 7822338317239982850094) (lf 1548349) (lf 1548349)) (node (lf 15101304989) (lf 9076590795872761413646) (lf 15101304989) (lf 15101304989)) (lf 3211559)) (node (node (lf 8486322024707362447522) (lf 810733700068573212) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 112713432342661) (lf 1135012667535769664) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274567) (lf 101166076067876) (lf 7047274567) (lf 7047274567)) (lf 3473755))) (node (node (node (lf 13490004101) (lf 1134996726899245086) (lf 13490004101) (lf 13490004101)) (node (lf 96218744414351) (lf 8265060166213724373022) (lf 96218744414351) (lf 96218744414351)) (node (lf 8117504253868195217548) (lf 1044949473161969744) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577896691) (lf 134156257230956) (lf 16577896691) (lf 16577896691))) (node (node (lf 7748434236364146507923) (lf 864791194952532022) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730988573316399126) (lf 9297969755648862617644) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12618104422856248672278) (lf 6789194529629104635916) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 135255903944894)) (node (node (lf 14966579343) (lf 1135030264486920288) (lf 14966579343) (lf 14966579343)) (node (lf 12685058205) (lf 7527136372163099492404) (lf 12685058205) (lf 12685058205)) (node (lf 1843423) (lf 129751902421006) (lf 1843423) (lf 1843423)) (lf 3522869)) (node (node (lf 101716168319113) (lf 9298023790048298139676) (lf 101716168319113) (lf 101716168319113)) (node (lf 127008023060679) (lf 9298113888429124780108) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 108862791794726) (lf 1908841) (lf 1908841)) (lf 3195245)))) (node (node (node (node (lf 7158066364012550996100) (lf 711654507528044572) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15771984011) (lf 864783498035593246) (lf 15771984011) (lf 15771984011)) (node (lf 128106595147973) (lf 10403020812) (lf 128106595147973) (lf 128106595147973)) (node (lf 13429788191944845590572) (lf 114361021104176) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 112711552835723) (lf 138551552704636) (lf 112711552835723) (lf 112711552835723)) (node (lf 12953460911) (lf 918829992770109486) (lf 12953460911) (lf 12953460911)) (node (lf 5436465229) (lf 96766150443016) (lf 5436465229) (lf 5436465229)) (lf 1135041812513980628)) (node (node (lf 10256777044238822162438) (lf 1008911880586788928) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 106115288719541) (lf 9298077842039919706156) (lf 106115288719541) (lf 106115288719541)) (node (lf 1007711) (lf 9002902897670079692812) (lf 1007711) (lf 1007711)) (lf 3358987)) (node (node (lf 1466531) (lf 92369446354972) (lf 1466531) (lf 1466531)) (node (lf 12819226783) (lf 7822284278442500816950) (lf 12819226783) (lf 12819226783)) (node (lf 1990891) (lf 90170020102166) (lf 1990891) (lf 1990891)) (lf 3211591))) (node (node (node (lf 13221666949) (lf 89620667285532) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577765) (lf 7084333437505344225310) (lf 130304007577765) (lf 130304007577765)) (node (lf 15772262603) (lf 792723704772952100) (lf 15772262603) (lf 15772262603)) (node (lf 9298226494919463764140) (lf 7674737355146901635140) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5301854223) (lf 1008913530458210348) (lf 5301854223) (lf 5301854223)) (node (lf 1482805) (lf 105564391194688) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 129751499767816) (lf 14295916691) (lf 14295916691)) (lf 7986913385)) (node (node (lf 1515669) (lf 112163272900684) (lf 1515669) (lf 1515669)) (node (lf 417835) (lf 9297978763947629002798) (lf 417835) (lf 417835)) (node (lf 6510321741) (lf 6494001589552452780046) (lf 6510321741) (lf 6510321741)) (lf 3408159)) (node (node (lf 8412526037914533249156) (lf 6715398554930970476572) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 680003) (lf 900825483825446976) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 114359276273686) (lf 16443580645) (lf 16443580645)) (lf 3375445))) (node (node (node (lf 10134610055) (lf 864777994370547742) (lf 10134610055) (lf 10134610055)) (node (lf 61026184060967) (lf 9297978755151535980574) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886871749) (lf 891813889544077368) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040927409) (lf 130855172161606) (lf 16040927409) (lf 16040927409))) (node (node (lf 5435940873) (lf 1135002771931029550) (lf 5435940873) (lf 5435940873)) (node (lf 9002839869819446395028) (lf 6715398563727063498796) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134705007206549) (lf 7674521151578461880332) (lf 134705007206549) (lf 134705007206549)) (lf 139104664527037)) (node (node (lf 85837127663780156267462668) (lf 1008922871206674499) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389140541) (lf 963865983540903982) (lf 8389140541) (lf 8389140541)) (node (lf 16980353229) (lf 101164599672846) (lf 16980353229) (lf 16980353229)) (lf 3326247)) (node (node (lf 97318121824421) (lf 7084369465202851627036) (lf 97318121824421) (lf 97318121824421)) (node (lf 125908377247941) (lf 9298122889031309770816) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986798631) (lf 114360215797796) (lf 7986798631) (lf 7986798631)) (lf 3408225))) (node (node (node (lf 80396297311661228071944203) (lf 95668787241006) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 8781505959783715651750) (lf 1008893184392675358) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898083468) (lf 5239505895649074839560) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16577880243)) (node (node (lf 46732801187861) (lf 1008906378532118582) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669479) (lf 8264961094718503436332) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 8707655913298387664908) (lf 135804116164807) (lf 135804116164807)) (lf 794689)) (node (node (lf 15100797085) (lf 6641539521041959993372) (lf 15100797085) (lf 15100797085)) (node (lf 16980091037) (lf 8265006135112823734324) (lf 16980091037) (lf 16980091037)) (node (lf 1843297) (lf 82473304375316) (lf 1843297) (lf 1843297)) (lf 3277113)) (node (node (lf 128104984289417) (lf 9298059818845317169180) (lf 128104984289417) (lf 128104984289417)) (node (lf 1035937878814244998) (lf 1008922871206674510) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638241481) (lf 130853024677926) (lf 15638241481) (lf 15638241481)) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p27955 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e8e2f3841f1f4317043024237806e0584041823701510bfe17f81da9f3f1ccc39f45df8326177c17881c89f3b064c2f081c89f3720443ef85809f3309740e34f978fb61d727cac52f08e93e4e23980ac9f231e743f74f8f84be071a288c59f0d3d143e287852d0a213bb60348eec9f1b12ec2864f8b8cee172c2d54f899f12047a749c3c11d253e2639687a28e3b01bc188c7db0e390c3e187834b06213e1e0178f5e9e6706447994f858d3e0adc35143fb87860fea3ffc19301ea0ba40e4811f0eb61cb63ff872c85c7018c1ff42df85c60d1416f4ed180d23b427c1c1270af614327c0c10b0aba139a7bfc5251efb0e7437946a9817e030450c46a38d5216443514f7b86861bd2409c8130ecb200c3b24f798d161a345ed4f77842209aa7bac5cf03813dce18383010409136626c85389ee302040544f6f8cee1a8217ec6770b961a8217dc2fd05f60d527b6c3c10b9e07040828115003e02741f54f6b87320c227b4c5a7003d3d9e7b38d5e9ec73d8c7314f679aea1b346bd4f658d9e35d20d2c191004e08bc0d24f639cd21b347184f618102032a7afc08101593d7633b86a49eb7066c0eec5f303b93d660678217010209527abc3c10aa2154c1f5477b90121dea7aac24f04ae085c0554f53810202aa7a8c153029a02aa7a7c4bd0d053d3604080cc9e97067410b801e9e9300442d54f478bc20fc61dd83f09e8b39ec3668e3c9e870eec02a83f29e830acc1aa46c18d8238d279fc19b0bde16aa79ec3490a711dce40287729e7717e40e38e2b8fd61fba3b8c80b0ee1201e0078e2a8f8720243e141a983223b2c0d4470f8e1e201a1e6c3b907991e76405879c9e7306440d24f37877216bc20983cc9e6b19e429c4f33858a16c401481a69e63085404380ca9e5f1a6c3734f2d887a14fc22a4f2b824e15ec0bc40b38afa0e8c37a40af815e00140594f29895203ba793c55907a611da792c5790d721bca790c6f105fe0a1278fc149071e03140b84f1d8d2e1a442d54ef38aee36f61cb86f489ef13dc6ddc7cb0e8136ce2af86e89b571b9c37486770b8a16aa6d2c29f0cd934ce01f83e48e0b0054007857b01991c0e00087050e05100e308844484df019c1e185070be2100a0f5c3a10ded079e2e083e281a716c40d2404381a6011c779804b008601246d280e31b560114699826f03d636ec6de81e70d9e36ca6dec1eb1b76066c0ec85f30d8636f2786c39d0de13bce0248ef301a63c72779c5f50336034c02380431de63c340f581d903ce37043678db49e1b3bcc0698047008a09bc69b4ef381a6038c0238dac89b7135c26d853884e715fc0c640d384e601240258df704e6034c78641eb833617a40f581d881a7010c0ba80d304e63bca069c26f01a509de0438277019538ae00a80cc84e738ac072804904e637e2785c2bb06a93b9e2ac847a84e738ac02480451a863c7c09d8e2b078601240218f0b1e0e09cc13a8ee7080617c46f98dfb0d8e380a78fce2b01c601246f64e2b9c5617d478f477d8e961df2715cf211c56039402280431db209bc6b84f2386f20df40e04f219c56038c0728e1e9e3f0f0c021812d080538ae2fa83c3008638ac2014d7d9e4235f2715ce2b0bea010c78f812d1db13c866ba86c71abd3c7e096819b00860a740ed477f8ffe1dfa715c0430bea0f0c201850700863c1c0718e2a9e3b011c6d34f1b87820664020801e9e3312ec29c4ef381c63bca78bc5c708de0faa78acc390a713c4e3a587f09e2310747814f0f8b9e01041f347998fb61e623a5c80d0e953c3602580451add3c2e0ba80d09e1319dc35d4f0788461d4e2f38f028e1b1c343a9408b82a6022a782c089019938ae09d8e231c121b1c71543fd87860ff2781c3c307fd3bb61e18eec9e030a7c7724eff9d82309a77ec1ad003d3bee2a7854316553be62b6857316413b961c983b48e7b3b9439e4ef7891e3bd638887429de7012c70b4ef18af21bd2777c1dd0bde17cc37b4eed8bea0ffa775c19b03b93ba61b782a11dbd3b9e28385790ded1ed63da8ee590321f72087c103021e007a771c21505051c5e3da87170fba1602770c55909c93b7e19783b49dbb0f0c2014edb878617d42014ed9833617d40ee4ed790321ed23fcc8050ff13b5633b869e8eef18cc31b8b2a8e2b1c543bb4ed38aaa0de43744797901a1e5a768c5f503b53b3e3ee87c790321f1a3ddc7330fbd1c4638887ba8ec720443b147cb8e1e1f2a766c29b07693b2e3cc87db0ea13b262af847c9d8f0dbc75c4ec58eea202439a4ec38f2e20343f84ec1829e054c0664e858b163a143fa4ebf842a09fa75ec351050d3aee0ce819f06a93ae610a82529d6f110429c4eb5868e09fa759c05700f600140664eb1870a3a5a757c0b51d5b1c4439280ee9d571e2c399c8110e651c9e3c880ef0e271c4c3934ea983560dd41264ea7878a0f1c29c4ea58972134a751c3690a9e3a02750c2cf1d393a7e1598e9d842a0dd41aa4e9b828e153c0ad4e99870e0e1459b4e97855a0bd274ac32d0d413a4e2e583e89d231d243f5c80b0ea90346068800d01a51e4e38a87928edf1c543b747018e021fac2c5476b90061daa3b4c8190ed13a3e25d84e6901f20444074e8d80ae0332745c7891d13206439e47458fce1d12743c375049d3a1640587ea9d071c4c39c4e81828e024c0ae8e7f81de39f639988110e45) (q (ReplayFast.packedGroup 6 0xc327fbc17500be3d32211c42305c53fd62fa81d89f233e441f84ec3879a3b0c2fc4027804e08a479c4ff380560b140d34ff18b9a06fa7f7c2b307320c3276dc5250a193ac62c68f029d030dd475c4de9824603da6c1c74b0fe217e2408c5e90b861f960ed81d9037e3a7c0de47a3869a094a3d0c035085601ea3afc5cf03790ffe02e83fe88ff0ecc154447988f214a423f45898bc2015412f84831d61121613d85ef1dd509c613d8e808397175c3f887ef0f2e1e7479b849f07e1047607a811c818734ec061848503e2016c2f481db05ca076412c8811085a377c09e813901c21d7c0e5864104e1072e202804f1bb60eec6f28d831b3e3edc01580f50f3e1e843d187fd0e5a1f9408e858903951d7e2fb875e988b1cec0ae4485828212123d3c60f0f4d191e38f87de890b12146228dde8c0f0acc16c44858186016c0f48edb07da0a246ef84850336204420284311bc2375c13885d71f6e1e843fe86c70d9a37a46f385f303b21f5c12c86070c8d3fb62f981d89fd70aec7a74fcd843a16aa76dc0c300b63b6c6ee42719ba209c46f244e189c20faa309c6130f4f020c110475f9bba109c6f040c39a76030c6e541cb816e1c0a061c8111fd610b421384051bbe37746ed83bb0bc23f343cf87a30f4e1cb43af804d0326050409c813d1bae367c6c182e901ea00ac0e580c30e053fae0a08dd70d9e37827f4c39d06a93f9e2aa86e29fcb17b476e4fb180a23ec27f1c55109c93f762a984749f9300d4790c5c107cd3b462f28604902334ec408805b1f9200bc6ef807b03d231160708dd0902305047e98811027234ec6ef8dd71b3e31142428ddc988b372c1748f211bb920466ef88111a763f240178ddf027a3f4c76885c107d20f9c2ac84ab094603846e881ff188a139c296858715a131166ef8fd31da203846e881ff094612ac6228ad103062882622cddf1fa63f240178ed10b820f9c1f4855908c2135c622813902823f8425184ab1b3e02f42bb8c0316c2046c32883a117663f741434fe183e2016c03d4fdf8a5a161a7eec35106113f6e272853308ed204640c805d1022376c2098de09fb317843ff4fd78e8e148a7eac4e11d253f4e02e83fc9f933f2469d4fd18afa05e27e7c5770b0d3f266ef80db19cd311662285389f7711040454faf8e121d727c5c0e101b6338a7b6cf2d0b5e00ac3f88797079d3d1e2eb83f09e7701347dd4f2d8b5e17e2790cf471f2e3e72758ceb11e8d3bbe2e383e69da337742068de09d631e9c3af81c684e309c4740c5ef03b120666ee84071bb510062fa84009023179c200480983323db2401c39d1e411fb61b38e808fcf176479d47e58bb63eba3edc19b1ddd1f661e08fc88faf0f047c547d580aa3b42360c6bf0d81034e0c880d28fa71274796415b828e056a0b5c14902d505c60a481708dbb1b4c36e41a38322068a0d3c191034d05760a3815c82bf051c0af4157828e055a0acc14702b10f461dc83d08f2b0c547584173829205ca0b7c14902dd05b60a4816c8397064c0e543f387760fca0e3c193038d0fd61dd83f48e8f1e543a3473b8f2a1cea394c7950e511ec63f387e48f0f1f9c3d8470b8f0e1c2a384c7db0e111e963ed87a48e5f1f6c39747af90061eba3d4c8030f511c9640187248eeb20243ba471f90221c7a383c8110e0d1eb640887ac8f0720643c1407f903201fa3bcc8190ef1162e3f6858a8a471f6429147d18faa148a3c2c7d70a451e0e3e885228e3f1f4c29143418f0a0d02383c783068101fe38f807e80031c1c00047098e120002385c70b00013f362f08055090a0fc27e5c5ed07f53ede0278fb69f3b01547ce42e387860b8a7bac1991ee906962da81a49e8f01547a34f7b8aee3dea795c14f1e55100e1e284029e3f15cc78f4d33878234ca791c1991e453c5e1e08f1683cf0f040f3427780c209da07bc15101ed08860ce822083b3066c0ec41d78336075a222c3c50889059e0a68166838306640e041bf833206fa0ddc199037506f60cc81bc87cb0f041f243eb87820faa200c3c308010af60cf82bc898f0f1c2634179829e05e21f3c3c107cd0f8e1e083e29e4b0e747924ed980d23b62787c3c11e1d3f2623383e684af07a403d425184a20d1c12b4fc788423c0a061c0c302393f1602e8f029f8701747e0c5ed1e053eae2e38faa9d3f0e6474f47398e720d043f387848ebf1e1c3af4f3b8326097c79d4e2b9c5617e27c8cf910bf10bfe0cd82fe8f8320443e04fbf804a01ba7dec1690319137675583a889b3137426c43cf87720f3a0e4c19303913ec60c985d91f610c1e1bc835483bb01940cd830703b93e3e0c98f8e9f7717647cc4fb980c63b727d4c5af0baa17e27cdc4d11f361f0217fc5f305fd20362d685f88a07140c7d447ff80a21ffa402c4dd02851fde40687f68ffb20143fe4621845a16cc22986209003191c3af878710011e0640c878106813e660c98f989f6f176c24583f09f6b0de416c4ed185d23e721ffc3c30bce109c1ff44eb83363b42274c4e90a4e13aa1f4c3c107d11dc6017807a8eab1dc43aa4fb38bd207c4405c42d1f411cae405872a9f630ba40e44fab878200ec7d54faf8916191a310c6090c413eb607a811e9f2f3e5c3d2471b8e3601ba7d5c47307cd11c623884610a713ea627f85389f4f05dc0664fa58cf60d52181c303060a0d520edc19b03b5) (ReplayFast.packedGroup 6 0x72e61d80dd184105160368353069e3b041418c1d1db20c9c10640d58a6e14c429585352191034e0a78f4c808b011400180e901be3bfa022c045218a034c63e814d02a603a405483cf1d960fc2069cf51218901168628c7d01d20f32012d0c5090e05140228021004a03a487a8c7c808b31f40a68153008a03a405590e70152034c11182490f36072c6ef40d3888e311c879404598fa000c0698799088e01143cb8c4701d243ca069c0390006088c022874b01a6037486040458e36054c0a7804b0092011406a4799829a02ba0a2c14518a90fc6223846d08e6315c79b8c52879f31f4111824901a630fa1e6c14d02a643c20a2c04b18fa05340a990f118fa05340a981450156439c054844708e6315c111824918a63cdc61f879b03971c3406941458bae303c0468145029a00ec01c90b718a630fc0e580af0446034c3a487510f3a1e641f883f3079a10f42b7849f079d072e01d8c530bae31f42368c5703963cb2243d0c518fa303462a8c5d009612240108486891305340a9906d0155121e2eb8c0f011a31f40a2814d007600e485b8c53187e120c62b846d015e088c06987490ea21e743cc83f107e6122424383ce981b31f429b85310a5614d406e80e91886303478a8c791f6e439a606c5d718fa053460690f31ea202bc010803b0072088c62085b1215530362eb804b011a05140a780251f5216bc3f887ef0f2e1e741e683f107e6111c24484871ea20f3c0018f4d1819310e63e814d18e631b423690e721c202bc010803918c6088c6218fa91e26034a87acf5121e711b42398c64a1e30084012802318a630fc239824901613ede0018ec0988f16bc1e64c2398463edc62350ef8cb231f2876c65918ad43a601c90e8a1d700f411f50e98b9209240de50e788da3d42836c637015108fe11f906ca1cb20a404988a0a1c73a4479c50e18076119c7a850df86a60d240a68153015602bc01c824ea1bb05440a9819b00d2007a86dc02f015509d613a80d0a1b314dc0a6852b02a602bc054803b08e94356298834f0de93fd686a8667218930760348ff4982b1e2c1d44c138eca1e3a608cc131822035c06d8c149823304406f8c1c9827304c60c80e51861435e0a6814f031943560a685310a56053c2c3818ca1a70cac1da50c5983e431462c80e3182d431662c90cf00ae431460f50d1948e030453e50cf983e316406c8ec1186943366348c7b081231ba85ac5c7006a10ac85a50b186a60d3c85850cb865a080a864cec11e2942c613f90b0a18f31a42058c6ea18b036461a50c3882e31a2860cec1184542fe2cf863ea17b012c1f950bb8c163cfa85cc3c1078610d285bc5af0b62314c0208c3e9ed305440a985a51ed142d623283e6a16721ec0498820989326bc04a8b1081ab30bc06a8c489f5b054c0a780d584f60352023c0471f5942c60a9814f01a942be37c88ba883f108420f8206a15b025445950ab9b06034a797c55b06f23cba854c5f500d21f92853c09902b942960e683270415428e088832d02854286312862f0b5540b624e853f013205748169098a13f171c2e284e28f1b1dec3c6509d8c2214e21ebc19d033609f2099c4af07ae10e2097c12f0266007a84dc4bb09c9426629f905ea12f18b431185aaa12b1a4c34c85aaa12716642c686a4a12318cc23e47e98a863912394c7290fd1423e05181669caf14cc297850c9c8b0d9c049815c996f391465b840b1cad42363068444a1170dfc37350618ac64182844c10905bd0a161ad828b21110a06142834d050142261088234a10f0de430b86e8a10b12e43c150838ca241fa838c6b920e12db618d831916d9420608584e4a0ff0e8437a507d8f5e1d0a83dc2ad02e541e62e681bca0ef130c07b507586e61ba2839c5270a1941c6096830ca0df15e46de506d8b9206f23b7c26b0ede124a835d06904d506ee2e481baa0d31d143b64457812e115a833c1cd04fd0b2e1568317059541962e685c90dd5418e30d854b0db941861bf86e8a0bf10f422b505d83aa3daa2c5c7090b15416e31886270b55413e1be904ea0b314bc23d5057859a1c5638a87c4a0ab14cc23d505383860bca0b9c38d0ae2046c356817305ea41463bd8740a09f155481d504d8b960f9a825c5ef03ad412632883a104fe01841415047897e03da822c73b0f89410e08482dca08306ac16d503f8976142a81ec061003d40ee31a86e8a0733bd424950378be20fea81ac351049d40ce25d84e2a0630d34127502f8f86133a3ded02d08a9057e816815e8edf1dbc3de502d8f5e1cda815c5f11f8940a62228538a04f139c271803f1ddd4096388848ea047170c0dd502180ce0ff2794c097017a0a340b88f29203f1c943a140278b76009a80ec5e1038d0c1e352869f05660c1a242c0610909406e1d1857d0de540662bb86f2a02f018c7e041c99f2e0722138c06104e1405601c81bc9f23173c7c8501386aa19ec15e47e58b9e01043f2501183b23a7c0ed500f8f9213ca806c03b07c9402e2828edca013173c02083eaa00f021420150058b3e163c3524f9180820fa22eac41d0fb10f3e2d783ce890717542418f908853170421487d89fab00fc7ea47d980761f621e7c3cf079a151425c845720071ebc3c2481183ca20427c7c5dd1f1d3ffe1638ffea003019c3a944238bce108a7ffc5b9034d3ff608882dc9ff710fc30a4ff98566))) (q (q (ReplayFast.packedGroup 6 0x99c177816aa23341045ea51179d1205c288ac56102cd444e0468166a0c71adc831511188e610e2887c0b3031944361488a96a1b309fc87e82828a6f086c143447b8a5614dc86c847aa2170e8435b86b11f9b3aec7e68354a2132ecc05f8a5ca20f0e241c28a5ca20b0a3c1488aeca20700e47b851019766030459e50f5870e43d287fc6030cd93ede1c48fb6a1fb01840ed50fb85462b0a87cc6fb21ef0cb45614f319e623d8475450f5870a2cf2879c0250b56006406750f182ca3a9a877c3a11dc53a8606883a1042a3a848248f4ca1db0adc1aa50e787b21a742e84a0f941e1f945fa50e18b22163435d50dd95462b4478f8a26a1930d5475d82190b55422e1ba908a8daf1b5c5b080bf1491430e0db82508daf02f40608a7e8d531aa456842cf86ea0e843288299042a3afc824824f059e1b5c74e85310ded430621e80c1093e15bc24950b79d160ea2858c03b07d542ae1478aa28cfb19f42d550a780ae0b9a750c21506ea0084750824ca1330f4c23a4221810e0882848c0bf0ae605c2845c24f059e0d52840c57d07461bda838c11502cd418e35885aaa0bf073403c820aa087025c820c49f20bd3d1630d8f44a07b08647fd5035972e40b637d8b7ea03b1944301829d0cdd3fce2b881709f9315847e44fd186f6029c1294fc986f6029c09f81669f6f02fc0b84fad8f120ea27d5c64101653ea615181ab18460b627ccc2190c293df6060826a9eeb046c2b8816e9ed714cc23a4f518a9e39127a4c35104a93d1604b82349e7b04240b34f378f0e1d9a794c26b1e371da43c44f1582120ddc0b34f13854601e40d5820c9dff0dd414c81b7042a093a765c64b0c9e16aa75ac38f1e5131562af8c54985b0e4c616471b83c61c6a241c40d090520362ec880c9c570d9c8164809807e202263cc39d20e131de25d908098eb127484c4c738abe4242637c377208531b61ba9040829701347cc407f829601fa629c36718a51f9e1b587e698cb015480e46c786d2418a35fcf450d7e1b1c71d44e18b961382631c3c321b91d7e020875e98bb158c8454c5b885a3f22200c0690801315e0208f7498ab119422d8f3d0dd1314e2a690a69897153426e90a6988f3c3c7d5824c98870de4088869b05b931060e68f6a987f15dc7be4c3b8aa612c42c34c3986b60a441d44c378a9239123f2c54d0fc930c661885ab056e3a72618c1cf0c9e3afa617c651016513de27b816e81e305c480f80f0985b0a7c75a83b4985710f42a28522984b04941cd830898470d441a281ab049d308613f8283010240f2607c375206a0b6a3f3c54f02b909ce1d1839707422d04530827317862efc78f873f0e66303c29d85570aa615543f34c0f872e0e8c53083a116822efc78f87430e4a1cfc3998273178615dc60780bd031227ac2c38499096203bc5de828d0a9a2c0c0ae904f06d62f12607c39704e62f0c2bb8587072e12c45de8095031227aa5e0c49901dd1e5e4f58095177909ce13983a3072e29841c183a1168202f42b681711d121f743a187110e4a1cfc3d6857f06862efc3cb84a517821602606c55d210109ce1d1839704e518f631e8db2978314ec29e816702162f02499c10b02cd1f9e5e289eb177a0dac3f2c09502b91e6637c8bc48f2f02345e18b41177e12940778289051a2c0c0538bbd096a10f484c84930c2e1904338470187421944378446f8ae61bcc37783830c8240e40b8410585b204147a542e787463f4212bc385051608441d4834105ce099a11fc05b04ad07ce01981f3047d117e22f846f0a711b5e0f082fe8dab1b5436b870089c300fc270471d8be6076a38dc05b0be61f9238ccd7b0d9235d2241c055090517560018f028b130f4c21c44899c56071a0e5c863017e24ca010c0210396305a243c32f04050fc66378c69080e31d20e5c1cb21890f3e0a08204839731f40e58488879b04e428641cb800600bc86740d3805a16ec79c406f8c6e02aa010c02118fa43148738487218a3164069806f029e03560308f4c81a70d4c1a7814f04fe0344037c0e9079d00960098f488043008400190cf004a31f43318c5701be034c61340218006433c01c803b0042009463e8353069e03541f885e9090e0f342c4828303b207bc38d804b0f2e072c2ea806f0e3a1c643ce8c228397000c867803703951e5e06e8c2a8e3b011438e87508e37037461745898006034c8674487804a195c63e43f187e231f40128657000642c406e8c2487e3009463e86630006433c01d80d5218e31f401286570386000c85880dd185e30c42c48c38879b000c867803b0cc60f34205841518d90f36631840f18c9035601280031e0e03520a2c0dd186903560748c74808b16ec7f9402598fa431401284051f56430c0224025804a01168628c5b029e011400180dd1e9a30da022cc7d01d2439c63b4025808a431406a83f1028a4314012804501aa0fc41e183cd21ba00ec38d43cda18a009402280d507e231f40a881530e363c6c2438ddf18f2315c62585b107991c6e7608c530bab037461644878b8e17521f8cc7d21e6000c7a840d5808a00948628c7d01aa000c03190e707e1035602280d5028b05148778ec1079d05168768c7c81ab05142d78c591d82037461280d5079b01243f34145804a0f0c86290dd00720f340348144879b01a47d683cc87e3315c1e7c0dd18610f3661a80dd18b1) (ReplayFast.packedGroup 6 0x4241bb86fb1d42158c0b3817b22ba3cbc62e8f7d20c21a4c34c86230c2e0234168831921ea2cf457f8285227e1d82168c617220a023487a8c131ab23d841688483065a11fc6a04d59a1ea2bb461c87891d1242445b04d41817a353a241c2d9033200e487490091ebe02b400c85ab0c9a1b5c2fe8d591a8e358c6b085af0cce077c3618d5d1a82359c24185f11ab5304e5248a371872304c14242d185a2034436b8d5ea2bb3a848adc63520c13a8687a8bbb16d60c64147817b15163a84595835b042230e48ad87889d4343d45dd8adb065a04241bb8ea105b206ac56d4ea182120ddc87c8bfd16d605ec54580bd051e0c64155834b1d4205cc3c48c0b180e0ea42bc8573093e10f419a86f50c821dba8adce89017a45660b5851f02e13a867448b6b02f63a8454551498e7e3fca895cf9f0fc9439e7538daa9f6f3e7c8484f1b83620b6232ac3a10caa09fc2f990808fb703e4088815b02ae15240498b24890b1f6c2429080859f025473f41b3859e0c8489d81b2859f1bec8738f1b065a0b3c88683130ca230bc83f91070a4a456c3c4878b1d121ccc3d69133225644a41ad83791efa3cbc3748a0f1f6e456430b80970a8a41045054f1ba1ce0cb418986fb21ea42ac78d50f3869a0952750cf1f180d06ce87382b3229206cc1bc818d04e30e740a7812501660d541738649044106ce8a486fb21ce06341598c791816285c595809316d60e1c4bb897322ba053c0928c250166406c750857d05ce17cc60386490d621b3c030827121e6033c76e8601002a020404481b31a360fbc5f6514986ea439c1599148a1cf439c89dcc2f031944a61c28b2b185e0c6461c8a8b180e1e247449090a2030a6410a8c2f0ca244f4824912921dd439e37d915d22022eec4f383791efa0d7489d8baf0e6e025439290e6a2bb0a3c855910516d60dd47be810ca2030c64880410d86f20a8c0d586351eaa308c08682d8a20343d437d8f1ba2020634750d15b0166190478d83791e5e3df4750515b875230e41ae89b89d431e243c587690e6645644e68a0b1d4226e28acc35d141e1f9461b8b1c9efb18cc6d94f1b96563df478d8c38a2031bec0c6837521ea053c1d180b320363aec32086490c9a456431a86e50d261a64880515986ea285c5b58c0706ba03041d487890f161da4399826b15b61f9410782a303562ff431b824ea2af0d743f24f7d96d62cac6038ea184223df2167c2990ca20b3c8ab90ef0c2e3a828abc39f05320854328904921020bfc75f51559d12454e1c49090a25728dc77c912aa2a3149c299847ca29f08c40d082de9e273c4c5095035952e268c564903515a1453609c82e70319452e0cf911ca27b0a6410a83a10ca21c0486c85f31d7d3a0e2929058902b205474187e4a26318dc7a9511584320d520b5c1491d121da40b58780a223015c03d50f9814e4452847c98d017a273283cc2b705b140d62518ea2a03b128c756cead0e851d9e07787130ecd3eae32183ef0a4213f27c0cff31e3e300a789cf51164d3a765768f511399247689e8afe8c87128c1f7848e8c3306ac102458b89763e02179c2a31845098e19f826305e512061c78170856303045ea40c982a20ad474e40c78192031a0e2c113211d020e37d892321f240d478981c50106194482f8c2f031a0abe159814d06ee042463782d90b9a442c0de81eb007244c2041c2b318f22f741ce8b0d123e248c5a5828d0f0e08445e682af14d602f41c7857102e21cfc3a187330ed63d4413389f5038605341bb81090ac20c241aa82d902ce41e40948121010606c400f42af9696084414682b3184a04940bd81c305ce27d405a8f510e621da47d58268838b1bec78990f9206a2e8c5868bd5038a2d2c6178a6b017e15cc1c681710e7e1ccc3d68f51208627d45e68377021215840b38ac3095e180c03c9111203907161b48921123a1b4c146878704220e2c5e6807f13ea0ddc0bd81090ac229ac0b381491e3e023439f87630e0e08c415581a105b101fe060838b04220a341b486d3028e153c04987ed1ea21cc439b87690f021c943b2826704d60abc15880eb046a08c42ee81c50c86120430c802300fe162a7f9c0bd071e3fca8a4c18d073a053c612812506aa0b9c10b914780c2033a789c6fb21f240d47898ac2a28b01940a15143850a45063b28736a27f3a2489950dd9d12437289ecf5113cd44ee4f387e5175d448e0da8f52a2031aec8798f2a9ec33d840018f5ea1cf2cf48808bb3175e0a3c2b2c49f01dd131e1ba839d056605340848c6f06aa0b640d581b70472059c2ae869f0b321ac4185830d00ca07620d9c6030c923cfc89181b30cb619848738431098e0f542b28538a2731a7c16e5137819e0b9a89ac7690e613ede53b8bf10ae63eda899ca5d176615cc52e910902e144c629281669e27180c789512f86322ae282fc603053a417a83cc37718de04240b382d9014641e2896c3d308f13ede53b8fb717e144ae51b8fb71641410e2a5861b208544a67a68ea8a24f0e1c1c48a488fb707743ed806105cd121624287db00ca05e27e6c351068e0d4c7e6512586a20d1c16d40c7818e007a891c1b3224301e4106511f856e1a0a45fc8bb117e16aa88ec2b5003d446e0a6818ca2330dd474e8ebb056e16aa87cd0f9206941ae78f838f20d51e1e146821106d2152c30d80971e8a1d9c3c3911882d7)) (q (ReplayFast.packedGroup 6 0xd9c049828d0422283c39b8765046a185c0d983790dd214ec1468f7d179a0ac43f6849f17a9204e03281b316191b5e0d98b4a8d8f01fc03282bf036615965f08b4b161a153c146808317860ac43f684a317a909ae35d908082d70da436388131e8901fe0c0807f0d360db40328fb702d61592050c38f1d121da40b8826b0ace02820b5c28d1efa1b5c06880af02d626345418a7f14ee152424f87ec82d70a340b58a0b140e3c7c24f80971d5905ae1c7814904220a341b38093141e306c398816b0f023a2489982ab18f23e02507c367186e283a2b2cfb70d360db44e68b65012630dc39b8725072e0ed41448f7d0dae2d842b28b589f6f0db46ae82a71e63019454b407f80fe0db477fc2a71ab930761468d4e923b450411841058e76041203fc18100fd0b4e0498efe80ff0b4c1b6807f05660b64088839100ca3cc409e81350dae205c1868c1d0d621a7c2e585bf086a3fb244cc5c50b7e19aa263c649098d22565b58b3d14923a745b086a9871a3eda169c18100ca173416b81bd000a000c01c86a900160b4c3af819900fe22540ec85ef0d6e1bc244ac30b0d62418c34f86491b7a14b429284e480ff019436b8aa300fe2eec48e8a5d17661cc41c78573222d01fe56d889511322a5c4d1807f15a13fb681a8ada8d530e5406583ad1e622a5c4d186a901263322798caa3051a2a5a69fc57d1d4d0bce2f18d3e83ab127c086c0c101dd0196032810d03aa06ac1ba832d02120bca312c6ad097213de2b884f6821b0194312806503aa0cb40864ea19cfa03ca094c12920b93a6e80d80b30afa17ac8734d6381ae325a618d0ab1585075661881d4996340c41da4c31865630c2636c393052e0ed2618c3750e3b0e5c6b1463986ea1a6431c86e4819302540ac406580ca0e84064464b8a1e016c38e42a186d61f92064c0c9065a192a064c06506960dd432581ab18da0b6434280f91a8201941cb8b4b074629ac05e8383054204440648bd90e621cd42a38e890f8605c428d84d28c9735040328397158507566a08ac283a7112426740c981f204244fa809b86d63a6a032ccb10c9635040e9891f1246026c03281d50191019604d86511a82026c0e9864b1962019410a828300c21bc47a685f31d524362032c91f124630c40324d598af241fa325cd4103a6026c6588d590c953a7e1ba810921f1192e75f89232236192a6accd4103a6248c04d8cb11d7e053c3254cb18532026a618c21506ea06ac1278617004230c232ac5f321b101960a782150caa3a7c80890fd00ca0b9a609c4091961074e19581d2902f0acc18441d381360a5c6ac409b9a82074c561832d0135205602c90a683a70cac04d4105902e1b72037c06f0499026e7508d4106ea3cc4491891f18262b0c0d58105056607440e982d9013620540c6409b8226026a40ac3750566053c88a8c6d0356350448f8923102a04941068fed061904166a08ea11e62304c56181ab20e206340aa8109020a08342f491451dd541c62428c12984704e41014c139a823cc448f89231d4241c40d58203182620540c68071013706ac1ba809a902b06ac6a082a106ea04f40bd82df05b227d43428815184541c66a08ac31e633a846acc3750769041676c81ab03360dd46ac805b18263bac798859b20e2026e04d8ea906a20412838d08f131a279c09c850f1426046c69b4c9d991633240728d4c9903322c64080db19393fee34f82da9fdb19dc2df85aa9a7f179437b4d319a8e34c41748d3e9ec31ccc3f34c1383560dd4018802f18253a861528ea09e9317cc03081d89dff1f9c73e80ea841f083c1354ea19a8243ea40ac54f06d6185c31b86dd102a2f326b3c65f0165028632086f48137028404d42a19a822f8419582a09ac70a941da42a185422b6a064ce9f0192054c01090c5003e185c05290de981f06dc6074d6180b63fb2621c05b03b5192e621864b0c9e446204dc37502c2026c88e82d885ef414417b42a19a822f8415083751abb0e5c1da4d5b99f6327c06b8d4e9863310c3138c309ab3016c7ad4d41874a06ca621c6311dfd304e754835105b12ffe2ae9070890b15f41d1848492db0a740e785fd17fe0a023d3c3791ef918961bc863c85e70b6431a82f2898f18947fd42d182220b7a157c3751e920b6213cc1ab05460942138c617046906ce37d81b3029a0ddc08482d105660c8463782d90b9a066413883991d3e0d5410d82790ac6310c0b3817b007206f40e68c4106160464094812d02421aac00f89611d4e21d44b684b90ace0e2427b4279856605341bb839906aa3a7c084832105b231bc2e6897722160c2c0e68279055d09c616882b303660c84084837705b2053437d82710ac6059c83082490f4e3fa223fd0911f022d82138c321056604241bb814d16d60e7463c84c7051e0d54595820f06b609c454586d7180e3e04835873f0c821d8c37a8c130a4a444a168c1b30df611fc1684c1385b20d540d0820f0461120e05f8eac88ff04241bb847f0ac63cbc62e8f7d20c2059c0bd86930c2e18d404686510e0241fc35585670af21aec2f985e509060a248868281065a2ffe7c3820a8907441c2418c13017e44245ff8c030972046c27b4c1382e21d0c74487250f1203bc24c8673053a44bc61c8b1d093e2c82241d10714ba28dc53b8a8314fe0c6461c85450f161eb4820447f9776440489442d18366) (ReplayFast.packedGroup 6 0x1a7a7fdc199033e3fea844cf852111432e0d590ca9ff7169c2ca8ffaa2d30a441478a2aa2cf33ec1178dd0a2cb37b41748daca2c7150429f853d17ed44e616e867705630ac489c4a8d85220a3c54651618ad213ca8afc5a50b361aea007c00f0006045a8aec5a50b261a928a7c55b1e3a1b9a894c68d21a50be61aa82f904f94466046847ca1cf0534873503586e240d2403c8072251439e2b190e6a20344648808b96a2331a2c88c4c778aba31da8a2c277060545066af86cb1af53d967b28d5e804b441c01285aaa27f2ae45578315158522561d1814d06fe2252107c769041d1e361c2878ca26700bc7a9501d800a4072897c0050006033233ecea70cfa14e27aecf5d0de500960128019019544b616382c51b1944ae19283b4a25319fc15e511d855a0bd61c682f49fe304847f850f986f643e288dc0bd01e144663448b92a22f0ab48694fd184220d84383447f8c6e3f42161c3650db908ce3b18707058608ca133c73f0e861c1c3b582ab08fe099a88ad12b21210f5e00b801107ad444e0d782508f1b0c543c6510d835e0812869c36321a5442e05a8ede860f172c18350d3a1a63b12884cf9f1fe5441e00b801101951d9604484448c530e8c0a78ebb0c521ba219fc33f05561d941334e9b802a003c06746298c523a6a882c2fd09cd44063468c08a1fb1a0426182bca1f718d40d986e4a1ef43dc5bf831916e543de18d8317174543ae15d830a852b0a540e683991d7d43a600a8007015518f61be863ca1bb06640cd8204a1b310f424f8492a1a703fc36b41ad835a029412850ab8c661b8a7d7c3bb1f5d40467449010a14f0c543854c7387820f147db8c72a11f005c00480a8a0ff0d1c06a507d895e180c33a4edf824a0b9a138c76304e10a6e1c9829b1dbd41c62a69040a0bb0cbc6ae505386e61b9a828c391206b0c8c1da42cd81fe1a3416645898c06162280ec003019d405616082309f5f01547d78c64a0231e2461c4ff1857231027bac38718711c2e1c28c3881fb1aac82940fb81f603f4385433b842a3ae4127803904db170c0df426984da0cec1344f3d8b860942765c4af22591e5664085331e4d1e363ca878d07513b161b1854901fe056a6b1c38d1ee932762c686a085eb046c2b882f520a205ba4b6c5bf0d41204e04a81048daf3b1416641058a9e0dac08287e68367094c12780391fe1058600b80090155020e1e383c109c500de01c803705b101fe67b8d631a8d01960b0832d193a3cf40d9891f1246204c041837900fe01948308c5d0d261a647be8ecb12da425a0b0c06510260de464e80830dae0acc19081608daf3cf40d988131e5e2f641bc8f7d179a151464e90610c2e05ec041808d14d62e8c5ea86d718f1327679e8c9c99db35c469080d71969337667682e919b908de0bb8ea7018d05860b082369fdb003400180ac9d9b0e4c7664fb78032002c0544f8186f21a6c2ad86ea9e7b01fc1c9881306f20a7c8694f318e623d4229bc59b0bd614dc00f4d4187ee10da637c3850751204e6378813036601fc14e8ac29a73170c2df82de98df204c14f807e902734e44098c6e9a730cac637459f8b3e165c35d4c8187a63b82637cd39190231bc03f81b312462b0c1cc8377029a3502637cc6f056e0d44798807f0ca209fc83f86f10af23a762f986ba98df34e4798807f00ca05ec637810906ee0ac4328907f0de214942bc867702ce1aec34f8e9d1e293cc61d0807e9e3706740cd827e9e33382c6e7822f19ed3c561bb8bff022a08da06ac28301aa09fa1ebc0cd07ad3b9616c82b103793a762fe81cf0502082c02b8f4c9aa7073c1404d4185660734620830b026a0ac48854d39990232760c68c2f00fd320603f836d1dc931e61c69090983700dc01c82de941f0a0c13e85ef03b525262ac8f18912b3aec44a491d9902327406b80df19f122562b1814d20c23a6c30580b2838b15841bb81c480ff01fc1958813836643da3edc4c30a71044e1bb81131e351d960e183088e8b25144a4801e846f0ac480a82d88107158c78a407f846e06cc041807f20c2188c1bb8f7d0c2e3cbc2b18237029a019448f8b4b161a2f645e68e9b0a8a025c5358bd51e3e1b5e83e9040810708dc0d9808285630b642e682dc810708dc5f08065161a2d2c03f82bf01060ac43c38bc3179a05ec2b0806503420ddc79e8a6b169602345ea901d1e3d068688281a116950d063a283408d8f0814106805b1dd515966a9822f1a7108de0c3807f80fe1b1c36b41a1851e0a34586407f846e1b1c0d0837900fe3cbc37286e70c2e157c2b288128d8f06841bc807f0dca1b9c2928d5d0cb636f22b2c36701260a341088a0f046b450411a423780fe06841bc86e70a761b9430b8f7d1e5e01945768b590126283c39b87af20822d820d0c1a1046e1b5a23fc1c3061508de1b681a1142e1b4c03289b906d22734108828d00fe0e5c6ae82a70302282c4c6908f1e3e41ac0a4838f01421cfc32087070ec236f41558f450a4a14bc29882db05ba0d54503875f21d608dc23e41a19a82019415f856506da01fc6ae8289054e06040d08f310422437436341a180fe01945b58aed1d3a22545248731056631e474481a1067611fa363c09306ce019439887610fb6453a0d0c09306ce019416d82dd034224743ed407f80fe1b1c36bc1b313e91b1e363869b06f201fc7be86d71026)))) (q (q (q (ReplayFast.packedGroup 6 0x2a46498223005a06a2041c3c1195a32fc2d98447076e020c8ea8cc31036259c30e86871d0923d62c985a50d42020c8ea8cc312ce1a3447a4c9b87860f0464d4cd19932332c60fc3c5078e307a665c3c30782332c6568cb3080e32d2665c3c30782332c20784151c81332e1e183c11c86102c72a4c9987860f048638c1684d7166c2d2812704d5307e2c285830a71304e1e08c1e9003015412f88011f1d065e20b8c12832b06540cb870698cb0a6474044cb89961e0a3dec0950f79020e2ac8082983f31a475348f180ca23c25a0c5771d4d2c4e2c985a50d420f0c71786cb1cc124de49d86f9126d235613288d4915f15dc61d44cd899a0f423f8c66304a11fbe3f580551f1d1b567088c988d371a6c7fe45b189ca413427344898082318c85443119d9e16020d1cf2d00921fcc18884171f7d06162f0814b009f3a44069404d8cba01342588c1e809b061425880af190e12c4057865d0cb219842598fc30346013402b804f09121b5468e8cf51a2a175c2d785f90b621fba36ac5ad015e122467985d90bf21fbc68c85b18fd6319412c91e28913015c027815e879f08ac79c404f9e1e0f3c3d0404d834612cc7e184b1015e1b5432c804d199e057c01a83e70b96013c3648d2c809f3f0c0af803507ce172c787804f0d9233aa0afcd190812344a027cfc304562d046778f3b0eae1d2c06988af1a21013625880af0966126402785b10912176402685f919a61fc4115874b02bd12262d88cf519de08ac2eb8d8302bd013e25884b3009e33d46698ce9009a3c3c2d78d14809f16b40278cef199601360268488809f333c2d6804f19e6122612e8488834712cc7e184b1015e1b5432c879d19a2346467385d7015e12642d885f90fe21d2c0af822b1a4d057e58889af1626068c79c80d3087a15341b1802902be1152668cd191683102468988af806a0f9c2e586c91a5520361158ce68f3b016c01981e300f51b563308cfa830b12c4057866119f622bc25880af0cba196425984990c8206145a08cd1015e03742eb804b0776349c67985ad101a12243f7828d0f3a2c4c36a8f4299a312c432e8c1f815e34925a0c4111a49061625880af0cba12cc0c28d190bda3f041fd800d0006100c69284170aea344c60f83e507ce1364581c5cb239d061645784b1015e197432c84b301ba061468e901719a506160368185202e45b20c2c0dd19de346c66580490b5a122412c828d051e03440c28b02915f12c405784b31dda34642588661015e33ec25984b10cc2196432e80af19a210442eb804b077601b424c864101ba349c2d685f90fde1e747a390bd0daa0a44146916d096609ec068818516811b562b785f90fde22bc58889af0daa10f42a690d9028e1edc39987ad0e3e032422a84b91ed9334667e80dd19a209ec8f144898bb212220d4c5bb0351479617488e08eab015412f8f8f0eaa0a4a8f1c18301a13d0e2f08f42a3c300b47ff4e339bbe38cc6c7c2c91b1d47668ec8e36a3bf102c6ed51dd8aea40fa8edd1bb0ee106a60d483d083b3016c0ec4de78db6379a8ecc6db1c7532c61b78cb0a3af393c36d8e4aa3ab32fc36d8cc2a3a71eec2c04f958aa63e542c351d186e61b928e7c5511d1d3ff615983211ff947361b98f7ca397179c1fd51c9818a40e28e3c57f1f7938561b1815a9c23385420b84111c2103262a680c8a0bf0c9c82f4ff1864e3fc28e2c3530042185c1a4825284af1db412b4c219e363082625c3671895303e2df8c0ea38746ac8c591c1995a104c65e51bf85b63f5416c4e279bfe350c6bc825f1a9d37fe6ff8e271bd946f61b3815c9bd3314c57c4101820237a2240c0bd0901321648e80dd01b20384642427984f209440db860498ff03a40738c7ea377003400180a8a35b46b470f4d5b9ab645b68dd8c9101c6333a858c4732161087e10f86149c3345b48d680e91921385670a840b1c3146b68b68d70994346ac64dccad235a32f264ccca11932102464d51bb81b2037464351b9802a001c05651af833246ba891c375049e448c12951b78ac61baa083c007056a041c7724bff86ee2ffa8dac4171c853e0631a8f80a367150c3f651b186ba05728d5d1ab1c92102c72d51af833a093a8d6c409196546ae20884171c8146a629f853d1791469e30b80209bd3130c6f451a5851e2b928d1c12d102d19be8c4866e8a231714288863ea34316fc2e182daa33f17041f4519d8a8214f45ed4e3d9b6a38f41788df2994b0e441c98ed89407150c29f853d1405320e6418c9701ce329285fc87b0522221a2c8c591217d466e0cc819b041146360cc918ca33302544bd48a185220a3c45051978b2a168c31f4de9856a37a28cac5410a8614fc5044f4f86963d3a8c9c0050006032a864c3752191464626086af0a19463e2a085430a7a28428c6c19b0405462e72a8e63082232d28c4c5c707c542c62e390b0a30f0d2c1a182e0a30b287c18c8a1ca1d70e7435890eaa307437c867518180ba00cc03d517f8e7a05ba8bec097012626127f4c2b31fd145ee0ba8142a2d3172c34f4a9da2d22a728bcc351068e0b828bbc2b5020203da8bac1270a15337666e8cf6a2e7170c7685171812a26b2548c28d16912a365468a90a2df150429f8bce8c330cb430c516d81ba038465a4a9d94620a3451f4a91953a0a345484dff84c209746ff4e2784ca389a8b5c5990b1a) (ReplayFast.packedGroup 6 0xb42dd8201008a07fc1e7800b0b4a006432b8049074e3e3c3aa8757044608a43a58d211ffe069c0568e69057e18cc4b6404f8b6a009c01184df0782012c0f884071bf2080402281fb05ae07fc1e781e90e921fac3ea81391b7d011671684071c61009e2da84df00460f04013815f03f607c41008045009e38b46f98e371bae07a402a87490fd63e3c32e8e38809f011426f802302be07ec01385b5029601542f080d31bc619740278de481a701141d385b502960154069815f004e16941e0865d034a392c73a85bb005a3e3c3aa8757044608a43a58d27034e3edc15f906112d906960af865d0b6a052c2f08055008a137c01181fb004e004c1e0801904561d540d28e4d0e92078c3f58d79038e3e743ea825905ca371413580ca8297011401184df02be07c40fd81ff004e004c1e080191bea372c6fe822b03d20e9c3a687730526096432e8dff019e350a069c4df0046057c10081f101a637cc3658e0081a7011426f802302be009c2da80d30eae052a069c20103f61d2c3fb800b078219740d280d31bc6376c6f386090b66188408e861f0c3a339c11184471ebe122c69d40d38e96034c0f68e4b23c238da0f6c74b01a616e43fb822b0c1207a48eb861e834b39346f281e91ce9052e2da85e100aa01140af801300323e3c0e3814b04b219746bc80b30195034e72781e91ced011626f802302be08040f881ff0b6a38246f680450e921fac7ce813922c901161e084df0046057c0ff8e1303f6374401680271c4a16cc1008e090b2616940698045034a3ffc0d382231b1233ec71482bf1f6e418408586a683d308ac06941e3845606120afc23f004e057c6ba81e31bf616d426f802303d2388c330829d04c239ba0f4ce6d078239242c9800b00320a240f4822304be08b40e08d25057e02b47db84b120c21c320f4c5e102961d643b9825d030a0a4c6f083a703ee38d20f1c3c11c92137c011859b002607b40f481e31c6a388c6f083a704be034c3a6874f0ee61dfc14982591dd60b9409e831d058a366211fc15f004e16d426f80230782175c2048d691c9616b41248ddb047e09946fa81ed0ef9099626f802307820994709814b0eae1d2c79c8029027a364a132c3c10cc20a8c14e8e4d04ca228a11fc5b508120f0401184df02be35a40138e4b0492376c202800b0456384c11f8661053a37d4726826189162352124c1f70ef9057e009802709be0064067829d0ca219b208ec5db1001009e26f80230016006430b85dd004e11b433180ad21b6199c32c8223049218d408e815f21e104762da84df00460f0408e84090c8904767248e231cde37846ba80d304c206143a68dfb0ee607b414983a71c69009e26f86170bba0f141e3802708d2047433386631a4a388c29c815f01b235d20afc01300323e9a08ec0270b6a0f0c1e0840902be04743338e12823b11a42da84091826004c1e0801901b23e9c6b4402789be16d401185a10b36164c00983c10032198c33386590fde388c6928e491cde050471a83a70ff218fc11187551bf6078c6f080270e921d34395877301b20a4c6ba825901961b1c09c813d02d20b946e08d9900a604723fcc6350ff2025c049890d030e20f23fcc8b5115a02540c388268fdf008c2da840902820f043bec6cf1c5919162c985a507821b3c3648e2d1d2a393a2eec02307860f0486681ff004116d601183c309be16d46fb81ed1c5e07c43678e5a8b6b0f0c01185b5028238ba2dac3c30b6a377426f80230bba0f0c6ee83c11c820e9c09c813d1b7236541748045058a1df418e45dd9c2e07fc72d8139027a36e46ca8fb11d223cca2dac3c309be008c0fd8e5b03ee1b3c71744df80461014009800b00f50f3e70f84071c250b5e1e183c11032377a12fcde1045639b2041c2291a4d012e0258e430812398a025c40d080e3922024ce67080e3932011c3c10786020c8d584050b26166c30283c10786020c8d590c71996004c00586630cd219743fd802310362044024840b009637d47258e4d0bc2013e12f804e80930f0c6fb8e5d1cbe012412f85dd009f3e3c30487590ffa1912011cccb07820f0c04191ab0cd21fec32e866319a2013c0f780230816397472f8609079e1b6458982d700c9008e1e083c3010646ac02781ef0fde137c66586690ff6008c32e866319a2164c2d28e4b1c9a16d41158609034e1d343fc861f0db2475c350870d85ae23c2027c0830046332c1e083c3235619a43fd865d0cc6013c205804b1bea392c3868e4c809f0f0c1e08e411bee397472f80490456013c7c744df857e332c1e083c3010646ac33487fb0cba198c18983a7058e0b1426f840b1626397472f86d90c120f3a26fc5930b4a0f047278d931c961a9426f86a1045641d4374837d1159206e04183c30782477c6ee47fb81060f0c1e087f59c26102c70b47ef81060f0c1e08e2f081638b2386c5b50456438c7c746878af214e2041c0830db20f0c1e08ccb0b26004c0058019193232b46598c9b0cc619a432e9061197e327c6608609079e324c4088f23192a3df43f787f50c4202ac64343cf8b6600b4115861f0ff61c341e743b7865e226a041cccb19a2101404184b485af1be437f8929065206a61b68d5c8107111c2c983c300160f142d283c1078e00646568cb31936198c32e8cbf1982176c30488f5057e020c34f84c90ab23b8408a847d05ae)) (q (ReplayFast.packedGroup 6 0x4044848489f8aaa30ec258863320b1226e0a6837f1d7522460cd819f073a0c22446c8e70d1624e242cc859017a2312444c6ff112e22062bb908290fb20fc05f881c90eb066c0ce829d21ba195c13f486d8dfe1be449248638c46218c37a85250a5e1ba41a3861490c70d0c1a686e90a521852430c7451e19214635a87f690970c5488b46f78ca21bda395c91d190a31fc64780e319990a0e141872b04f920f61418f1b018d02ae0068003015520ce08d83170d5a0e3474b48278222473a411c6d30a8e1c7a0afc15f0fc9206e2b784a307de1252241d091094a120a40cc28f021920062df8ed48fff1dfc37947fd8d6a1abc2d547fb81a23322119c23305851fe62b684808fef15e437743b7876e056a3f7c5770aaa1bcc3bf86f48fd7472478f43c78a9203fc1e347d585da0ba46f840779b620bac6d1407380ee01cc00f477f8bd61ba430585da8efb018c1fe47738c1617b42d540eb81d639f40ae47598ada45fc2c047579fd21aea375c03b21620fac2e586ea8e9f183404284448017002c864474d8016452a3a5c00b229d031e00580c68e93002c7e647458016418a39ec00b18411cae00590ba8e1b002c82d412f801604ba087c00b021d1b1e00590968c8b002c85046218016425230fc00b1e9518760058f3e8bbb002c78e45db801636aa2d5c00b0b55007e005801e8b7707e48b945b99e06165c22241df80ba3f1a0a5c1df215100ce019814a8b6b00d41f245a98bb21ffa2d2c5e903e2310a2d0caa706322aa22cdc16709ca139c01d85cb08c20f9a2c9c00b04a6093c0408efc89d30d441a382d888a313a42288d210896344a228c45108a6390a274ce651a4e113472544df865a082a269c3211fdd0e6e1cd812506423fe2245c5770ddd11d61ce86f4878b185c63a402d854e414200ec3970de1002e005802d00390f0e21e903887830704106431d9e121bca17fc56b0b01056607c808d02b108fe7568170837f104465540498b02008e3d787e280171bfc0054019874208fa009c31f1e3d002e0058049037e214400982a5053e2244440887d1e3e1cfc39987e9030e208a009c89100260064066801305fe0f0c1e081870046208c440888d1e3e1cfc39987e910fa0dbc6ae8141064a42e4219865d08e90bfe1cb86510e0208fc14082ff05270d1c6ae41bf80162222024c14f1a7e0604024400b837e002c153829d0546244c46688ad052621840a780491a7d0a4e060856b05120f141e08f1f1d6a1cfc3a1890d0e661c943f480ef106602342b082928017002c18e860300f242e218ec023120d002e2c9800b20ba0dbc1b681c1063a0c8c24586032241126e80d8f7305cd122e82e83730afe008c49b446d98460c2218ed05d06e20dbc7db836d0016164c0e0859b00260f0423a86511dd60604197846d040a197432b860308f2008c18e4475872e36f4378857922bd11b62b5856d10d911a606090d8863f1cf42c041bf863e11a48e686f9037d11a62528912863f12a4252893e83530c7c0d443f1871e446a1e7ce8909010c76458892f10c63ad446742d78c66418212fc5490d1a3a920edc37d0c6a1b920e3c37d2075007612f801d11e20afc62e915d0216071a00ec01d0026002c00c884b03b6248c1ae88f106360f3c3a287e50e661e2c18e838707120b5c46d43cf84be18f463943c79d8a0ede82284d2863b212c0ed892307520a2442581db1246097c2d0859b0b26002c2d28019051e30e446d88bf042a18f41be86350156094a16bcc2f10e90a4e23e866708ed09ae145826584220986062906a84bf097c49186fb12ed097e0ed8187109509762ad82498c6a41d20edc3b703b60a9c44d41db83b625dc0f1c3731ab9076e4ab81db11b6078c04d87311d123c7c0c0887483b70a7c1c98c2f03b60ed41a380130032033411fc6510505076e617829f0b36004c00c832f064a03340ed8651050108de1bf816683ef1aec37941ed855a0c5c35682f483c7078c0c38923078e0f040f18c0d0df625dc03285930b4a07a63528c5c83c7078c42580f90b2616941e088f1057e03fc4b086a109d1078e42580f9038e258407f88f0839715ec8ba41c787820f1c2ad84e4837f12944ae41a78cc202ca0d2c0951999057e86c8ed70e61012602488330ac624a401686f9124501260aa802d12461494009800b00321be4494855f121a02ac04a90831226233406780c1199d00b60c480490966002c1e283c1003200b42a9847520da11da016c049031200b40c584b3001620cc00c80ab121a0254690849f122500b602484b3008a00b430186fb113d052e0fd81be80970a5c763402d805a012601180490316241a024c0230092012c60f814f0395012e024804b186a307a025c5850b520074009800b0032033c76082370199012601185770b0e155437d893a808b15547e7402d87860f042598430804f15d4285402380460f0426f85b5004e012c0ff8201079e01141d383c10b6a009c02584df005a008c100804503f60b5c0ff83cf07860fc402486cb1c9e057c0a586df06fa392c11588ac82bf164c2d289290d3e1be449185511681052e02483c1004e00b47218f7d121a126c48940d38aaa013e2ba85868093137c01183c10b6a009c02581ff0402011401685a50d96393c6ae837306da25b2016c5b5080e009c0278e650046137c1e0804b03e237e402a81fb05ae) (ReplayFast.packedGroup 6 0x2272243c5950b4e1a8442c8487109a1bec479884b1e4a2402426c6fb12c50f5e1eb80cb03ee1bec426485b86360c64470484d909a220414788dc909b21342ca85a70d4215d41ae86fb11e60c6c1d4878b0e663b144b191cf01f238542a6888c909b220442d43d7819615d40fb819b109a0d0c1ba91a303060e7c1eb86fb1202230418c8c4b111b30ec4a543d7909a0d0c0c1837507ad222e12a8667049921f643b8ea102b921de04990ac81971bec0654875a2123d4242dc389070e060c42a40cb915e032a40bc4b9078d032e0fb896f102e23cc43a885b06860c6c1ae819b033a0e242b8888b0e621ccc744878b02e20ea405a8289019609f406288dc90b7252c18d80eb10ee0e240f68901073a3aec43e88c110b6312a43ec35d11161ccc3c583a90512469c8d7481792de07dc43e837501d621dc1c48571115e222c3988e891ac605bc4808119102d222e8ab894a90fb23044b781f710b6220446e821110fa220446e8577062621341a181830dea032c43b864104c121f644088dd070e216c1ae83a90f123a247f98875830621da42dc28b110223721ebc28907ae22821e7c3cf0e6121360cf81991099216609f91ce902f066c0cf81990642205c1a1884d85b220f60888ffa81d7053c0754625823618923c0c55f21550e7e1c4838510b50c061c38c4a859335fc6e382c91b3d0bfe37e88f283ef1bec42640eb87463aea03bc077065a0bfc03b8313016216742d3813b027e0c0407588e311ee20bc1569129122a05940c6891f0df224941d1857d073e07da0b2c8f711c616542d381830aa221740f689190aea12ec8e7903f09ca1a84466804481d7002400b8301015201dc17f83130dfe1bec20f80eb114e22ec1c2818302ca214a075c29101d5107e0048017015220b44128847109a0a443858183008a22fc3c784990e4a21f4077439f8ab616740cd8011033240fc25d8f03083e1392180c077031204fc180839f18ba119637f86fb12e50e7e2ca80090b4e005c350837f0ac623140b3430180ee0bfc058817b031204fc2ca80090b4e005c47188f7123e21740f6891906021a84352837f0ac6418463b8f9302cd0c0662e886c85ff0c9c03b422f9b02335c1178d8a85df004400b901b060244da113c4a505fd08960cd819d1142084e328827e81971bec4ac4077a31a04e4065889100ed063e2ba8c3a80ef01dc45383850dfe22ec0c1818910a6423c412816586ba1bec460889f1166445445b407785220d6c09c813d0336066403b908f02ca0e1418c8da91872313c6288dcf1bd633dc1778789044a1e020b2c291105a03ae0498cfa80ef0624232829106b6239c2ce819b0012063c2d38199002e0e1418c80771b0e36a461c8c4f18a2373c6f586bb01ea00a417787890f0208441098225044e3ebc67b8e0b1c0a059405684630a05032e8c68079027201b486e80b11152240c42c80cb01d60e841eb40eb816222a4004819d003605ec0c1839f107a423c417891f0cba024c2558d20819723dc464828d019605ec0c182e7105e247c05a809306ce150c07540cb9192066c008801710ba032c05e8d3090b3463409c819b0022067c00b8c251882217406588c9017a30723eac3a90f2b1bfc87a46a78ac608da232c6ff11f901de23286a700ee36a2353c2f10faa37aa232ce0f0faa36c2058c39701610ebe2579098816300240ce8011033e005c1d7837311360d5401090cf0c2e36cc05843af88ca0674008819f075e2162232c79508ca1a9a42cc355029a423c867446586e20db4232908f0b2a169c0cc86a1106a216443a822b0d96339243ac61703321b2c78c4859833208bc11686cb1b9d20d641a822f045a375241acceb04563402353c19d033e239c1aa4487890e23cc3468962890f1a2c34488ea88db104c761446580423aec232846d0d4e066c0cc84868d4f21ec146887f03020f5a236c37106da11b4859882111062274345810488db11b41d790dc88db1a9c232837106da066423680e71bbe08a43cac18b0f2911b60048017015208040cd819f033201e4236818b027204f442c8835108e25cc46d8104906b12ac41a8939111a041242cc19b0332377c6788d0719be23c466c46a788ca0dc4004801701520db40cd819f03321a9c1d78139027a11b40c5885919d233d46868ce111e2336a42cc19b03321e5411480931b9a37646d082e910591e5685788c08d4f198c3ca44658b3a002400888f5232e1a9c3318465095e3c0c36a807b0f2b0cbc86e46d58336066410386d511151a9e47a83710012005c054836d03321a9c1d7918d0f2a338c67b88211106227416381048f2b463485946a7875e465c43a8009002201ec1b8801701520db42ca85a7027a06043ca86a70012005c0548011033203341eb885890eb16541b88009002e02a41b680110b4e066443a86a1030204f40658859a28221644838ddf225a381a483cf8b01b644b467b48f586e2002400b80a906da33fc1d790b30332066c1018e0b1bde374c0cf813d027211b46c58daf11e30b148f248e78012004400b814d0152433a46dc8ed0d1625ca1cac39506e63aea46ac88301fe2082467c36f001206740cc8017054a01be03791ae90cb060c43248cd8b3a004478846d78dae026a462cf7d015922fe827889f116b209404b8838916312b42c348ad8966161a0b0c009002e02a431e81609147))) (q (q (ReplayFast.packedGroup 6 0x6c00480110b2a066c2d381990d420bfc1308dd5002e080c706813d2259005e0c580090036004409d813f064e05946c680ff122900260588011003601dc0f48011003601dc2d1859d0b2a066c2d3819908ca058c436892511921b4c0c4882f028e0dac004837505fe1a84130890f0306009442e8161071e3c7c6a28d3d0e7e096c39987070582026a004c011003601dc004819d0332005c03742618d16238a00dc01b0162213444340b1802202c41b888ce83ef0de4352419f8132450c62940eb83ee20ba008c0eb033a066c32883a1050e004400b8c2f019903ae07582a30036213407582a3054a221a075c2d30762168c2ce85950012169c00b8371033e03ac054802504c2439416a426185a60ec40cf85311b7a169c2ca85a30b3a03ac0128009002e0dc4054828904c2214c05e8c19054e42ca130c6410422216c40e8261107d216e04982d582c23062169c01b05a62494436846485a7006c16988c90dfa21b446b42d38552006c14480090022005c434846510ca21ec075885b02fe02cc1c0890f015220bc067865f0cb6030404982d319a601b436d919b05aa335243dc6fb10b921de2a888ac90d321a448786fd12a621b60c480ca90d311941c790910e7e1ccc4328f510df6062441748658df622a242dc17f01950dc60a68371033d11964368465123d2156339860b0ce9211e15c9076907305342bc84bb08e231da416c2991d7120ae1bf91b6905316fc2de86e28613129418443af8ab20eba312c38d0c49097e07f825e899b00ac26641978826065a027c551009d20961b78c6c8def0e8437b48218aa240ca34dc3790d351d3e2df8f6e8e930d343a4446388c61d3a019c5c300651e46315903c84af1e4412b42f987320be219fc339067d14de2f985368fff15bc7d5478d86b21e32321c56f0c851b861b48f4484c70e2c13146d58b7a303a314c3912069144e1be862888ff15e43fe86f2883f15e41cac373072e0c2e3ff8dbc84ab0c2c12a85430dfe0b5c8e689988617150c29f899d030e1bfc55e42ef842a11fa12ac5410a86269437f8187158908be1468858844b042c87c41e986fa07a20cfc19d033e0e5c1aa421387420d520f4c635235d058e0cd819d042505860b080c1017e21520b0c8d3017a21a2086c4a50219006e00d837d033a066431a825520c20582079c28f10b1006e0048017003602a405681631ef9006e079830b03d208bc00d855f044a167400882ef00ca22ec47689531efa18cc1bf86e3108e024c1ca831b1d9624d478184a3083e135c684813b0afa315481f8d1707de25a220fc47922a20e7c67b8d051a0619a42048d0a873f04fc27243958b2a169c352430b851201dc85f42ef8dfe07a6117822501e6247c45481e9105e0bbc4878309185e2322184c28d018246ca177c225123e1294487422f844a03cc0c681e986fe3df400d40f3a39a006e00d80f303d20dcc1ca83ad1d7614ac83a8667053e441c60841e98036004400b822f03d20e8c2be82ef027605e414e80ce85df07a42be83a3045e03cc00d919b0cbe1bd20f4c22f01e6006c112818d0d4e04fc0f4919a845f006c11282a92276006c15483a1113507a6332906081e704f4117801b028201b4144822503d21a9c177830901e60c2c4a284ab00f224aa185c4a9094e01e449a430985de0894391873306160c2447688a50fd220aa185c945107222cc2a191bc86131c943c787230e66089411b882506160c24423430b8336067c0c6882f184a429c416430986e60e54766881d10520c062b68eb4846f0d8c3f2422f803605040368289044a04f40f486a71042225c44788830a860d8c254887c83d3067c0cc8fb4803701dc05890bf044a002400d819903d2158c2ad818d10f6224c07583790dc2045c46a822e83d301dc05890bf044a066c0ce819903d208dc177818d19ae338c44b888710f6223c41084a9236602d4075834306f209f4441887f058a0c020f4c1e900ee02c485f819b027e04d4442887b111e025c66e41e9816208940cd819f03d2063409f8c2483d3042408585950b4e07a2112c18903160c2c112882f02c2227c484904f1152314c39b87af0e4a15341778309121e0e7c0268f7a873f127c0cc8ddf0456221c67c81d5053a2322185c225105e058444f8909209e22a462987370f5e153417785550dd2185c184d041121d0bbe43b88b4844b413c0b0819b033e22441a18379044a0bbc189885b06160c242ca80090272227c2bb86f5008a09bc259865d0cc20f9c36a42efa09e22441a18379044a0d5c1d281610afe1b641778183073e0ea43c4878b1d121ccc444833100ee0a7444f841f10ee1f940ae886511a2144c240488991220d0c44485770dea19840224889a09e0d0c112816100ee42cc67b422585120892177c8910686413c17780770336067c19383090272466c32f85770de90bbe4488343209e0e940b08011002e42cc44482a919ee15dc17786f5019a01340a0872a9123413c2aa86e911223aec1ce904f113a01dc45388a106322212453c29110f522860b0904f113a3df42bf86d9083e21dc67d489d8aaa1ba43338044912314c447386670b0d0b3e1679156911b19643338280872b053c1ca48598ff202f475642ff85fe238a109c3a10425121e0cf819906ea0b6217fc0cb05fe23b21ebd0730b0d032e06583d703ee121c196884d8df6) (ReplayFast.packedGroup 6 0x52425285df0a7e134a323c6f910c916ae24e8716891b15ac24644d39efa250a004c5db1092002437f88308013176c42488410ad6012442283b9077e0eec1de85791b7a134c1cb86410de61be435a86af109e06641b980090dd61b9441d88430d0a127426787ef0919134e2ed88490a7615041ca884e89a30e8c79540498092134441884d30302207a269c1490092134441884d30bb621242b483bf077616ac3559161097e1f2c36987e1109e16048e687cc8b5701242688831072e134c2ed88490ad21bc432088410a47129438b44d38092176c4248541109e14fc41d84d1239a20c2268c0490bb61bfc42440498bb6134c2688049030e05ec490887300ca0e2447785230f120c6c61c915b1179148e2ed817b10e6061c490838910d10126269804902f6219c0c3890b0a46214c49e4523894a24f2024c4d30ad21344254853f0092042c27083b9077e0ef42c08c6b18ce191a024c53f07720ef402486a689a31b1c0c384d10ad2215c36986fd121612a41df83bd02f6160442f87dd02921e0a268c4d10d8e215c2ed89470bb605ec291806510e61d2c0a485710aba16aa291c5db0da60ee41df83bd02f621cc0a485710f0a1ebc29184548e97176c046809702ce0dec45e45238bb6127c4aa44d18d8e061c084810b0bb613443a58873029215c42d544d18216042407c88570ad2148c41e83b9077e0eec26887bf0f8e458435586fd2036217a363c5db07720efc4a68975095215a429f86c701f2042c7cd89648d8f176c4ba853f0ad212a41dc83bd10da16043ef87ad08aa025c461837b02ce15740bd89650d8e21e2436c5db12ea14fc2b484a907720ef402448578bb615042a589469057176c415895f0a8a251a415c53d0a7e25022d5c5db12be16ac477452382921bf429144d385ae21b42b484d31056215c0a483bd077e1504369871f0fbe061c37e8581093212ac25e890490af20ac0b4818710da249c1c4895b094a215a415c82b030e21bc43644d390da134c415818710df05ec37e885e905705ec43c44d390da134c4b286c78a7a05242b4886f067a20ac36387dc905720ac2c0486f8a7a15a41dc83bf077a12fc3c187bf0d7a133a269c1490ad21b4c2a084f5097e046408d86ab09a61bf40c38523922e16ac47244d382920ef41df86d30a82148c3a381870dfa23e43fc84d290db176c432897490d33a24848895490cb176c0c388618df624822d5c6d307720efc1de85470d1e16aa41ec17b10dd1c5e1dd83bd0e2e1232386c38f01821294386482b894a256a375c55b07290a56328829489c30dfc2b186eb0d4e00fc27083eb0b8e20aa41bc42d1cb51f4643c817d124d0126046804908a91f3641d849d10811d2e059864120361aac2ed83bf07760ef461788d912aa15bc27987cd0e22030424b474592b6473449e44d389a6232a2edc74503161d2c3a2818b0bb6241448884a30efe220446544bf877e0eec25f477f871e1f422efc3bf07760ef441e80bf0ae60cf42ef443f887e02c227ac3bf07761dfa0b7c4f502dd1d1641b85db0e8a22bc4964837830620da42ed1bb07f920de41b8745115e219a41bc8af0e8a20dc49e485b821e007c1f084e489eb36ec27a48378946214a417c3fb07fa163400183e68e8b060c0c487448ffb0f9c41047458aee420c2ed87448f7b0fec81b87fc8e8b20bc3de8745094e207c41e88408f7b24c43de883690af21e441e895a90a70e2441e484d8be20b8a41fc3e507c6000c758483d817e1c32417c3870712215a40ec6ab09e512fe25f900e8e8b129c3a247fd8c9a122a3f7ced70f7d1f5e2c784448fa3031438645db8966176a3dec49f0e891d9e34683c68bb71ef43e887670bb6060c43387730e891f462a98fce8f7b176c2bb85870aae060c40f477f897e1f2427a4773893e21aa3b3c18b0bb61d2e0c1885e8bb712cc02285da8e8b0ee41de91570a9a1ef2386c3bb077a15cc77b90908dbf400c22a46c79d1242444ad45db8d8e1bec36f85470da605241df83bd0316176c2bb870d0f061cc4150867d12151c362b989108dbf1b7c0c589168dbf15442598fce8d8f256c2bb81890316213c493838906ba44544a6867d8aa622c2322c17101b60572310c441021d177e81287848bbb0efc1dd811b09ea1f3c3a38d628bb706240c588308b5740bc3e845a78af640fa2d1c2a3035e1804106411597fe04541bb8f1504720b6225fc3bd077e1c7a25ec3d30ab2042c60680111fb612fc25e8165013a01cc2fd843884f709ec04091468b3b025c108828d0ece1b822cac28d0422410c79b86e080130e5c1b9855f0011164e0328b828117086c045453786963af2185c02f03123d4a004c00906150e560048394883f002420f447f801211fa243c00910c101ce004807288cb00243b943b180121ff21b8c0090efd0bfe00487ee85ab00242c942d3801219f2130c0090e95096e00490e683d3002429b40c78012031a0cec0090e89066e004870c825f0024097410f8012043a0ccc0090d8d0596004864482c70024310416180121f5a075c0090bb9032e00485da816300242d5401f8012007a03bc0510bbd01be7d286e6804b0d1436f8682803710f43214011875e14cc64040098022006c03b81e901621194008801b00ee07a400440178aea3b72004c011003601dc004832d090e0dd441e400983160624065892501d6)) (q (ReplayFast.packedGroup 6 0xefe8768756877b0a4454843bb942a2da4594830918090ee62b98c028767158c12442ff86fa0bfa1cac39704920a940ed852503c61bcc37a85eb064a3c22188c2150742194414c87011d7e035433f85f3033620b2145c65121aa0e8414c8ebf21de1c041b78ee9228a44f20cfc5f108b1028e2bc80a282df15e425d855b0dc61ba434b80a386860d2423f909d0de901be2e583e2801300240c080a2801301bc051819f076619041de83730012150c7be886710d61dcc1dc406f81460e5c1d9828b00de192423f406f833e15b41d98641077a028c004854300de47344a185ab12a101be0cf856d076619042ee83110d561b0c03788fb0ca20e54463406f87660ef405183970de6149483a860b20a614c40cf856d06e60a2c0048543028e05bc27a8119077601bc30e8325061d0eee0518351077d05be1de80a320ea0ecc14583bb067a123433d816f02320efe192830c82df067c2b683bf077605ba246c60b016211942f18c708623067c2b680090a86051c1df83bb062212fc8b0833d066e1f243e787330e8e19121d9c0a3003a12341de83731b7a149406585f10bca41d430b82490d56159c145839708fe4734004819f0a86051c1dd8497097e0c4463884990d9e19cc1d98c5e892f067c00488b9128638ac4a8448d90c60ef60cf85db094a12321cac19f0ad60eec1de83948517169c145848d833e176c2b580090a860efc1dd86f9091a21e43bf858111be1f7438090830f8e1aac2bc916112e112360cf856b0012150c05986410e2d0a2e2d3858f0b1a028c004819f0a860dcc316849704c241d434281630a4a0a2c6de894f0c820ee62b587168517067c05180090a860ee41df83bb077a133c3df8ed7051636f447486410919169e0cf84a90b4d176e34d895a8b4f169c2ed869b8df2067a2edc7450145169e252819e8abf17fc33a44978c5a4742051c19f092e157c37c8927122215ac2d386f501661bc4431857910be1aac48d83110146126424e88f91216067444c87808b4f157c0cf89110df2249c004864d0c92169c2ad80eb09aa071c3c08617115638ac48545a7833e157c32089110df2249c48b819f0ad600242a1828b0e2e239424e83791efa242a2afc6ff033d13562ad80eb0dc5125e0cf86ff0686067c37c892707460e8442f88cb033e3df448584a90efe2442188c009033e150c1df83bb0622458222ccedd04de018c17340a3833e15a41df83bb01450e5678f80c50b4d0a2e00483bf0ecd067e2ed819f12be00241df80650ece23ba0cfc5db0e1a25d42ad828b0d0a0e5443983a30afa176c386897520a6248400485130dc61bd445e86170c6619444a3819f11b10e562ed84d512d615c41ca85dd11fd0e562ed89550bb61c344ba855b05161a1482989210abe125a145c5db0e1a25d42ad828b12420dcc3738f2f0d2223bc2ed870d12ea0e542be887306e61b9c83a85c50c2e13544b5800907720ef48e682490c4606644a388bd0c9a153404c848708b223fc3d5877910650a2e2ed870d12ea156c26a896b0012157c34d88ff0d5a3cbc0e388ef117a0ab417a8873029e15f4617901b016623642cf85eb21c20a2c07582d30f021b8c23189470cb60264680469b8bb61c344ba855f12aa156c24bc5db09aa25ac2b783bb077a1a6c7448ed722a621cc09280b305ce190405a84968d371e242ed870d12ea1a6c4398389038e30e445e469b8bb61c344ba8c2f0a2623647ba88bc8abf176c18d831911de1a6c47f44d589aa15e42ed86f30fee0d0c1cb83a1124223642af86490f09157e2ed870d12ea1b9c2af89470dca00242ed870d12ea185c0cf81db11791e162ed878512be002426a85790de60e5c4908f2511fe1fdc38689750d0a212c477864d02c51e162ed84d50af21bcc1a783430fee1c344ba84bb0ab64274326826089ab176c35c88ff0d6a1c344ba800907720ef43c2895f0a921e4c32483b109aa23bc1bc863902c60dc445e86e50abe0d9c30b89470132116462287b289ab00242a48363055a1a3418b80ff20ae13523e2c2ad062e44a23c9c5db0f0a257c2ed85790e1a25d46de89210d7223fc35786b500121bd41a1819910c61b941d886850d32212c47747858d5e1ad42ed870d12ea156c0cc86e301d61d2e32488628e1b176c43085db0e1a25ac3c288ff0e960604439474b8ae2046c3a547858bb61c344b580090a9e1b4c0a383bf077a0c940c088730ae21e0c38f87310e7e39147f988bd104a23623a5c0090a9e1b4c0a384f489ab00241dc83bf01fe1352386c5790012153c36981470bb60efc1de818110e6420c4aa88d91e3e15cc7eb464780ea3fc4038801e8b4f3bd424b45238af604bc0bc44fd8432085c81440a38236358c6dd84fc813b0274051801e89a70b9c2d380630112031c06744bd895e12f2024c55d1d1d002600480490bb6191c269897512d6176c2b1841f124215e41bf83b9077e3df48ad86c7210620ac45e8c5d1e4a257c46c835b0d0a23fc14584cf06321f143c987d489a7134c00486470dfe148c2bc86c70fa2420c4ad870d11bd148e37f84d30012191c2bc874b12ca249c29e8dbd0c82256c2b585228e97134c2bc86ff00120ee41df856318ba107c44a8685122e217c841853d099e232c3df8e891e3e2442363d06118ba188c07585df8c9a2142269c0490012191c4b8800906fe012444a887112a2) (ReplayFast.packedGroup 6 0x10f42bf85792106215c060856b0f7e1e440e580b320361f54320883d10ca0a2419a83330edd21a637c8bce903f1be453647918dfe15e48418f250f7e218c2b5817b0f22207c74487dd0df22f3c29f858090c31d2c1d880b10c9a1fda0e5c84510c2076c0e3855b200a149c31a906106fa15fc0c6901b09a20ec42e68f5900c6072a430c57f0af2420c37f885310ae218c43080c110ce2194320910e90cf0d941b189f690cb15ac37c8bcf02be27da430c57921061bfc43187bf029a05ec416879110c212ec2ae8539087611bc63b82fd0b15218e37c8bd690c33c942bc90830dfe05ec3c8881f1d121f742b687bf22c6160242fc2a321fd215e37c8b4c90a71be45c04851887a0314237484f894a12ac5df4849973e2e6c1e58b98905b21244168a64909302fc0608a3e908b15e48414621853208541ba8c65049e448c33680ab036a1882421c5271ed51a5634a819a84330864263484186ea3ea241ed0d7031a0dd426883a30d5e1ad480e91231eaa0d440db800a907717c42f284368fa70ec43fb4067897614240338f8c899712a450043378ad610f424e848e8193150c0a3856b0fca025421e80c9066e132c3e94833851e2cc2418c5430a7a27c2416c0bd168920ae7c882508af7049c2bd8f83109a142a412c0391ea51f6e01a8eee82a305443ed47658cf21422177c2ef013e007a109c215042518463088764903f1fe45a28c79166920660d582a31d0d20465b180bf14951fbe6878d6501ae32a23f0cf7917021a245bd47d58746189c318847e8fa3192430a47cf8a4e3b6a31dc6150161012684d82fd009118ae31d862b01610bbe3e7801e837f0bbc0684197996e065c0df8e3e8f9f187c7dd403180621a9a341c4c10d05048e09581228f9b18d441647c9842a0a6412647bf894a12a45e347938a7a14fc53a41238246007a3c8c6f922b629b23bfc2a507230e44895439581aa0e540f24773872e3ba23abc36322291a5e0c381e48cff0eac1949012877b067438043af8cb2353206ccd211c3e03646b841e5875e22bc06a83af209e0ef433d80af1102079433f869701a23324022904f0aaa01343338f7b0dd10ce618d8c3722521ccc19c8c148cff060c1d743bd83120ebe1d78bdd01aa0ef4601867f150e0e248488e890f1201945ca863d164e1d1618d8c388e2f0c6c1d4467f980619fc6178b668cff030431e8b2700ca2e5405986410636125a1dec3af17ba03545fc8c03093e0ef4509809522ae1cc439b8e890e4a20645b38c2f0cfd0ef6601849f112a2a1c1c4915b0ae602fc5938291012e08fa1d7c0d5075e18f47be82d706860d1c38b83bd0dfe27cc5858a6917a6150c3f484a5017e1cc43f68e89051231e45608ba10ca2419a38bcc2f05ae18f41dec6ff13e62c2c1de8b48875f1bfc1d7462190220a021d7c3af031a2f2c1d789f301aa30bc0598bd31692190432686490ad60c240608b0b02be076c1b1816316f90ebe37f80d520c2188c31686170ac6071c5e58b0b012e05ec534856d17a631d405f87ab1d123b5c63c90d91742190424340119d960ebc00891bb0c411c363c880b08dfb1d8c1ac8387042240547e8467fa2a62a1a1dec30917a50eee07a8001823e1cb400040d5877603541de86fd165219fc1468b6915b20cbc0c38a150fd21cc47448c2f0ca230145448c2d18f207345dc46fd81aa1dcc1de467f8316302a339c36f20b90ef606a83bb17be0a3c5b4888101aa1c320f2c3bd0efd035606a818b01aa22041dd86730cfe07941b580d50df615dc5a48a69071e30ec38b8bca8cff062406a4673830603520f2c9f3051e272a06ac3bb051219cc33f86fd07261be45938ad7065e061c5098093030201945ca868b020a185c14d86510e020d1c6d28c2d01aa1d3c0f288348dfb1be4593828d16cd19fe33983bb0df20dbc144905d15ad19ce3c9818d077619fc33982910dfa2c9a33fc745029a1e4c10a837b07421d5a181c3030cfe3a723a2c74507751e4e1dd8c2f0e891dfe575828f16151d16339828f0dfa2d9a1ddc3bb03161c0c3bf83bb0e8a1efc50a477f83060eea3a2c18907771c0c3bf8c0b0e8a28542a18b29180a0eec2528c2f0fda02fc5444745830e1d123bfc77f03161c0c3bf8189142a1e4c3dfc7bf115e2fea3dfc70315122f7c1ae888116d20e1c88a8c048f27060c3bf478586c605723bfc7030e8a1dce152836f1aba0cbc56c475786220d523a2c7030e1b302c37f8bde8e071c0c0c5870c8e3b02ac7a6470d8e0622043864717a22a2f4a386c6fb0e0622bc38689f316922f2c15080950e6e1c940ea8bd28e1b062438146478c020a7432390a48e071bec3818673053e1be40328b9505162c9c0c38a131ea2024c39b87250d16041430b8c2f0ca22a1c6018671017e2f02145c18105151a6e2b6869a8e1315ac5e947038ce6060437c8b67150e1c0c1978ad68e07300c78f873f0e661b840c38f128dc30dbc38e46ad8546443234dc56b14f91a5e25f90d08d1f3e7c3f4467b8cf6025c04a89b68cf72c6c0498a048ce71be45ee4645812a13d207dc19d2035002600480fa80030024000461d80121c22305c0090e0517762b985db817e057a2d5c5470d1e0b0a2d3c28d04221b82256c553095a3f3a27ace7f0fcd12fe05e80bf16bd0bbe14c82ee892f0a3c1c382111e5230e2246c4a509522fba22cc6a31c51))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9fa42dc55910b511e63a78f6f0b8a19b20ddc1bb204619b2119c3650da6203c119443f88f23b9c1ef843e918b196c05948c3a38232d2460c03f07cd22a609f9105073d14c62f18604856f14ac29882b721a9228612882530b9a0d347ae48998246395a443c7010ca21a442f982808de318cc3a58f7d09aa0d0c32686f10bca19aa38ac5ed1e050ae615c8103208d02661b380988dfb226424346079d0611e40b086f28a931d2c80d80b30bd61352075c74b114e03aa1dbcaaf055a2ae217bc4bb0d0d0b6e2a482b30c0e0b6c07c8685076d0b3608d82f71ac5097e12f87150599146639991bd02ae146437e4861a0d23dda1dcc57107710dc618d8aae856f0dc4379403d86fe158c832803c85070d2c1a882b705051a463a587012106149406545af887a16ba219c74b0866218423f83b10d223d3a075c74b09aa03ac31688870331177e4508f1e89cb177c27241cb8e9622a47bf86b703950b361b182cc917f3a248ac4433897610ca443c19d1fd519fe25c87668b5f15bc84243b38aa2139a17cc19d187d06ce0cc86e8809708541c982a506de0ecc12486350b5e076c780852b0096221c87481b305f219fa45ec1190f1e3abc17348bb8a9a46c245cc3e7000a000c2dc45ed8bda22de7768280847708ec27448b58c4a2f22459c6ff16ed22c637f8b9a915b1bfc53148698dfe21a2455c4a50c7122a63a58443114f163445341cb8d6206740cc81ca914f19342434293853e194414948a581262bf2450ce8b1ee9117622e89ee913f1be459f489d8df22d8a24ec6f91769004e24e801290070dcc841852511350a4e00c88030525205e5268981102e299a44dc74b077a18b437443118622084a199c3330fc9225e6b18af89127076c3a5901b016617ac0b1488983b609243a581630a4a19346de46ad8436222216ec351068e0b720acc1ab0d5a056416f48919f0e081a447c35b06ba26c2219c55b213e05ba0f5c3c9086503f60f580fd0501193e14e864f1aa522261cc8f4090fb1be452548718df22822436c6f9163d219e37c8a8084db1be45064235895215ac136409998a6026411a4863893a474a423c6f9147120de37c89ba8f9b1be44f447918df22bda3bfc6f916011ce60a387391c891dce4c78a81061228e2375c09723311b9e31890c283bb077428441b9854a06e234cc6ff10c5166e299859a8bb70a8c2ed4673884220da08ac351022916de1ac88668b5f0df43e6439580d60e52266c5b70999095e1ad825688db16bc236459b8a52166a2e8c5430b01096e1bf825a89ff3e044ea44e58e960de422181630a4e1b9431681990762447a235c35f06ba282222ecc53160d110e1bc81630dcd0eae37c8ba485df15ac2b68a64857b37a44ef426d8b021ca4127c097051a075211cc6f9161d087e37c8bda83af1be44fb41cb86f21a6437241c195c2025c5a141458886087a01ec1c1007a00e43534031805e00c2010c02110fa4712097c6bf1ce102967878c47049d01ae42281cb0f2204bc0dc806b028a1e4427f812f06de18dc257872b0cea029404f85fb0efe075c091884705de130c080826d1962093c09f8870828b1e44097814503730dbc0dc41458f2213fc035812f06de35741b783910ce60eac195813f0c6e18f41b785790de61bd435786490c3a19740a28151897615641ef84e4828b15e435185d11ab61174235823902a20af41aa8c59028a305a2e8c25108ce1742339c86d2359037e6a780df193d176e31b907c89ff1dcc097406b825e01ac83743dd85fa426a035c06b039704bc0c080d080d701ac097836f0f2206043208397076a061c197832b0c9218742df81db0bb501ae097836f0f2201ac0dcc1411ab901ae097836f0f223574097832b0afe1e441b783910ce6412c43f8579072e1bcc3268649027e04ec35783b1033619d425a81b90a1601ac21a84c303960f7430f41b98afe04bc1b78791072215e41cb86f30d5e19340cd8675096a126432483b1030e19cc0c0887f0c8213fc1fc81b9011a401c281853b0bb61bac444856d111e22448e98784912318e454d488f8c72264a444c979143628743e28a228bb71be44d28a2915622b4c56783630ada176a0dcc24d04a206e4438488786de422c1da48858df228a230ec39708fd02ee05d80b70c39220e37486e50ab6424a14bc2c71b1d012e14b821506de012a43fc021218a21f630b90de90f71a34542487981822882439c5bd1e790fde1fb85e50a1d21c61a880f70c3d21be260845e90db12942558ac690d7016402e903e83bb07742854865894a12a45c2484787f201aa3e7c5270a4a1f3c815850a826304c4423483d8bce082a412c61f05a9012e0258825049d001e00a80071d36148a3eaccb51a42038c70f4791854a04ba030d0010a11015e030805704150f561ea84308d5b06ac8928ea88d273b647ad850e8c7315b418f87f8849b094c2e4824c839743f41aa412f8afe072c0978e9f031a072c31e812f0dfe15e484182191e4a406c24283b10df22b141968334825f15fc31c818d0c72072c31e86ff10a63c942bc908309a23a6c80e812f0df22e944fb87c517b504be268814f0af212ec2ac85390882007c0978063207d18e60e5863d0af2420c37f885710c603040bd80d1044a1a8c3f08d7a866b180435641cb83960cd40ed86390d26218219ac57f0f22063437f886310d2) (ReplayFast.packedGroup 6 0xc0415688691fa212bc619431f863e145c32148f384421a6425287b50afe03544798869031a12f48ce86388f632f5c5d287b1161d1ab628a85410d5a13da485c7bf0f3116be2b485810fba3a240a4882d0c7205c45a38b4516860cf42d7490986b231ba483c6171105241652c89810f8a299a481c9ad1d8a2c22480c8310ad2260415e858090c7150c43143c18c060f0247fc6f9156123f637c8a5691f71be44c748538dfe214a47ccb470cfe0efa47bcb9d03da2de237ec39d0e961bd437e84870a4a18b437148f5833e406a18fc31f063923ce2b480128f3315a42c087dd1d12358c5cd8b3500262e7215ec7dd0fbe3a243998d6305790c7637f8798802714fc0094249872e0dcc124863503b61494441831c8ca73564329847e83d70fb40f547eb86fa18d429ec8830d2113fe29f919509fe280a255c53d0955075e37f81d68c5f15cc3f5455f8c5e157a453c3731e010ade1a482b6877315b41dc45978b2e229a025d1cd009510fe1df8b32842f0afc21f409f813e085a024c55d00910ce61ae8338903b0df487d430386a20c0a406c5430a7e26c2290c521103908b61ff850e8107020c8b3822d1019020e6f180831c4923c66fa8e491f6236da00dc0bf00351a862e286a091df15a42b68a68913304fc3534441a1222c5a1f0c57905ae05342c58c7712920f8417e844111310ae61a1907e8243048415c4173855a0c5c0b948ed8a8614fc4c247ed8fda2c247628af08fdb314c3f68bc901fe2dda15ec2bd173523ae8a6872a88bb11745e348e9a2a23b82473c6330a91239637c89a491c71be455243c58f5a0f1212fc2ad04bd1c262b4870884bf0c5c12f48d380763a0a347c68f1fe51ab65ef811b174904a62548a7282270cb41bb82b31fe21ab40948113003d221e35388d3110d23761bc88dc912f225c58548e18ca219c246fc36d11bb0cac78048db8a82150c4dd46eb8dd645f451948d9a3421812356c1530d59235e77281bd2111235614e8018914b025445248d3a25e3d7a468c7e904d91a6e2b4869a8c9713ac325439b87361742455c40f1cb5037e70c80df235920e62939054903f36fc2788e548347470c6fc8e63196a068c72147ed86ce150c0ad447b9ca213c46db443f872a10fc40f83bf024a03540c391cd0cf64734195836d1aba0ca4246828910b2289221fc81f087e04941df847b0a7e1dce254863888f701ac27281870df21dca21fc839103e0efc035832b071e15b41b683970af236f46ae84e50652061c379865b0c82192432686610512120405e87430ed63ddc436847b087e463c3f6856d09021cfc74487330fba1fa4113869c8fdb09b4132899089430a343f6431f8ada3c7c250831e91270a347bb4839903e0efc092806b112601ac8e68f2520de190437c88391471224e5198187130a0c24539432986da0ca241cca810f62297a40fc1e50dfe207a0eeced903b9207e41c881f077e224c03584e5060208e2449c4e510d120e609284e50f69207e0f2881f077e20e41ca86ff0f4e1a643d3876e90731e9c41c86990dfe1e9c8ce88aa907320e45ff481f824a1e9c3dac6ff103d0efe3da81251476224c56e83950dfe2cbc0c389bd0a860efc3ee8e891ac62cb4467c3250dc1224e3da8893137a150c3f487330fbe0efa465c4a90ba1224e3da86ff030e2cba42bc38d02361d623dac6f9024a215c46787b506560db46ae86e116c6061c1448aef017e129446547b5830e0cac8e68f2f06da072c27288891aba0a2444987b5097e234459d8adf017e12948d948d1871a046c312875909522d5a25fcaeb091a12fc8d947b58f6a272a467c32b1496061c4be84e5148e15a48e68a41095217443ef87330fd21b845154857824a233c42b82211e5e1bfc5a48b470c4a072c59a48cf89ca0882449c5430a7a272242bc6ff147d1ed64e48625137d1a5637c89ce86530ca477f42218dfe215a092c1250dfe08840c08b2e877f089c5984221830205ec4e083bf168612a411083950ad217443ef87330542224c5a642218afe088442b43bf83021e9c42b439b8f761fa20acc5991939049609281590dfe05ec1ca8569016619040c089d116f2150c429837d1efa1ed421e8b7682b3049437f817b03020562168c43d0f69074637c89dc82b32bc44e8830916f104960c086ff03a20dd4092848502b20e8c2be82d111260bce37c8ac485a3044419682a30356186442082d105e61a52107c3ef1036190c3208521073505661ba812502f6224c468883103ae083c14486990df2406c1138ac521c23b543ef832d0e660562107c89306ea0e8c0a78699075602cc80d80c1044e0e2c320864d0fba083c1df439b903a42020e8c181119d04960a782b3064204941cd8fe9184a0b9c0438f4903a2033a467c6ff02f615fc11088ce91a305ec0c0806b09ca233e34c876f8df21dba466c6f915a51ed646687b5044d233625280c109251ec61c5876c8abf12bc2af469d8df22c8a21fc9490d5e0ec4220843f0d3a306c054476f93ee0c24587476d851a08442b580c1094a3ddc3b7876d0a2e1ec411344ab89561602372c31916dd085e10b8fba84430de47be901b01660e8c0578379029e1d2c272864d077e058c11086e5229a231432c872a89971294265486390c6314a465d1b3139d23263208496918f194461647498d6e1ac40b2843e87330e6432890eb0e92)) (q (ReplayFast.packedGroup 6 0x4c4f142658ada120439f87330a861e140f688a4805b05bc0cb88031e4a1a6c07591cd06e60c940c383910dc2280c144802d04aa291c4be867f1489095637581290f0a261c0dcc97b046a2612094c7370e661c943ef810d02521602016c16f06e60e4414491cd01d60c940c38a030dc200b44018f250372264c25f80eb04aa12a4132867f15d109968e987e884ab19fc5ab41b9837219ec24688588373120474487dd0e7e1ccc50181b9099616020dcc3630fca1a3c7628b18832f05bc0cb81b91e4a035434d88cf04aa0a7c14980b5225e0c941c88f71118e0d5c1a381cd110a23942a1825b04ca1fa439987df044e2332132c54302921a744369115087a08dc19e87311d123b5c3c1816d09de0cda12dd0830a5e149438086b10ca2165c0b284c71b4a11f42e0848684ab05bc0cb81b9119e087c792869b01aa0afc12a8265094a09c41cd825a84e31294136c5430c71099634e868f11390956467821f01a23c9434d859704da1a5441b84a5017e12041468301045e3a241328871011a1f743208dbd003a149429786b102ca11f462b8565044e0a9c12a421f90ce23ec43e8309108d06e610f856d032e05bc0dc8701108a0a2c35580d504e20cbc46381c3059a12743e6877f094a0e6a166c2ad071a0b32138c56d11ca233425281ed07361dfa0dcc21f0ada05240cb816f072e03440dc82a71dd209c4240838f017a1cfc74487330fba088425285d10f9a20dc156828d18523f42110c8d10d3906e60b7821f0ada065c0dc822101aa41bc320827109020e3c05e87431d121dac3ee88930d3a0af646d822684e3227c34a889d18f21cfc39987e904b71be4577422191ca08840f6889e84431a3c37c8a98837305bc068821f032e0a940dc88e511c60d8c2a1856d09021cfc399815d011a356a10fc16f10ce15ac252819711f6087c370839b108d087e0b7832f11090706252839b12f1065e0c3816f857e087c37f81c1185e2254059901b0bd6065c0f28f250d5e06640b78221168e27043e28b3484430afc10f86ff0382065c0f280b3203617ac357819902de22542688395185e40747b8874b07460c7415f87bf044220c42c082270a362f443b389ee832f2254059901b0afe13b40cb80eb0ab6239c87081c7015e0b4a0cbcc2f112a065c47c89c0832f225441884ed185e23d42b480b30c82406c2f583a30e96065c12d86330f02058433b86bb01623b7c2e683d5016a40744278f710b02181c76487dd034e10ec76b808309262c1a12dc4ed0f7e096a0cbc89509da30bc47a80b3203617ac3a5863d06fa076c31a87bf05a2058407d8edf0b7e173480e8f591eaa20540d382a3032e10c455d425b90621c242c082218fbe1f8c39987250fda11744d6824f13d907060e08f250dfe087c075869b0b2e1d2c15f82210ca2420c3f583bd0d221bf4292862d10520dfc24c866d1062160414e87df0e66240c3f489988443070479286ff043e03ac34d81e5044220c412d8271168e19fc4e04271890218e439f87bf094a1ccc31e8b070fd227ba12dc2bf102e1a34533422183823c9437f821f01d6079416b915b0f7e46a42d78271147d070612d86ff043e08840f28395108a2b8451f8b35168a31e439f87330f5a1fa44e0906105ae185c0e08c751685088637f82ef043e0afc2bf85170442087c15f86ff04b60f843f583c50a8214fc22b82bd044d115e37f821f057e096c1f087eb078a150427690610c2e115a2a0c1ed1161115e252853f087a16043ee87df1d121eb422b8896878b12945318a310a7e218c04b858113021f7c1e2906087c328fc0f68b3484e315a412c8a63153a28c4254853f06c2084404b839b0b0226043ef827120c1096e12c86ff105a0bbc10f83e103ca0e5412d82d71efa18cc1a1816f1de224143208481071e1cfc3a187330ed6224c481425b87c20e540f282590dfe20b4068821f0f7e10cc8d48639057e241454e825a87c3087c2bf8221057e1bfc28b825905de087c2bf87bf07c20ebc2a084810e7e1eb40c690610216185c353808d045e31d4582454194c628c429f82348a2f23dc53243e18dfe087c3a582bf22b60df431a81c71106135429d890b12090ebe8d483af0f3246a4531823514610ebe8d4879914c90c763c0860702c212bc8a8857a85a717ac2be814f0e96156c2a482d3118a196430888ea85a3076c31a867711061aea12dc5790e963174830909304b60b443fb42f38b2e1d2c2b1837f20c2032c78682d18cb60eba110c2d70319087e10f8c2f203602cc11086990d561904324856b01821bfc17988f5063a0b4407d817b07aa075c2db8516863b035418e83ef10361ee438887cb0fc6458428a822685e701ac0bd876e85a3087c37f82f3185e08841d5838b0d3202cc32082d10a820f8228bc15f10d10f862b5876d044e08e43ee85db1dae11a443442d18d3215ac3d885db10d245bc16843d58bfe12bc1ea421f8d32087c1d087010ca2211435586ff07c20a74255831f8b2e0c7a255c0d50f6a12941d5838d0d5a215a1f0c6f90dfe2b121ccc2991d7d0c7e0e6832704fe0e6410d8646843f1a643da856d057e08842408e890fba1bfc28b831d0956087c18f806b04720c2418081d707c221a218fc31d0ada12043a18711017e0c7c06a45178f6a1a6411080d10dfe15b4240873f071e02fc252814911e601ac79282390756) (ReplayFast.packedGroup 6 0xe1c85b8ff28097004c01c838706b201ac545828f009501ae01c8013070e01ac8ad82d7146e29dc83080970c2e0a143b1878b0e8901ae147838706b2012e7f98e890f121c5a01cc187002601ac16b8039030e004c025806b83122f82025c013031229ac5e68b4b1e3e1d0c8ad8725049e2c3201cc0130312061c5ea40098e660d8c70a8195001100b6016897c80630304107402d8182261a011c811018202f454040138dfe0494011804b0026293401687a709ca0de447780310e0219441d086910be629941cc83c48063004c1df804b024a008c526802d09ca079479787a7115a12a40e5879311de16048e987dd0fbe00c48ad83ae80631eb4011804b002629347978a6713020324532402d824a008c02587b48047004c01c874b0046071c0ed86350c7a149429d9083077e00b40b1864d0dde179433584990c7100b63b9809c804700e402580230f4e00b437f87be805b00b484185250072008c1bc86e90e021d2c22185f10bca17cc2e9884503963cbc3d386ab074205a403584e102121a9c44391b91fda199c7a681e90062068a035c04b03ca01ac0b786ff15f101ae02581e50ada05a4025839b0dfe2402011c04b005a21140f290830a4a1c043558039002601ac056809d10ca025c094837f20c2226c30b816f00462dc2056c06b009600b442281e50ca200e400982d7015a1fa43988e891ac603cc24c84a50dfa2dc2079c03905ae02b4035856d073502b60258013015900b601c804b00260efc08387a71e5e072c10b802d02121a9c046810d045e03cc584862515f100b6025802d021b12a445886ff1169041e00983bf0ff21cfc3998039009601ac18087e9013a0b5c056c6ff13a102760258013116501ae02580130dfe2bc201cc1690096004c429803906ea01ac32890d5062101ae01c804b00260efc086804b0ff2004c429856d00d6075c74f88690a7e18e2035ce890fba174201cc0130096214c0b4806b0e0219448418845074243542968525025204241bb8167013a3fb47a6810706aa086c0568037007600e4190839f22f245ac7844107860614da04ec06b108a012c00988530d32129405f8129210614941bb810902ce02340f2852d0e021aac1d086510ada0714083811306260cb4190813b21c245dc76a81bd013a45e4170904905560a2417a823f07120eaa089c377021244e41a882b3056a1cf4870829d11ad041e02581290026214c0e28169022a0c840898106822b012c37f84aa820f0234009804b10a6129405f812906ee15b40b481071e2a0454159873d09560a241c4823e8253012c8e3406b809601ac086c4a50d3101ae0258013077e1fe474487dd10a615b403581d702120ddc086808d02ce14ec2c0410d809608bc079823880d7004c13683be8097061c09281d1239a004c02584e51e5e0ca4444832b11ba280c0f18217077e0a24035821f146a1bac086406b94061a6c035819722fa04a4722406b8d1e132c016404b83a204940098221009601ac516404b844207441b98013044e0efc025829b151d089e0e891cd002621943fc8e890fba15b431c85d109fe2032110c12503a20dcc8e68013044225fc5288a4f061238ac1df86170a7908860e891cd002621941b98221044e0efc4228691170e27641388b8c844f0a3405e830123662752110c56d03a24734009886506e608841df86911106185c1cd89d705a22752110c68f0602275210fc7f91d121f741138a9483a3049400981d106da0ca419588df1aba1b841df821f05121fe41c7873f1d121ccc3ee822109060af404988e483a30e5c00981d105a60bbc77488fe85df004c3c842d38026049447e87e90e623a243fc83bf108a03546b182d30df22dd2169c013064a231c0e688fe80d7233c0354125802630bc09242d1812e008a166d1711609073e830862306fe0a7412a82610c9e073c2fe8890804714fc63a8023044d099618a8908821b0434394822683730ab40dc42558aba24ca124cd731a6a13c46b6416f871a046c0b74235817e03bc80f816c838339fc3c241b984221ce20b7c4f70a2a1d62009c013030205ba0cbc69b130e07044bd402d940618e2009c16f030e05bc0cb91cd002606e415f802d00d623b4124898b130e25ec4c28845046a25f2124c2bf02de065c016806b0026473437588ed03721e1412487330fbe089c521884514f909260b7802d057e065c03580130492473437588ed03721f141328a7d086629ea0dcc013057e05bc0cb802d00d6061c8e681b904aa25f41b9829b12f1095637588ed0ad21e1439987df044e232c53941b98dd623b412a81b904cb1e143dd822684ab23b42b48a35051a0952124ca2f0612296a009c16f030e065c0168249002615b40b791cd06e6099426582cd108a41bc4df89c7138a190405f83c318f10b364e5829b134109961248013057e05bc035816f239a099439987df0e623a241b18543059a211483784330c820b4463c87c516b90b4659c85dd16750b362b691cd091a1602124c01302de09241b981ed137e0a6c4cb4249857e05bc03591cd049109c64838e2a8493150c2b681ed114a1e1439987df044e16042548bac802705bc0c382bf02de004c035c06b0491004e2b684810e7e1ccc0b791cd002609942658271083e14ec31c42718cf608bc4db42658a861e1411b87e91d8a19ec2198b18802709942b681ed13ca))) (q (q (ReplayFast.packedGroup 6 0x12922aec32b0df60c522a3c6fb0951150e1fd84011079150678f831e8a7f1bec169453d846a3c7c138442d885a00d41f44537817a0e3c72291351125004e009912686e3004c1b843b780260eda28bc01315ad1456009859289ff004c89f44f780264402277c01321ed13860098c30899f004c3bb44cb80262bb225fc013149112ae0098b6a8953004c5fe44a58026285a24ec01317e1124e0098b3c891b004c4f3448780262dca241c013175d11f60098ba888c7004c5d1445780262eea224c01317d5110e0098bf48877004c541441f80262eda1f0c01317b10f660098b64878b004c60443c38026284a1dfc01317b90ef60098c0a875f004c53843ab802626321cfc01314ed0e6e0098a5c8733004c52a4395802629aa1bfc01317c10de60098bcc86ef004c5e1436d80262bd21b2c01317110d060098b92867f004c5bf433d80262e5a19bc01315fd0cae0098b2a8653004c51b431f80262c8218ec01316390c560098b0c8613004c592430380262aba180c01315450bd60098a9685e7004c55c42ef80262b6a170c01313710b4e00989f485a3004c4fe42c38026281a160c01313b50af60098ad4856b004c4d142ab80262b3214dc013180d0a160098a0a84ff004c5d9427180262f52136c01315a1099e0098b5884c7004c4e6425580262d9a11cc01316c108d60098b4a8467004c53f422f80262e3a113c013151508960098bec8443004c5f3421f80262f8a10ec01316a1085e0098b14842727dc04a8bce841f1a8c34141e98c62444a0ebc0ab0ee107460e88991012e26720e8c093012a2a4a0e7c3430f4506b61518637035906fe617901c832f0a8c40c91311d5101960098065022504be0978a530d12295a097c68b10f50496092812e829b062401c41258d0a1b0435f8e72821b004c5868be1179a1e1c5a54039802600f434b817b029a044c01c8313108a06847928197024a04320cbc013161a2dfc5358be117462f545a58361042205241c686d3055a0d0463c414d807200f434b814d0ac6226483081970976118c34341978ac63174849837f200a032c01e8697007204ec83085c50d4a13040a681ce82cf15e41d086f704fe08741d8410b88ce4032024c8c30092398c20a8e48809310648da4039802600f434b8197007a1a5c01c80490216004c0b3410b8af20534351855d021612ec63b84db0b96028c2cd4049802601240b3c58b220238ea024c579029a1a8c2ae810b097631dc02483d9097a136c05187f7200e059a01cc03d0d2e06fc09e8038837f00f434b81bf20c2188c62e85c506fe158c01e8697029a050c08590930d4a032c26081cf9cae1a1a0e2cc971c0e039467b41bf826a00e635385790d8e00e20d0c013034106f60098a2683470b8c45b41979e4a43da0cac01306e22b0a0b9c013159105be0098bc3051e2d420b5c01317860c6c5c14113830e044a0b1c013158504a67cc80b08227062408941159c461b347044113822605ec1bd803d0d2e053410985791e4a0a6432886f7100e43ba089c013007a1a5c0bd915b02263f24053822521f206fc88086a3027a3c9487b87ee8227004c8ad817b007a1a5c79290f7022a044c08d828f024b1bec04ec013172e2eec603809d1211046e00986fb16d504560098f2521ee15e45a58b7f17c22f345358ba3017a1b4c1b28149071e0ab45ea843d093e4244237862f0e7e1d0435587070ef6098a089c013021b1bec545403d802600f4032c18900c900f60c4803c82131b247394107817e05ca01ec013007a006c0848b73020e004c0a686fb172e0dfc44a82d70622420c52a8b89171e2bd42b3811b012e127c14882348213004c01e801b030e2dfc37d8115172d00f60c381090df600f2084c10902f60432084c01300362b0c064c65107420a7418f40398ac6053462e90612126118c01c403d82f6042400980c90226004c87b801b06fe00f409282d70d2231742cc858d0d4a073c5134125802600f41bf82d70d221c0462e85990b1a1aac352911d039e2ae2064c01301922a2c5f08b2b07120c6c61c87891d12454c60341158ac60dfc44d4113977607b4545410d80262e8c0f68a6a82130dec00d814d062103261bf85631136006e0c4801300360324032843e819305ec0c380c9003602b4009902c8193006c08480ad0191042600d80ad00262bd452a8b971fe60b5c3a18b890e4a093c5c74107830e2dfa079c01300ca2dfa064c01322b62e5a056c01300c9006e0bd801a80733cd40cc401b80721bec00d409da2aa1e2200dc1890035012e1468b048037061c0098039169629ac00d8b0d00962f64009868b051a08440b58bcd097a2f0c1c780bd02920d943698ff303da1cfc3a1874117463f443b587110f960e745618327067e099c08c86ab0ffe2f52025c0130d162d2c586828d042205ac5e68561071e15c40a491490a8e12e4108868b06ca1b4c3b187c104663f444118ea5099e185c160843b07924464118401b802600e43458b4b14d602f42b8837b00962f641128255179a02347f9854b0e7e1d0c40787250e220b0c30b8bd503aa436400d8c310c82217c5e1404b80262d2c535857102924524009854709721a2c3e0880f10463a9426785ab01f2112487c8bcc80730624009804b00722dac0098a4903da2cf48ad82d715da2d640688b610522127c05f82f280970624025406b851e) (ReplayFast.packedGroup 6 0x186c7448ed70f8e099c0b680110232087418683ef0a42190a1b9c6fb04690a2e1b9839082a30b0424681ed0755044e0c38113072e0a2c774830082270e5c1b782a5072206047748d5d027e044c01886d905e60964130836f054a357418983971dd202b41c581bd06060aec83d87c50432035415e81510c39044e0568113072e3ba415a42bf86c61b5a15dc2b5060609b43ab82aa84bb06f405f826c841f018c7f2409d825a1acc15d8f8d041d00c6018809d057e02b4289837d0c6a044c2bf82a504ba474440e834d076a1a1418982b506060edc86982bc8aff00c404e82bf015a144c08986230afe0a2427082151039188e311833f06ba0b02311c35906c60b4a2bfc09d057e02b4289811309ff13fc18182f305560ad40b1857f0fc9144e05682f5055616dc0c382b505e60c0c0c081bd071a1d5c13642bf806247342b28031013a0afc8e6818c890706f48a9826c857f4734056814d057e239c3c08685056a0c0c15e884b05e50afe8e68162813b00c404e82bf185e05ec31e91cd02ae068405688e70166406c7be878102b6424c320867706ae1a143ca83a90d761e2c2688733016a160424b833706da0b844258308857f00c404e91cd0acd09862f98261097d0276056809d03c7061c0a6409d806202740c6832f054e078a130c0c10465076e1be86350546071c0ed85250ab622820d6c329051a12fa07ec0fd051a0cdc18b836c81fb124c18b843e813b00c40c0809d057e053407e837904e2097c1698095046e1cdc3d790710c2e152207ec157185e02cc32080fd09060b0c24e82670f8a030422184970ab6144c18e40fd81661934617857d0e960afc07e808d0b260df431a81db0546098445040fd81fa123413f84930a9a127c14780c1038103f680d86ab035a099407e878b093e1ccc8ab8284835b0a3c0d0826306fa1f1413083d881fb099445e878c813b06040568365045e0cfc0a682c1012a455c39b8c2f0e4a10fc2cd81d480630bbc3118031015a0cf2018c15706fe115c04e822706fe0afc0a684a50f8a0f1431c82650f161ccc8ab84a90b1208943c787250f121de4156838502ae15f414d84a300620cac049819501de12ac05a829d0ca203f2018c37f057e053425287c5078a18e4132878b0e66455c2548589053615f41d182250f121f1c76b814f035a30bc2558031077a049c00384d31291162625780790b1100c62b780308c730dfc1478c2f0955027622b81ed077a027414788450955027615f809c8c470bbc22b832f054e060411380ad067a07b41de8845015a0cf418b8227095602f437080d106560a346a34611839e09f2303c271018208d204bc593012e0c722f9c0bd017e08e228cc14706b2024c28c45ed8646310211bc0ad046e0cfa2edc2991dc503ce2b2852506fe0b4c1b580f308c602b419f85db21063c9423a83e104e208d41df86410ab203042b785ec8bb719fc79283be81e70b941bf82d306d614948418235071603cc1df825f0ab20de42ed8395222a09c22edc2d306f20254292908306fe406c05984d104e2043435a86af0c9202d480e849f01623d4c27a828903d2138212fc0ad02b503ce16985db0be615641f0825f01e517ce2929083046a09c4060856f016619041bf836b0bdb057c1bc45db872a07b407945d3887a127c22a456b8bda3f12291d18b0a4615ac65945d18d1a28422e6c0ad029a44ea2dbc14d02ae058c15a829118960e241c381bd185e0c0204bc09701260b0a2d7c2230b26024c4fc45ab83ce19ba157c2af0ff90b362c982cd012627b2157c821007e473a0dacd191cba114c7204037806e06d4157459b887e0a3c19f4593812a025c170458b851a0bd22c0c43f04c63b141ec415b867e0b4c23187c507c103fe1ae915702b60d9407f84428aff3aac484457b856a0254155456b881a32f2291c419115513c66fb8e0309e2369a27ec34321e50d4e1a984fc813f0b8c78183fb013e000c291456980763c821b8c7f5193d0d0664f8e170822388a19ad18910550b8619a897b03060b8219ac37113760cd44d48f2f039613944da89ab0c4a26da19ac335135a0b8444089a7051e0e241ac831b06820ea21b8c3350df626b21a0c7891d12454c4d9433583160b82134c29f054e0c02118c38f017a21847f941c3860203041364157815a055a0cac733051e0d740a380931ea2146419e4157832a162c0e1872109de065401c856906e203242b585930b020a3c1ae80c102ae15ec15185db043205ac25180ef031a02340f480fa82af1d843988721012608447a88c370462055c07782c509320d04378833c838713bc79281e5032a0c4c01c856906e203242b585930b020a3c1c38e890ed23b5c7f9857f1dbe406c05988f5016a1904324889304d206740e183d5066a05ac40d831e8b270a3c1ae80950fca1cdc39281d50b170c6c117458186360d922bfc31b073115ee18d836c832b13bc056833f00720b4c2b381951e4a0efc33f83e106c615fc35886b70b0215ec3db80eb0c921ccc1bf80fb0fca3d443f38379062a02340b282a32225160605985668af713bc056803905a6159c76f8f25077e15ec05a833f06c619043248271033e03ec40d815f02d60f541bc457fa036159a2bdc4ef0af63c940f2457b8ade09c22b6c039031915ae18d843e8ad30c6c16044ef815a13ba2b3c18d0acb02b40a645638a7e)) (q (ReplayFast.packedGroup 6 0xa9e0c18a32854b11e400e4269831602860c082a7054a0bd41e981bd04d202f41088289075a061c0508f3105690f4e15d91cd054e0bba15dc181054a061c05783d3053e0a9c06883ef1de609a405681bd071e0aea1f7c0690b26190432d866119a6333422783cb093e267c510853715290f4e0c582a705550f2e54f849f15410ede1e583b714cd0f2e21d818913120f2c4578a74879710ec1e5828f110229121e5d1570e6e1c9404a843b110229140ea8a7a876f062c21d436986d60da417043af94362aac4ca835515590e564c0809514c50e1601a837286ef11d4870437191022d8a1b7c6fb14190d5604a80bf093e03b439087231d121ccc199c33321210d0601a834107c90d3e7308e6903be393a1a0c5510b610ce623d8e40866b17342554311880a17e216ac40507e5026620d8098856f105c04c4277894e0262123c4a3013108de20a80988443104c04c421f88220262107c40f013107de206809883d3102c04c41e1881202620efc4070131073620c8098806f0dd401b4177a2ae08da0b3c65102cd05d680683348037096400d414b854607a2090c5c10859045e1a782b6802312f4008410f985e0c42081c291067103de7e991cb0091031e2e088c0814f02641b881e70681022624a851d092101867c684bb00c1021e37481f70dc502060f2907501a901a60348879143101a605e80bf1541005e1bf83950fce3e7c29e40158082318c776841d091207842e785f503be052c03480810e5600541f5808700ca005c76c8121003e022407b80a7100a031a07bc041002a173c1f58c630bea077c776841d0296020407b872a818f14e40bb80d0802f318c2fa806901ee029c0a18103021e031c04484d9002e045a053c13502ea029c2a8811782260632053c4e72016029a07bc4bb1f71021e00a85cf00820fac63185f503be3bb420e848902960204395806918ae428c0568175002e021c053cf0509b5021e4138fb8802b3bb420e80150ac2029c04380ac814f078c00ac5cf00823bb420e801518ae02b47ab8087802e161a00ac04118c63bb41e985f503be107424481e1029602040e2872b035603dc00a80870112045c05388390c56091c3408355194a11f40ab40a7883a1cac2fa8069014e07342828142839b117c29c82d50aa60dbc8bd818c81ef17d40ef841d0e5601a406680cf039a0882053c41d1f721caa040c04118c617d403485cf043e020400f8367014e440c07b84710e0a3b7207bc4c3098a083c38640a78082087c1b3846108e601a4040801f0bea173c053880918ae1d347fb80ad20ee03dc0bf820f098a09dc31d43679ebe01947a940178bea01a400b421f8082318c0a585f503be3bb420e80de838b071410f8c8286b30a448d24049809210e404c42ff9fa6150a168c3ef013109ce14d82318df609c20b6c16d0955089643781648443060c0c084ee843f03a40718d06843b10dc291809882f3053c29c808902f1085e650809882d70f2c04c40ff89f6146c27c40c5830e0b8204cc0ff01320ddc06288af1779031604c80ff04e60ddc2bb86f5177e19040b580c5043a2f141b585dd042d08760b580ff01320ddc10e8577008a09cc3cb82ff0709087607f8099115e0dda10bc18314c105ce31b84b11f29055604a90708133062c0b580c502aa024c1b380990e7e1ccc3f387e5044a473410f4099831605cc0c083af044231e478f8099019208720ddc38d222905c60dd8cea82d7061c07f818906ed0556089821681ff03fc45780ff05a205c404c816b046205541ac91570e6e1c9404a828f03aa1bec5f4415581fe413c04a815501fe15dc1ce8045070b013437a423182e202640aa80ff0aee0e7437a86fb17ca413c02283b7009905c61ae8385063205c414783a90f161ccc8ab82310df62f92118c35d070a0c640b8828f07521e2c399915701fe05540b586d9209e011411883b7009a02cc5374171863205ac07f8b4f22ae1ccc37d878b16a61c2c0b843598df62d4a0b7c6270c9219c20b5c88101ff02b41d2814d0a2a031407f82910df6089401880eb0672112207fc6fb044a085c0628521074a149c0b7837d0a2a0d6405681c71efa05ac29d855b09ba03fa293c0ad0fd514861c38389043a30bc1d741098a421af408445219ce21b0c73d449387c60fa44698c3a88fb149c7ef43d78aea0f5a1dbc5af18910b460c480c484630d741d2821f17ca2d3c14780bd0aee413c588821104d60264792847503ca1904118426b87120c6445f8fac82e3413c57140c585a203140c18982818b27ec0b88099115e27e444089c31e3e03143a189ff0e4a0eda0b8c881138615dc23a864113f6062c4f5826b0df626bc82789fe818b0e3c2b980c502e23a243c487430e221c9439f87ad0aee22bc4fc90d9208619044d78ef30dea27ac1a6828f1336075413282a3011a3aa44e943b7a09e093c1704397887a18ba04cc0991732062c23e409981321bec5d5409981320e5c4f0409988fa15540e38afb11022cdc10882911d320edc5d38c4b0132421c5b643b788fa12c423e86fb008a2eaa1cbc18908f900e6197832d00710dce1f38b0307c90c3631f866c84ab0dcc0b6c16d0926044c26581870472098c2a7818104c612fc3548e4482db060425f839704d21a2c79282390be609541dc8113030e0c941c884cb04c60d140498f510cfe041439883d90c2e) (ReplayFast.packedGroup 6 0x2a34034904f0aee21dc8a088011ec9017e0d28173000e017c7a680a4834b00cc06284b302e604e470c4173818a001c01984b300b203440348e19028235f42fd880b084e143c0f28249034a03140b98a8c834b001c0628189093201144408063051e0f2a0d0c277048e1272052c0c5115e001c06280f9031200cc2598059151a413c03480d100c60a3c1e58a9f034a264a02cc881018900ce01980e101ce029402c80071d66333a019c0a50066016400382891d660362052c03300b20a2405287d482f70b8c39540a581d2039c64340338066001c0628059014905e61d387548113038c8b68d1308460222052d16d0b06420c068408983d23462019c0071d66031407c818900b2022414484b100662a340bd856b0b4a074407e4033818a12c40038eb301f2062402c8089014a413c019865902f207b40d041798cc63acc8c0879d111a01a406e4033818a413c0038eb302820a2412891810f3a05e4034813d01ba0944019837504a60d44158408981123acc0e34089811206b4258828904a23bbc8978d5a83db1f241a185da838f0a2485a87a100b605ec12881ad89623c3a0bdc289151a0a0425881d10099029605280c50aa2016407c8189000e05ec0448881038e06860348ccf00c60a3c54f8095132505ee25880c482f3223410a8610814b0314003888101a1018e55f8999143e2b145598abd06d606ea02cc0c50312001c02c871d00b2001c89780c509620a24062805903123dc40038f4d00c6029410e863702e619c42e08530814b00bc8884059818a062400380a5028200bc03d80ab09620164440806880b3016402d8d711a86357c69b824705d22ada0b6cd711ade07dc6ba40dd9ad235bc0f08d74814b05b40628189000e029405584b11c31029603480dd05121c5470c84b110fe02bc10a80a5141e0d0c6568cb303c232f432e86630c420cea0b6c0c5031232440748d71096202ac0b681719ad20adc0f48d750ea635ba0b6c4290fb216347818d75043e35ba052c21508ce02940558343141d03f66928d1303c2346207cc18b018b031409f80cf02e203e407e8031018a001c05686d902260a24766813d068e211438088d502f2438489783c081fb0e4c1448d5d0e02231c32883470ca903e60b88031018a03e4067811302f602b436c816d01fa0a34170836d066e1a2c15682be82f7061c06741718512033c062817102f60e4409a83450bd905ee0bd828d0512033c056828b02d905c60bd828d0512033c145832502e20c020bdc289019e001c0c3828b018a03e4089832905c20cac04d87311d12150415284ca818b033c06280ad035a096401886d902da05ec18182f303da211428b417b819e02b4062825900621b640b68113000e0a240c381510456001c0678259015a031401886d902da061c0bd8151815a054442283c282f7033c19780ad018a096401886d902da0a240d6800701263d443988e89108a420c328870101aa14b429284791ac605ec27382bd0341096606280ad019e0a24145816d0192033c05680c50512061c145816d064a044c15a822b02e321140b8422b815a0db442290830ca21c0406a852d0a4a11e433f84e7061106b605680cf0226001c19484bf073206f419788a7030e089c1d58f5101261cd43ba83610d16041411580c905960e6a062c0cf0226001c12c81ad051a150439f80c5051a033c08980ad06da0d8c0038259035a02f42c5832f05121ccc4078ec50fca0c2418e91cd06563bec3f3808d05f2050c038868b0dba357430b80d1068a0d1c47491411f76411c26b885a85f3034409c8d5a857b19fc15e83b720be07b420f41db85a619fc1f04179822605e406a814f015a001c0ed836d06520b840f683370b2e0c7c1fd82d1017e0a9426580d11fe6323439f80e31ec10a9606482f483b7044c0bc80d5029e02b40038289051a05b40b8815101263d443988e8902f6068434583171aba194415282b91a1d068606a80ad05e61a2c6ae87010ca209fc17f82b908f20b4468f417b8732358c2434171822605e40a780ad000e0a240648303056a1a2c04981051aba1c04328822b057211e40b8417981aa02b4003833d0656089c0f6828d08ae12ac06482ee829f00f434b4119a25e1caa07fc37520f103ce17c864908e9033e0038566811322045464007830630bc0c080ad034213842cd800704aa12ac018837d03b63b7c7be901d06cd001e6178181015a166c0bd84e103420a2414782d3000e079433f83e10afa0e8c0a7815b06f216240c0837f0d1603cc0bd82d30cfe0f840ab80ad0c0e09c416882470ade0e8c2be86f30dea1aac32080890f721f2c38780ff09e61b4408c84b70bee0b9c0bc88a900ae033a0adc1770e621bd476b8641218209c20a7c6350a91001e1d184d1000e40747928127015a053c018815b0db212ec07984d30d0d05b60b6843e87a715d44a443ad88fa009a159ceed04050ac6158859911b10a9e0e5800b874a1bec00584a9006202b48ad8f2501d60d9416181e50cfe110a005c183209e1bec53c818908d622045ad80bd051e0e1c5f980d122a63a243c483a9159e0c4c18c831b0d9e1b141518bb1171621fc6ab8d51073a165c35886d50566002a0e5c31d03961e24744888115ca0a9c1c3844083970c741d6888115ca0e1c0e583a90312223a0e5c6fb163e0c6418d8afd03962bca1d6c88106b1)))) (q (q (q (ReplayFast.packedGroup 6 0x35dc0c28dfc8383322c6a481e91a9506fe6538e2d03d238ba0d3c0230df620b20d0ce4f1cc207a4661419f9c8632d40f48e54832b07b470b415f83962c120adc8c109b2005e2c68017001a3c0a0abccbf041e3972094c2b71ad2035c689411b8ba22772087ce6d1cba087c65f4103997e03ee72582b71cd9030665f8e4b03d2397203fc2371c95005e2c783df0889004e7098e1f046e327a008d13b00220544009807f034202b4067818d02063b7c11180b50252153404a864503820cf2009c013031a3b7c008901d1ea6055c00b8151035e01fc3a581a101f6040c0a58223021e04a2009c011035e194437e4011819e055c0568151002e0d7489d815b02be040c12380110f160ea40098f25016623d41ea822a8023054400b80ad02ae44ec0ad80cf02be040c24c80c1048e1ccc762811b06121bec267801082371ccc06780ad002e054428c8f510b0203ac19a40c186da10fc0608f75092e1e2c32086fd0329040e0a88017015a055c067815f02060db421f809301821c9c7ba4103819e055c0a8801706ba067c1d483870996046c08180eb07b1067e0a88017015a055c067815f0f121e2c3c78e890e661c948a98ec5033e0c2437d80eb0655067e067801702a2024c28c80ef221612fa0afc239063e08f4117415ba276063476f901d02b6067c0af863d04e5067e1518d67034e406c88886b9033e08720afc0cf20361ae40cf815f03c9056e10c901b0d7206740cf83d4802f054400b913b046a063479283bf073a09c4067857d016623d40ad822b06f2157c0afc2d11c2d005e88786610cbe196c3248641073a44ec3038f25077e09c42b780ad067e188c0a881db02be03ac1bc81bf0de6406c741808d002d06fe075837f0c0e09c479280cf033a1d241ef808d002e13d447a8431048d0546125857d02a209242468edf04a60b8423a81bf0ac608ac31e8f5302960ad2129c253015a0b02129c25304c6092424682851e4a0f0c0a882d3018209641d580b302ae232212cc35b02ae01aa129c28502a20b4c61783ab06360e24451424b82a20632124c2e5006214fc0a8c181049609240a8424b849606041d5424b84921234131838b015a0b04156814900621b4c08982e11fa21cfc63c8284849309140c084a50226092406482b484930eac14280bf05c209a413180d1051a165416182b5064641446a383470d9e1b142638d511aae18040ce424584d20a2a121c093047d090670e86db1c3508f67ba85190f1508c61e78e4483db327c0f48e12838f388c70981e11c2d070e1bc849f04e106be01084b4835b025c05782bb018a060413087fa82ef068467c407f835a015c056807f035e08ba03fc057035a03140bb87330f1602b4311807f093e09c4132827f20be08e41c381c280ff06340d68057018a05dc399878b015a188c2a68095038202d40d7827104ca09fc82f807f0387055c1d441af80f205dc39b87af0a9a025430180210ba60f2402441ad86f206b41488128835b055c1bc8057015a06b482f8267070e0d941ae83a90f16146409441ad86f2019637d803080af01940b1806500ae0aac0ab8021056a043e0568623018a043c3f280951c0e341c0c68733015e02ac1208243047a1e2c14c8f5900fe0ea202bc0ad00ae06b40d7849f04d906be0188379058612a4094810301d6110a0d6c231093e1bec1bc4129854e0de2032c269018a044c0324057845e127c1b2402180ae12cc0898269004212bc094828b0a2504a602b84b3022606b42578021030e060404b849904ba03bc39187ad038d015e259856500ad043e05685b70626188c04a87e50e6e1ccc392878b01de0ea405a81c307120e0c3288c2f0bb60ca202bc4b3095e00842bd8056821b0c542db837880af12cc01081ad095e015a03fcedf0f29015e0568623093213fc155830302c60ad43f2854d0e62070474480b51dbe120a010c4b3095e008402b810f00fe1b640188157012e02bc0d6832719ee069c0c6407f80ae008425984af02ae04a403f810c825312cc08780572275043e02b84b30ac901fe2ae811b1eea1e2c3c787630e4a01fc2d3854680ff12a4127829a80af09a402b8629035a09a401084af015e12cc04b860319fa015c19186cf19ed015e1348021035a12cc257805700cb02bc04b8cfa80af12cc01886d904d2008430181ad095e05f402b88450ca21c04870859f0619015e06882611a9d00862598113004100e60cd812880430a8c257802100fe043c03c84b3035a0a8c03281ed016a015c0188603095e1264242820b007206ba0f6c0790966015c151860303da01941248485041507b603f82a3095e0084087407f80ae0a8c30184af06f607b403c8245096606b40c6824902ae01fa124c13b05cd09161bd83470546091412580ab040e19b42f788d51dd507b605a84b3035a0dec02b8031095e12640d7c6d90ac619142a3837880af0a8c30184af0966015c1bd8065016607b40a581af049209ec899820683db12cc032822b0165015e151860303da015c059822b049306bc24d405783da0a5430180b3203a3a6c1518659104a0c9c02b422b8c9203ea0f6c4b300cb01940c641c785ea0aac136904305dd06b625980c4834b136c8b441738aa20f748e740a5903e39aa02cc059018a06240038033014a12b438e405f858a365a02cc0c5006612cc02f80c5000e00cc70c814100b2) (ReplayFast.packedGroup 6 0x6404f806501420a4c89782191ee203140648391068e096c04b81af00ae05da005c0b3003202b403280a100621b64005839907360c5c34580250ca200746de84790a5a14940568065014203144548e0c8017019400480310db2002c05980190726027c05680a1004a194400e8dbd20de19c4870859f0a5a149429780d50c7e08ac0a888a9076a0d1c15c80111e4e091a005c03d0126002a01ec031007a0a6a049c09f063e024c03280b304660024056822f0032028434581050c2e2382059c18100c900660328181016603b406780c5013e0ca40688261046616541cf80ad01da1b6403280a107321a2c6aa86a3013e0ca40c3801902a213d40de8589048d03b601882e5007a03b2067c0ad021a12fc36c817d006102ce0b480d100ca02842f980c51a9d00f601e8064813f044c032c0ad029a06340a6817d00ca00c436c86d308c603c43118151019e0094617810d0c0e09c41c580ef013e0de40e18644813f0a8c0598649203617ac1d1857d0db2162431b809f022e4384083406580ca15b2083cf6f020d045e093903e820f11fc47a824105a20792078c14d02c60634032c17d00c903be018854f067e118c11a81b9062903b6113817d08ad03ae1db91090fcd032e261802681372a340094091810611440af408f9c9e39840f08e7080d738bc025ce610d9a396a021c00903061baa00dc593162e024c50040198126002e11581508013002444080ad001600c436c8025035e156432881690932078c0a8818d053e044c6de8845003a14b406a8011068e22a46ae4011910203140188019016a3a8c18f836d020e0cda005c009110206bc3288169015a078c008829f07220d1c15c825a801300240c480210036002c0f2804305a200243de80bf02d203446b740438036002c0f28571001200843de816901a212c424c80430712012c5008b5506ba02f4147806b047e03c4189809300da2c5c56582a3022e0702025c499001212c400d800b03ca010c01087bd02d203442bb804b138e02548ab87311d12358c59d8475009a413c37d8b6280970e242b884b10042126405e828f059e08fc078859300da413c4cf8a0d05460d7c0e0806b0626045a021c169168a20b45e389ef1fe6153439f84a10e662c1c150904f17ad002e00d816900120344258802109323c94021800b168a20b45e389ef012a15342508b07209e2f5c15086450e621cdc1448e890e4a1ebc24080ed0a3a01b422a83c902e202ac6ad400b8016012c4e38b3b22ae0c6439986fb0f162d8c385904f15cd012e05e828f059e27940258593209e0dba025c28f017a0e240a4823f01de147c38986fb04ae283482782e080172eb45008b5506ba02f4147826b0422002c58b404380123c9425884990ae602fc021838922a63a243c4804b011e0a3c11f809113c60c642ef82a68123024c153408f96720c6438582a68097010c37d80090aee02fc24c843d08de1ad435791530e861c442b990d90c821bd41a1804b0e7e1ccc8ab87250712273c147824f047e0b8404689a505460242025c5550365010e0048f25003612c404780431686270459a8b4d071a13943ab8b2e808702fc2b9801b001212c424c838f00862f3c827804b059a08fa021cf1f0e861c4439f87ad017e15cc00d80090aee12c40108499087a0e5c428848f0c821ad437a834301361554021409b887a27dc109854d06aa07a422a408f817e15cc0048f25003605a406885770962052424c86d30db2026c4e089ed1e3e10f42a5859d072e1cfc38f82e10c8212dc04781dd1c4d026e36c80091e4a006c258836b0a9e026c5a181bb1669026e05f857300123c9400d816901a215dc258838f1e3e08c488a873f160a1ccc0ae808d011e024480c86f50d6a1abc32e864901623d940a586e7066102462bb8343069a073c12686270cb20ec4377408f82d20a8c03140438e96032a00dc18b0013031405681e3001200840128169093205447de8113035a09a42f980d1003615646a48c271d46116c18f82f70e060bd4168832f05fe352a004c02502d20f24004811301d60632004c025093206bc223801b0da617cc1e484c902920314075815106d2153c75180ad09ea0c7c265836d1df20244047838f1e3e0fc439f80430e66203c004809b0f3613341e885b30db903ae63b814e803717cc0128499006203ac792832b09560ef41dc828d071e006c1218150822f168c0108f0f0fb21fc4106410d8956095421f403d81420a2a012c239004a1b6413480c5015a13dc22c4025804a00c401e915b048a004201ec031007a0094467837e804b0924018803d02fe00941e280d506fe12e413481a909ee0cf41e3818702a100961ce859702fe08f4056874b022e1bf432880d104c2092c12982590c6618b40cc865b033a1bcc29680251e16184c395828b00f2043212cc67520c20284008425387f605b2125c65f0cae41841458010849300c401081af0492473416b8010849305fc018803d0b2e0fec06a837f053609a40d482d109ee1a8c730403d806205fc1d28011007a07920bfc17f1e4a00c20bfc0ad0db205fc2bc908304d21a8c27b823d01a203141308d5482ff3c940f1817e82fb06040be8010847b060411cc0ad029a0044018817f8df6097a0bec17f015a05f40a6404b86b2012a115c189043302b40f141ed80162f3a0edc343206106167258de31cba)) (q (ReplayFast.packedGroup 6 0x54c03a822b0116018c86d408b816a036407080db19f501d603880d30026023c03c813d02ce04e40a0822b0166031432f8275035a044c0a9805d1f82436c03984510236059409881010232036c35187e11cd101c60098043028208ac05980ed00e2197c050852904ea0514002808b053201d20a9cd431a5e35c46bb8d750056112c2ec846c828b01a47b240718272010c0388013035a109c33a409184a2024208dcd091c62036c6af408f8272010c04740a981ea02767c482d480f304e40218079011f3c9432540798272010c0a08e2d00f204f46c98db701ea13b46fa8051023e1cbc3ae88f107fe36dc2768fd91c8101e66db82e505d2192c6fa4075815202bc042818c80e30014006807a80d703b40504043831e027403c807100ea04e402186010bfa198c32e8f030016007c0a287d2808702740a0822b00d6041c057804302c90066299801880d704f403c80750302046c038814102ce1a8c0b9806b1c9238b43668e4e80d71a8c035808f03c21b2c71a411b827a01e403a818102ce04e40a0822b023605540dc8153108205ba0b9c1c11e05055608d809d027a01d479280710272050411586630cce05540b7c0af0b26059669286cf1a11046e04e80b3018a0024272811b14c50556318823b03560dd40cb861905b20a0c349415383f60b7c400822c82371bec0048a7882330c6c372409d80f2046204dc11b0bce00f404d85d5233d026e08d85e70136181419680d3007a004c076809d0cbe07d4050852902a618543e9415389d2449409a880102f9027604e811b0bce026c3028f250026054c40c90cb042a3b620a9c09d0236179c04d8605002608ac07681530362055405780a91086045a0aac11b0bce02740bd4153865a0aca04ec3ff0235026e04d8141027a34e204dc5bf0b82077404d86cb0139026e07680a10a56053430085c30b7e1704009813f22f2461c37a865f2116026a08dc11b02a634e409d81ac82a7046c01e801301da034c0508187035a14a4284813b10020ec416e87d0823704d40d640158546005208bc05702a63ada078c1550f561ecc744873b0665018e07681ce803303b481583cc802703b40b28019027205f408681f30cca04f4078816701a6004c0628617045605bc16f80631ec6045c5c5849f1721045e37d817280c708ac06980c5003204f40b281f3002603c40b3813902fa05bc076810d0cca02cc08b80791e4a01b416f811b0d1638ec18d80628237062471d812f0d1a046c5fb83551801045e08b868d1ec61a2c13b8bf682cb006409c816503370ffc0d64189862e0c6c5d2417396ee1f8440989d082cb006409c817d10aa0ec40698019027a03c40b38013027205f40b780ed021a059403c806d0166031411586310b920b7c0a68a8d1c12374489683ae82df171476a41678976068a0b2c019023304e407687cf0141045e7348e710442393a078c01901da00d42e380e581e2028200cc0190b8e02cc07680e50cca043401e8118802b082c00a820c81cb087400c85c7002602cc076803d014204340e190b107d6050c897826f01da1cac32d86ee81c70824106829d1db102767188e2d046e329a00cc0490cae16f4009822b0032189c3e9401981da0124086803d0cca034c0578511038a1b2c0714013816608ac07681410276004c07280190cca0624074819b015e1cac0a680d08033050409d801301ca03b4024821d07f2006409981651ed2089200cc1410276004c07280490b8e0874069813f0166031411580ed00320cb419084eb013a02bc2c8863f0ebe3fd4232860d0c1e069408b918707d644bc14382a910a90276074819a8033050402485c7002604ec07280d3027e02cc06280ed013a00640cd82a3098214340b98119a16204641f540198092171c06985910d42045c1f5912f003202c60d38718813b050409d801301ca01242e380d3018a08ac0768331013a066c05880af0702183c7fa82fb02f9004e0a08013007a0124076810d2311004e069813b0282031407685bd0cca195c01e817d021a16ac76a8ed100260cb40f781dd0fc20a3c14886fb02ce1f4c0b78aee83bb39a466182371c9d073e02b80a081d303b48c840e587ee3502071c0e501d2348c0718cba81d303a40738c8881cb340471080e51945070e01f8f16838317c48b58124837b38bc71881df1c5906ee70b8e1f03be384a065c0cb1c8639040fb8e488197032c72a81e11cc5032e0ef82211cb5002e065800a8087010c00541b99da6002a0d9c385001506be8ee800a835b0eb400540f381e6002a013c027001506a61a0800a83473f8c005419d87a6002a0b9c173001506661b8800a831f063c005418d9fba002a0c5c3b30015062633e800a830f11f400541838926002a0c0c373001505fe157800a82fb0f5c00540d381a6002a0bbc30b001505a6245800a82c71ef4005415d9fce002a0a8c87700150536440800a824f22bc0054045808a002a026c04d0015045e8e7800a82273e54005410d9876002a083d04f001503c67ab800a81df3dec00540ed8aea002a067c551001503262bb800a818b062c00540b38306002a056c4b1001502862c3800a813f161400540978b06002a049c557001501962aa800a80af154c005404f9c260adc64f403d809e002a018c5e7034500962c683e8803b10d410b40198742194a008cc9f041e385a005c00b0166) (ReplayFast.packedGroup 6 0x57c17081a7012a3352033c6630d0a0574004812e8093018401b8f2504560124000801f0ea640042f382e3018a026c0078143066207f406f404980020122030c1670222033c25d84e3006e03b4033806108661d3a033c0690866019a034c167035e04dc00e406782ce044406784bb09c6056401b80ed1f8a3c0c02d8049001a019c0568f6f00831f5c2814013806e004c8c486630cce013a01dcbd713ee29b41aa8bce806f0534000803702760314010803d0166004c010817d004201ac29480d101a6069c020803b009201dc38c403b8bfe180c01d40418042037a01bc021018a00dc00080b30026180c2ff8021029a01ac068852901be00ee0a6865f05523e643e94037800200840698013045608740248069028604b4283807d010201fc1ed804101c600ec09286a31f0a00dc0e881648103008410e85070092172c092407f81da0084072407d8042000410e850101da04cc08b812280d300840c380ed021a04d4076850d1e4a00040108049007a402403b821d0166038c0a680d100d23d9a03bc5cb004220ec0b0874b1da9013605686eb0099002e0058e3280b7305c63d82b718d1005e02b805b002e083c7324017802e015c0ab8e5880b7015c00b81571971015e00b810f002e030402b8429018a02b478786690106094402d815e80af10a46934017802e0f2408191cb01da179c1718753002e015c03b80798cd2356a03bc75300ee08ac0554077802e179c1718753239603b4056805780ee028402b8cec80ef0f2403f8cbe80af024c02b80aa808f03bc3744017802e39b403b804700f101de03c80ad00fa01da03cc01700ee31f40128e530bce1d4c17180791ad501f603f8e4680f308ac05580d71a29009641780ed004a060400280031e0616e42c683e309b605fa03bc017195e331c2e085e7008e17541f3404780ae170463e91cb0ea603b400183e9033a116c0504017802e32fa01fc5f1206e009478180030301005e00b8078804b056c6994017839a399400b882f0efa119c6bb80d71a4d005e0e68e6518fa03b401280cf097614e422d80171171009641f8eed1bfa042c69380ed09da31f402b845b0a72140c2808e791b860bc403b875b0e5a011c06b8d9b1aee00fc01282e280f317dc07d407381aa0194040405d80ba3482031cd211a26077c68c405f9c46327c10f8e1680330064717404f809e388a02ecd1903ee349202ac08300a9016e115859280ab09440af405383ce0f8c2da83e50b1a175410e4043850207fc14c804280a3015c23b852f0141010e11591da8067061c09e81a2803f067c00f8cad03be32ca015c0c503c900a62f285e302d1007e0cf820f046e390200cce3503c238b2005c29700bd0006000802b003204e4021804b1e4a192c6fb400180a200ac00c81390086012c0d78121006a050409e80b30002361401991111f223a4c16f8da71bf6350c6e580f5032200a41628f330ea202ec50d400180a204e402180190096009c26085350a1e06bc090800b006a04f4276871b00b6192c6b0830500f6007c172821b00fa0c1c02a8dc11b32378402980f5032200a4000405580aa1b346ce40558bae01543668dc680ab014c0544051805604e402181411e4a192c6f940338272010c00c804b085606b2015c0430032012c09c8141027a00ac0198e2e809700d402e842100f500ce01a80ed09da00cc03d886b00ba0484749804a806710843398db90b523652015c019006a010c09c8141027a13b41f680550bc206bc090802b1b82014421582d500261e940198dc280a336d41f681af018a3c947c88e9305920b7c2d0402b8032178402a8035008604f405984ed00560ba402882d507ea3c948888fd91a5e02fc50e405185d20722015c01902720fb40d781210bc201540a0813d09da38d4015842b05aa004c3d28e3700671fcc2d683108057048471a81b303ee02b47184019808604e40a0807900c60144172809d005600640f0807305d238d433480331c1101ce6e08669006636b200cc02b028204e40478051013a01d4031807305d230f400c8db880e700ac0a08139011e014404e807500c6318400c8e2e80570274028806300f204e40a0813d09da1094217800b00e601f40158db905d238ba015c19300aa178416a879f00560ba4045402b9b2236d401580f50c150276031808f028237cc04e842f016902760478051028237cc09c8da705da380c62682e500c601e402180191bee07846fd8669006637b200cc09f00310146031808f008604e40a0813d045602cc27680511b0a369c6f980f5013a3c9407080b58d9e37ea04ec425085e37dc6fd85d700a60272028c063027213b402880b5084a36e402a85e103920b5205ac063027201440a08db5011e010c11580b31e4a0384045c6cf1b81006600c850280a3064c031808f00f204f40b38043028208ac05980c509da014405a8f2501b203d4045811f0e5e1d7407080b91d66296c05b810081733acc05c81019abe3ec46ba40e180da02b4334865d1d660a047138a3d137e2cec1aa8b3881b3364406c80ad0cd221241d38d8881b31b3c6cc40b580a2064c03180790272050409e84ed084a10bc005807300fa022c6c88d951b32178416a8f971f61022e01583ba80c704e4031819b002619aa03ace3d05d20bac6e440719aea0ffc6b7406380e2004c0478079027a04e4059819b1d1a))) (q (q (ReplayFast.packedGroup 6 0x198c039800b001202b40038f21000a02cc00180cd0852316c03c4007800e002c004865d012e11d2003c0c5000e00040058009239619a4331814f015a01640ca8e251c26385c0eb82d119f6114c5654007818a00040058009239619a432e8663029e02b40a6800703f607c400780af00aa164c0da8cfb1a4e34a40068cf2801f0024062814d000e07c40fd80010016472c334865d0cc617dc0568223020e09440bb80b3001e069c6a7400f830a069c6bc80711a86003630482d10239001e000800b0012472c334814f015a0654003800d01a2041c8b681a7015605c4648400d815e02246598c8705a2006a004c0010016053c0568009105e0ff405590371fa6003466286c3197900363be81291aea035c69240098166003c03680010016053c0568499029a0024068800d051200441e480350fb616d478783e70cda16342c785cb009a050426a8251011a3d94016802323b21f9c39b87a90d9e0262008c00d0166002c0a680d1001203740628a9d020e069a006c0b30022000400581c70cc2032423a86f50686053406880dd0cce09a4004800f029e02b404f81410dd2006401191850df60032008c00b0192003c0568001006a0f9c2e58141002219841bb816880230454714400f8166000400781e504d203e402f400f803a002c00782d11966396c0a680d10d9235bc73080d70b961f6468c400f8002002c0a780ad093203140a68009148629944c38a73051e017c16786670cc2069c0328046801b0a8c05782cd01f9002e00081630016050400f821d0192049c05080cf03cd002e062800b001e0034000840107fa0fec8e58fd32042000c2c680150412050c1f4811118ad0036093800f0022087401a8017001600040a7800d07ce172c0a58f63048e006a008c00f0b8200443328183019e03240504011801a005c00987d501ce0042009c013001d005e007800b001a009402e81fb1f6607fc00b40259a4234641078c86802f003c0058203040a004e0938c5a801f002c000800d01ee032c00f81bd03fe07ec0f8806303760034065800f1bbe08a40288e551bf2024432b81791ccd003e07381ba8017000400780f7001e002c00081e5029e0034065801f00a204e403181d1002e004c187833909e2113403a8ab4802f17a40ec8605053221ca009c00b001a003c0658051048e179430285bd08a22b2a007c00b00260034007821d00ba00d488880db02d9004e000804b206e3e8c0928fd52042050a005c0010016004c093882e8027002c093800f043a04f400b400f80523e82005c0b3000207940a7800d01ee032c00f805100da04e409e80a50bca18142e185bf1a72377c00583ae801b003c0068013019604f40938017830e06a2009c127001e00bc009800d0002053c055807b226607ec06180c5015e041c06a90db010a43a430f813d002e091c1688e54802f00bc8cf81ff037608040de86010bfa07ec0838fe1004a195c40c81db04fa005a012c02f233e06f40838fe1008600e407f80178d460d3c3f082c71065004e007812718b600ca007c00d024e007c2b4821c801b00040a7885d0002053c00680ab07f9003631b80011f96472c335400181da0434115800d006e00040a68013001e031400b400f801a00dc000806f03ce16d405983e5029a464c38c80031e4a04247ad918902ba004c8068f0f040e003c376866b004600241db86eb0d1234aa00bc3e5000646240f385b5151a0aa40538fc10cd9000600b803d0166003401b8f0f01da10cc004804d21aa1bd400087f7004a0d2c1a182fd035e04ec8df4017819e00f425d800d006e3c3c0768353002e062c0bf81350b1a142c7c68f03007e02ac1a4888a802f03b425d80cf06a600f478785cb0fb2028c44540018002031425d80cf001a00dc7878f2501da062c81380c7026a04fc336850b01c605341544013a3124034787817509fa003e778866100a50036006800100ca02cc11580c5020e01240568061029a002454e804d0026011a006c00f001a000400e400d801a0a2403080170d4645ac00780371e4a3bb47e280c509be0162006c061002e45ac0078049015a00dc000809f003a016c0278f030cc2003409580e90fee010434f4017800200dc0078017009e09a400e80b3021221340a680b0802f00dc0078001003a016c02480ad002e015c04f80270be2140c781800d2119009e0078108802f185c1448037001e000400e805b009202b404f866d1f82003420185030211003e00080490cc60184076800f013e005c41486e3010e19e433b8508802f003c03080ed002e16fc40087650d3d005e024809f0166031401b800f0cc6005c1158669015a126403081a10db6009c25b803117b629b45eb8bcf042615140b58149087a15cc63586de806300dc0308049015a19a400781a10166029c32e80ed074e06fc09f813b0a1e16ec00486f5230e04ba013c01703421b6c05980c5014e03b4013812b0276460c29c8f0500620e9c0df403194da2f5c05f9140801f00dc024822b015a3c1c05585e70cd2198c06280b3001e06e413c80ad1e0e02ac32e86690062108c03380091539019e05680090dd6069c664400f8092027c05980c5006e08ac0568f070156003432e8669006240042118663002e018479280ed001e050c19881f90c02094403380690dc6021c37490050cf20d2481440698166031411586a3106a) (ReplayFast.packedGroup 3 0x5243698003019205440a68127018a08ac00289ed138227c424084b90e8e30ac4f74005800215c40a48003019205440a680b3018a002c04a800501d62d1a005c36b000603240a8814d024e00040628b43179221d425c86250cfe2c145cd8b7706ea03cc19081b705b5002637d8001016603240018151076e049c062822b072a26045318147000a15bc53240078e7e1d0c39987ad0e22153400080950ae202cc00180c5045600840038bd70076127c21e85d300da07ac24740078fca0d5c062822b00ca041c374845d0c2e03c2002c7e70e6a1f0c398854f0da612e4344878303a60412000c0010055000e00580010012)) (q (ReplayFast.packedGroup 2 0x8ac00389cf1412284424086250e8627a438884750c8211a45064007800e0e2400280c900060084050853b008a05340938001018a0d740048b5b222a0662004c571090208c439f873322ae07b40e54007800215c40028003004201140a68127018a08ac5a689f7179e02f40038480800b002437d80010ae2) (ReplayFast.packedGroup 1 0x2cc00180c504560084093814d008a0014000898f149629e4536828f012a22ec39b872503aa2a02000c0010ae2001400180c902a20084022814d024e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27955 : (runProg 6 (evenMask 217) (s27955,get4 s27955 0) p27955).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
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
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h8 h20 h44 h60 h64 h72 h76 h80 h103 h108 h120 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27955 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3825,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1035,(R Z5157 u103 103),Z1035,Z1035⟩,⟨Z1815,(R Z5821 u103 103),Z1815,Z1815⟩,⟨(R u120 Z2667 120),(R (R Z7615 u44 44) u108 108),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4260 u20 20),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1197,(R Z5290 u103 103),Z1197,Z1197⟩,⟨Z1980,Z6719,Z1980,Z1980⟩,(R u113 Z2939 113)⟩,⟨⟨(R u76 Z488 76),Z4506,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1396,Z5452,Z1396,Z1396⟩,⟨Z2230,Z6979,Z2230,Z2230⟩,Z3318⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z5062,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1552,Z5606,Z1552,Z1552⟩,⟨(R (R Z2457 u16 16) u44 44),Z7203,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3589⟩⟩,⟨⟨⟨Z35,(R Z4126 u20 20),Z35,Z35⟩,⟨Z1091,(R (R Z5200 u20 20) u103 103),Z1091,Z1091⟩,⟨Z1848,Z6102,Z1848,Z1848⟩,⟨(R Z2757 u56 56),Z7664,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z290,Z4314,Z290,Z290⟩,⟨Z1238,(R (R Z5332 u20 20) u103 103),Z1238,Z1238⟩,⟨Z2035,Z6823,Z2035,Z2035⟩,(R Z2994 u124 124)⟩,⟨⟨(R u76 Z541 76),Z4535,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u76 Z1442 76),(R Z5483 u103 103),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2306 45),(R (R Z7009 u44 44) u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3392⟩,⟨⟨Z883,(R Z5082 u20 20),Z883,Z883⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5657,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2516 113),Z7315,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4159 u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1135,Z5226,Z1135,Z1135⟩,⟨(R u109 Z1906 109),Z6362,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2787,(R (R Z7734 u44 44) u108 108),Z2787,Z2787⟩⟩,⟨⟨(R u8 Z310 8),Z4362,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1315,(R Z5367 u20 20),Z1315,Z1315⟩,⟨(R u109 Z2121 109),(R (R Z6865 u44 44) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u60 Z3056 60)⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4595,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1483 29),Z5532,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2332 45),Z7096,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3463⟩,⟨⟨Z934,Z5104,Z934,Z934⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5710,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2551 113),(R (R Z7377 u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4212,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1158,Z5258,Z1158,Z1158⟩,⟨Z1957,(R (R Z6506 u44 44) u108 108),Z1957,Z1957⟩,⟨(R u120 Z2876 120),(R (R Z7779 u44 44) u108 108),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u8 Z363 8),Z4422,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1358,Z5420,Z1358,Z1358⟩,⟨Z2182,Z6927,Z2182,Z2182⟩,Z3204⟩,⟨⟨(R u80 Z708 80),Z4656,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1505 29),(R Z5561 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2364 109),Z7122,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3527⟩,⟨⟨Z1017,Z5128,Z1017,Z1017⟩,⟨Z1756,Z5745,Z1756,Z1756⟩,⟨(R u49 Z2591 49),(R (R Z7546 u44 44) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1039,Z5163,Z1039,Z1039⟩,⟨Z1821,Z5845,Z1821,Z1821⟩,⟨(R u49 Z2682 49),(R (R Z7636 u44 44) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4272 u20 20),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1201,Z5301,Z1201,Z1201⟩,⟨Z1994,Z6728,Z1994,Z1994⟩,(R u60 Z2958 60)⟩,⟨⟨(R u76 Z497 76),Z4518,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1407,Z5457,Z1407,Z1407⟩,⟨(R Z2236 u108 108),(R (R Z6985 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3325⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z5066,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u29 Z1556 29),Z5620,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2501 49),(R (R Z7231 u44 44) u108 108),(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4134,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1107,(R Z5206 u20 20),Z1107,Z1107⟩,⟨Z1856,Z6123,Z1856,Z1856⟩,⟨Z2769,(R (R Z7670 u44 44) u108 108),Z2769,Z2769⟩⟩,⟨⟨(R Z294 u72 72),Z4326,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1248 u72 72),(R Z5341 u20 20),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u8 Z2045 8),Z6836,(R u8 Z2045 8),(R u8 Z2045 8)⟩,(R Z2998 u124 124)⟩,⟨⟨(R u76 Z546 76),Z4548,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1450,Z5497,Z1450,Z1450⟩,⟨(R u109 Z2315 109),(R (R Z7018 u44 44) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3399⟩,⟨⟨Z908,Z5089,Z908,Z908⟩,⟨(R Z1627 u16 16),Z5667,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2520 113),Z7332,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4171,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1140,Z5230,Z1140,Z1140⟩,⟨Z1930,Z6414,Z1930,Z1930⟩,⟨(R u127 (R u120 Z2815 120) 127),(R (R Z7748 u44 44) u108 108),(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨Z343,Z4378,Z343,Z343⟩,⟨Z1327,(R Z5377 u20 20),Z1327,Z1327⟩,⟨Z2136,Z6889,Z2136,Z2136⟩,(R u64 (R u60 Z3063 60) 64)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4604,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1487 93),Z5536,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2336 45),Z7108,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3488⟩,⟨⟨(R Z960 u20 20),Z5108,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1712,Z5718,Z1712,Z1712⟩,⟨(R u113 Z2555 113),(R (R Z7381 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4222 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1171,Z5262,Z1171,Z1171⟩,⟨Z1964,(R (R Z6542 u44 44) u108 108),Z1964,Z1964⟩,⟨(R u120 Z2885 120),(R (R Z7800 u44 44) u108 108),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u8 Z372 8),(R Z4439 u103 103),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1368,Z5424,Z1368,Z1368⟩,⟨(R Z2186 u108 108),Z6954,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z724,Z4674,Z724,Z724⟩,⟨(R u29 Z1509 29),Z5575,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2383 45),(R (R Z7130 u44 44) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3536⟩,⟨⟨Z1021,Z5136,Z1021,Z1021⟩,⟨Z1762,(R Z5766 u103 103),Z1762,Z1762⟩,⟨(R u113 Z2605 113),(R (R Z7550 u44 44) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1044 29),Z5176,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1828,Z5954,Z1828,Z1828⟩,⟨(R u113 Z2719 113),Z7643,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z258 8),(R (R Z4284 u20 20) u103 103),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u8 Z1215 8),(R Z5316 u20 20),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2000,(R (R Z6741 u44 44) u108 108),Z2000,Z2000⟩,Z2978⟩,⟨⟨(R u76 Z501 76),(R Z4523 u103 103),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1411,Z5464,Z1411,Z1411⟩,⟨(R Z2240 u108 108),Z6992,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3335⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5073 u20 20),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1580 93),(R Z5630 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2508 113),(R (R Z7241 u44 44) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4147,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1116,Z5211,Z1116,Z1116⟩,⟨(R Z1865 u108 108),Z6138,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u120 Z2773 120),(R (R Z7705 u44 44) u108 108),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z298,Z4332,Z298,Z298⟩,⟨(R u29 Z1267 29),(R Z5350 u20 20),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u120 Z2070 120),Z6848,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u127 Z3038 127)⟩,⟨⟨Z554,(R Z4559 u103 103),Z554,Z554⟩,⟨(R Z1461 u124 124),(R Z5513 u103 103),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2321 109),Z7056,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3451⟩,⟨⟨Z923,Z5093,Z923,Z923⟩,⟨(R u80 Z1646 80),Z5678,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2526 49),Z7341,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4192 u20 20),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1144,(R Z5239 u103 103),Z1144,Z1144⟩,⟨Z1940,Z6451,Z1940,Z1940⟩,⟨(R u127 (R u120 Z2822 120) 127),(R (R Z7752 u44 44) u108 108),(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4386,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1337,(R (R Z5392 u20 20) u103 103),Z1337,Z1337⟩,⟨(R Z2158 u44 44),Z6895,(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u60 (R Z3076 u44 44) 60)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4627 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1493 93),Z5546,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2356 109),Z7112,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3495⟩,⟨⟨Z970,Z5116,Z970,Z970⟩,⟨Z1737,(R Z5725 u103 103),Z1737,Z1737⟩,⟨Z2574,(R (R Z7505 u44 44) u108 108),Z2574,Z2574⟩,Z3733⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4231,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1181,Z5272,Z1181,Z1181⟩,⟨Z1968,Z6579,Z1968,Z1968⟩,⟨(R (R u120 Z2890 120) u128 128),(R (R Z7820 u44 44) u108 108),(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4452,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1380,Z5432,Z1380,Z1380⟩,⟨Z2209,Z6963,Z2209,Z2209⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R Z748 u16 16),Z4687,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1529 93),(R Z5590 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2395 45),(R (R Z7145 u44 44) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3545⟩,⟨⟨Z1025,Z5141,Z1025,Z1025⟩,⟨Z1788,(R Z5791 u103 103),Z1788,Z1788⟩,⟨(R u113 Z2615 113),Z7576,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3881,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1077 93),(R Z5194 u20 20),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1837,Z6030,Z1837,Z1837⟩,⟨Z2752,Z7654,Z2752,Z2752⟩⟩,⟨⟨Z267,(R Z4295 u20 20),Z267,Z267⟩,⟨(R u120 Z1231 120),(R Z5325 u20 20),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2030,Z6819,Z2030,Z2030⟩,Z2990⟩,⟨⟨Z512,Z4530,Z512,Z512⟩,⟨(R u60 Z1420 60),Z5474,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2300 45),(R (R Z7002 u44 44) u108 108),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3351⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5077 u20 20),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1590 93),Z5653,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2512 113),(R (R Z7272 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4154,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1127,Z5220,Z1127,Z1127⟩,⟨(R Z1870 u108 108),Z6154,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2778,(R (R Z7714 u44 44) u108 108),Z2778,Z2778⟩⟩,⟨⟨(R u8 Z304 8),Z4347,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R u93 Z1292 93),(R Z5358 u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2084 45),Z6858,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u127 Z3044 127)⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4582,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1473 29),Z5523,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z7083,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3456⟩,⟨⟨Z928,Z5097,Z928,Z928⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5696,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2531 49),(R (R Z7363 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4202,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1148,Z5247,Z1148,Z1148⟩,⟨Z1949,(R (R Z6466 u44 44) u108 108),Z1949,Z1949⟩,⟨(R u120 Z2869 120),Z7771,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u8 Z356 8),Z4403,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1354,(R Z5406 u20 20),Z1354,Z1354⟩,⟨Z2171,Z6909,Z2171,Z2171⟩,Z3158⟩,⟨⟨(R Z693 u16 16),(R Z4642 u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1501 29),Z5554,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2360 109),Z7118,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3501⟩,⟨⟨Z985,Z5121,Z985,Z985⟩,⟨Z1752,Z5733,Z1752,Z1752⟩,⟨(R u49 Z2579 49),Z7517,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3741⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4247,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1187,Z5283,Z1187,Z1187⟩,⟨Z1973,Z6614,Z1973,Z1973⟩,⟨(R u113 Z2927 113),(R (R Z7825 u44 44) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z459,Z4471,Z459,Z459⟩,⟨Z1388,Z5443,Z1388,Z1388⟩,⟨(R Z2213 u44 44),Z6974,(R Z2213 u44 44),(R Z2213 u44 44)⟩,(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨Z776,(R Z5057 u20 20),Z776,Z776⟩,⟨(R u93 Z1533 93),(R Z5600 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z7154 u44 44) u108 108),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3572⟩,⟨⟨Z1030,Z5148,Z1030,Z1030⟩,⟨Z1800,Z5802,Z1800,Z1800⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z7605 u44 44) u108 108),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1036,Z5158,Z1036,Z1036⟩,⟨(R Z1817 u103 103),(R Z5823 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 Z2673 120),(R (R Z7616 u44 44) u108 108),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4262 u20 20),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1198,Z5293,Z1198,Z1198⟩,⟨Z1983,Z6720,Z1983,Z1983⟩,(R Z2942 u125 125)⟩,⟨⟨(R u76 Z489 76),Z4514,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1401,Z5454,Z1401,Z1401⟩,⟨Z2232,Z6982,Z2232,Z2232⟩,Z3319⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5063,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1553,Z5612,Z1553,Z1553⟩,⟨(R u80 Z2470 80),(R (R Z7208 u44 44) u108 108),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4128 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1095,(R Z5201 u20 20),Z1095,Z1095⟩,⟨Z1850,Z6114,Z1850,Z1850⟩,⟨(R u120 Z2762 120),(R (R Z7667 u44 44) u108 108),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z291,Z4316,Z291,Z291⟩,⟨(R u120 Z1240 120),(R Z5335 u20 20),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u8 Z2037 8),Z6826,(R u8 Z2037 8),(R u8 Z2037 8)⟩,(R Z2995 u124 124)⟩,⟨⟨(R u76 Z542 76),Z4536,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1444,(R Z5486 u103 103),Z1444,Z1444⟩,⟨(R u45 Z2312 45),Z7013,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3393⟩,⟨⟨(R Z905 u20 20),(R Z5083 u20 20),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5658,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2517 113),Z7320,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3647⟩⟩,⟨⟨⟨Z88,Z4163,Z88,Z88⟩,⟨Z1137,(R Z5227 u103 103),Z1137,Z1137⟩,⟨(R u109 Z1917 109),Z6366,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2803,(R (R Z7741 u44 44) u108 108),Z2803,Z2803⟩⟩,⟨⟨Z314,Z4363,Z314,Z314⟩,⟨Z1316,(R Z5368 u20 20),Z1316,Z1316⟩,⟨(R u109 Z2122 109),(R (R Z6866 u44 44) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u64 (R u60 Z3057 60) 64)⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4599,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1484 93),Z5533,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2333 45),(R (R Z7100 u44 44) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3464⟩,⟨⟨Z936,Z5105,Z936,Z936⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5712,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2552 113),(R (R Z7378 u44 44) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4216,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1161,Z5259,Z1161,Z1161⟩,⟨Z1960,Z6534,Z1960,Z1960⟩,⟨(R u120 Z2878 120),(R (R Z7797 u44 44) u108 108),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u8 Z365 8),Z4426,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1359,Z5421,Z1359,Z1359⟩,⟨(R Z2183 u108 108),Z6947,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R u80 Z711 80),Z4666,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1506 29),(R Z5564 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2365 109),Z7124,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3528⟩,⟨⟨Z1018,Z5129,Z1018,Z1018⟩,⟨Z1759,Z5756,Z1759,Z1759⟩,⟨(R u113 Z2602 113),(R (R Z7547 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1040,(R Z5167 u103 103),Z1040,Z1040⟩,⟨Z1822,Z5855,Z1822,Z1822⟩,⟨(R u113 Z2708 113),Z7638,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z244,(R Z4274 u20 20),Z244,Z244⟩,⟨Z1203,Z5305,Z1203,Z1203⟩,⟨Z1996,Z6736,Z1996,Z1996⟩,(R u60 Z2959 60)⟩,⟨⟨(R u76 Z498 76),Z4519,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1408,Z5458,Z1408,Z1408⟩,⟨(R Z2237 u108 108),Z6986,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3327⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5067,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1564 29),Z5623,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2505 49),Z7233,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4138,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1108,Z5208,Z1108,Z1108⟩,⟨Z1857,Z6126,Z1857,Z1857⟩,⟨Z2770,(R (R Z7671 u44 44) u108 108),Z2770,Z2770⟩⟩,⟨⟨(R Z295 u72 72),Z4327,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1254,(R Z5343 u20 20),Z1254,Z1254⟩,⟨(R u8 Z2048 8),Z6840,(R u8 Z2048 8),(R u8 Z2048 8)⟩,Z2999⟩,⟨⟨(R u76 Z547 76),Z4554,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u76 Z1451 76),Z5501,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2317 109),(R (R Z7019 u44 44) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3422⟩,⟨⟨Z920,Z5090,Z920,Z920⟩,⟨(R u80 Z1638 80),Z5670,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2521 113),Z7334,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4172,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1141,Z5233,Z1141,Z1141⟩,⟨Z1936,Z6418,Z1936,Z1936⟩,⟨(R u120 Z2817 120),(R (R Z7749 u44 44) u108 108),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z347 u72 72),Z4379,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1329,(R (R Z5382 u20 20) u103 103),Z1329,Z1329⟩,⟨Z2145,Z6892,Z2145,Z2145⟩,(R u64 (R u60 Z3065 60) 64)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4614,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1489 93),Z5537,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2337 45),Z7109,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3489⟩,⟨⟨Z962,Z5109,Z962,Z962⟩,⟨Z1723,Z5719,Z1723,Z1723⟩,⟨(R u113 Z2556 113),(R (R Z7494 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3719⟩⟩,⟨⟨⟨Z139,(R Z4223 u103 103),Z139,Z139⟩,⟨Z1172,Z5263,Z1172,Z1172⟩,⟨Z1965,(R (R Z6543 u44 44) u108 108),Z1965,Z1965⟩,⟨(R (R u120 Z2887 120) u128 128),(R (R Z7801 u44 44) u108 108),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4442,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1369,Z5425,Z1369,Z1369⟩,⟨(R Z2188 u108 108),Z6956,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R Z3209 u125 125)⟩,⟨⟨(R Z745 u16 16),Z4675,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1510 29),Z5579,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2384 45),Z7132,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3540⟩,⟨⟨Z1022,Z5138,Z1022,Z1022⟩,⟨Z1763,Z5769,Z1763,Z1763⟩,⟨(R u113 Z2612 113),Z7567,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3877,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1050 29),Z5178,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1830,Z5958,Z1830,Z1830⟩,⟨(R u113 Z2720 113),(R (R Z7645 u44 44) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z261 8),(R Z4286 u20 20),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R (R Z1223 u20 20) u56 56),(R Z5318 u20 20),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2001,(R (R Z6799 u44 44) u108 108),Z2001,Z2001⟩,Z2979⟩,⟨⟨Z502,(R Z4524 u103 103),Z502,Z502⟩,⟨Z1413,(R Z5465 u103 103),Z1413,Z1413⟩,⟨(R u45 Z2297 45),(R (R Z6994 u44 44) u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3337⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5074 u20 20),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1581 93),Z5633,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2509 113),(R (R Z7250 u44 44) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4148,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1117,Z5213,Z1117,Z1117⟩,⟨(R Z1866 u108 108),Z6139,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u120 Z2774 120),Z7709,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R Z299 u72 72),Z4334,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1281 93),(R Z5352 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u120 Z2073 120),(R (R Z6849 u44 44) u108 108),(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z3041⟩,⟨⟨Z556,(R Z4560 u103 103),Z556,Z556⟩,⟨(R u29 Z1468 29),Z5516,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2322 109),Z7059,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3452⟩,⟨⟨Z924,(R Z5094 u103 103),Z924,Z924⟩,⟨(R u80 Z1649 80),(R Z5682 u103 103),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2528 49),Z7344,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4194,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1145,Z5240,Z1145,Z1145⟩,⟨Z1943,Z6454,Z1943,Z1943⟩,⟨(R u127 Z2828 127),Z7754,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4390 u103 103),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1342,(R (R Z5395 u20 20) u103 103),Z1342,Z1342⟩,⟨(R Z2159 u44 44),Z6896,(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4630 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1496 93),Z5549,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2357 109),Z7113,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3496⟩,⟨⟨Z971,Z5117,Z971,Z971⟩,⟨Z1749,(R Z5726 u103 103),Z1749,Z1749⟩,⟨Z2575,Z7507,Z2575,Z2575⟩,Z3735⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4235,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1182,(R Z5277 u103 103),Z1182,Z1182⟩,⟨Z1969,Z6586,Z1969,Z1969⟩,⟨(R (R u120 Z2891 120) u128 128),(R (R Z7821 u44 44) u108 108),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4462,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1382,Z5434,Z1382,Z1382⟩,⟨(R Z2210 u44 44),(R (R Z6964 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨Z750,Z4702,Z750,Z750⟩,⟨(R u93 Z1530 93),Z5593,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2397 45),Z7150,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3547⟩,⟨⟨Z1027,Z5142,Z1027,Z1027⟩,⟨Z1789,(R Z5794 u103 103),Z1789,Z1789⟩,⟨(R u113 Z2616 113),(R (R Z7581 u44 44) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3966,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1082 93),(R Z5195 u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1844 u44 44),Z6031,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2754,Z7655,Z2754,Z2754⟩⟩,⟨⟨Z281,(R Z4296 u20 20),Z281,Z281⟩,⟨Z1232,(R Z5327 u20 20),Z1232,Z1232⟩,⟨Z2031,Z6820,Z2031,Z2031⟩,Z2991⟩,⟨⟨Z531,Z4531,Z531,Z531⟩,⟨(R u60 Z1426 60),Z5475,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2302 45),Z7003,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3352⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5078 u20 20),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1591 93),Z5654,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2513 113),(R (R Z7273 u44 44) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4155,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1128,Z5222,Z1128,Z1128⟩,⟨Z1871,Z6186,Z1871,Z1871⟩,⟨Z2779,(R (R Z7715 u44 44) u108 108),Z2779,Z2779⟩⟩,⟨⟨(R u8 Z305 8),Z4350,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u93 Z1293 93),(R Z5363 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2110 109),Z6860,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z3049 u124 124)⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4584,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1474 29),(R Z5524 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2329,(R (R Z7088 u44 44) u108 108),Z2329,Z2329⟩,Z3458⟩,⟨⟨Z931,Z5100,Z931,Z931⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5700,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2532 49),Z7364,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4206,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1149,(R Z5250 u103 103),Z1149,Z1149⟩,⟨Z1951,Z6470,Z1951,Z1951⟩,⟨(R u120 Z2870 120),(R (R Z7776 u44 44) u108 108),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u8 Z357 8),Z4404,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1355,(R Z5410 u20 20),Z1355,Z1355⟩,⟨Z2179,Z6912,Z2179,Z2179⟩,(R u64 Z3169 64)⟩,⟨⟨(R Z694 u16 16),(R Z4643 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1502 29),Z5557,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2361 109),Z7119,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3503⟩,⟨⟨Z986,Z5122,Z986,Z986⟩,⟨Z1753,Z5736,Z1753,Z1753⟩,⟨(R u49 Z2587 49),(R (R Z7524 u44 44) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3756⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z4254 u20 20),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1193,(R Z5285 u103 103),Z1193,Z1193⟩,⟨Z1974,(R (R Z6630 u44 44) u108 108),Z1974,Z1974⟩,⟨(R u113 Z2928 113),(R (R Z7830 u44 44) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z465,(R Z4483 u103 103),Z465,Z465⟩,⟨Z1390,Z5444,Z1390,Z1390⟩,⟨(R Z2214 u44 44),(R (R Z6975 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u64 (R u60 Z3277 60) 64)⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z5058,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1534 93),Z5601,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2421 109),(R (R Z7155 u44 44) u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3575⟩,⟨⟨Z1031,(R Z5149 u103 103),Z1031,Z1031⟩,⟨(R Z1812 u103 103),Z5805,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u120 Z2660 120),(R (R Z7612 u44 44) u108 108),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1037,Z5159,Z1037,Z1037⟩,⟨Z1818,(R Z5826 u103 103),Z1818,Z1818⟩,⟨(R Z2678 u124 124),Z7634,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4266 u20 20),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1199,Z5296,Z1199,Z1199⟩,⟨Z1984,Z6723,Z1984,Z1984⟩,Z2946⟩,⟨⟨Z491,Z4515,Z491,Z491⟩,⟨Z1404,Z5455,Z1404,Z1404⟩,⟨Z2233,Z6983,Z2233,Z2233⟩,Z3320⟩,⟨⟨(R u80 Z813 80),Z5064,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1554 29),(R Z5617 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u80 Z2476 80),(R (R Z7220 u44 44) u108 108),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4130,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1101,(R Z5202 u20 20),Z1101,Z1101⟩,⟨Z1851,Z6118,Z1851,Z1851⟩,⟨(R u120 Z2763 120),(R (R Z7668 u44 44) u108 108),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z292,Z4318,Z292,Z292⟩,⟨(R u120 Z1242 120),(R Z5338 u20 20),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u8 Z2039 8),Z6831,(R u8 Z2039 8),(R u8 Z2039 8)⟩,(R Z2996 u124 124)⟩,⟨⟨(R u76 Z544 76),Z4546,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u76 Z1445 76),Z5489,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2313 109),(R (R Z7016 u44 44) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3395⟩,⟨⟨(R Z906 u20 20),(R Z5086 u20 20),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1606,Z5661,Z1606,Z1606⟩,⟨(R u113 Z2518 113),Z7323,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4167,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1138,Z5228,Z1138,Z1138⟩,⟨(R Z1920 u103 103),(R (R Z6374 u44 44) u108 108),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2809 u56 56) u63 63),Z7742,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z320,Z4370,Z320,Z320⟩,⟨Z1321,(R Z5371 u20 20),Z1321,Z1321⟩,⟨(R u109 Z2128 109),(R (R Z6867 u44 44) u108 108),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u64 (R u60 Z3059 60) 64)⟩,⟨⟨Z618,Z4602,Z618,Z618⟩,⟨(R u93 Z1485 93),(R Z5534 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2334 45),Z7104,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3465⟩,⟨⟨Z953,Z5106,Z953,Z953⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5715,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2553 113),(R (R Z7379 u44 44) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4218,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1167,(R Z5260 u103 103),Z1167,Z1167⟩,⟨Z1962,Z6538,Z1962,Z1962⟩,⟨(R u120 Z2879 120),(R (R Z7798 u44 44) u108 108),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u8 Z366 8),Z4427,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1360,Z5422,Z1360,Z1360⟩,⟨(R Z2184 u108 108),Z6948,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R u80 Z712 80),Z4667,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1507 29),Z5567,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2381,Z7125,Z2381,Z2381⟩,Z3531⟩,⟨⟨Z1019,(R Z5130 u103 103),Z1019,Z1019⟩,⟨Z1760,Z5759,Z1760,Z1760⟩,⟨(R u113 Z2603 113),(R (R Z7548 u44 44) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1041,(R Z5170 u103 103),Z1041,Z1041⟩,⟨Z1824,Z5883,Z1824,Z1824⟩,⟨(R u113 Z2713 113),Z7640,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z247,(R Z4276 u20 20),Z247,Z247⟩,⟨(R u8 Z1204 8),(R Z5313 u20 20),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1998,Z6739,Z1998,Z1998⟩,(R u60 Z2962 60)⟩,⟨⟨(R u76 Z499 76),Z4520,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1409,Z5459,Z1409,Z1409⟩,⟨(R Z2238 u108 108),Z6987,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3328⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z5068,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1565 29),(R Z5626 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2506 113),Z7235,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4142,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1111,Z5209,Z1111,Z1111⟩,⟨Z1860,Z6130,Z1860,Z1860⟩,⟨(R u120 Z2771 120),(R (R Z7690 u44 44) u108 108),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z296 u72 72),Z4328,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1255 29),(R (R Z5344 u20 20) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2067,(R (R Z6841 u44 44) u108 108),Z2067,Z2067⟩,(R u60 Z3009 60)⟩,⟨⟨(R u76 Z548 76),Z4555,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u76 Z1453 76),Z5509,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 Z2318 109),Z7028,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3427⟩,⟨⟨Z921,Z5091,Z921,Z921⟩,⟨(R u80 Z1640 80),(R Z5672 u103 103),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2523 49),(R (R Z7336 u44 44) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4182,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1142,Z5236,Z1142,Z1142⟩,⟨Z1937,(R (R Z6422 u44 44) u108 108),Z1937,Z1937⟩,⟨(R u127 (R u120 Z2818 120) 127),(R (R Z7750 u44 44) u108 108),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4380,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1330,(R Z5385 u20 20),Z1330,Z1330⟩,⟨Z2156,Z6893,Z2156,Z2156⟩,(R u60 Z3067 60)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4615,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1490 93),Z5540,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2338 45),Z7110,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3491⟩,⟨⟨Z967,Z5110,Z967,Z967⟩,⟨Z1735,Z5720,Z1735,Z1735⟩,⟨(R u113 Z2557 113),Z7496,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3721⟩⟩,⟨⟨⟨Z141,(R Z4224 u103 103),Z141,Z141⟩,⟨Z1173,Z5266,Z1173,Z1173⟩,⟨Z1966,Z6570,Z1966,Z1966⟩,⟨(R (R u120 Z2888 120) u128 128),(R (R Z7818 u44 44) u108 108),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4450,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1370,Z5426,Z1370,Z1370⟩,⟨Z2189,Z6959,Z2189,Z2189⟩,(R u127 Z3255 127)⟩,⟨⟨(R Z746 u16 16),Z4676,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1527 93),Z5588,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2386 45),Z7137,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3542⟩,⟨⟨Z1023,Z5139,Z1023,Z1023⟩,⟨Z1765,Z5781,Z1765,Z1765⟩,⟨(R u113 Z2613 113),(R (R Z7571 u44 44) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3878,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1070 93),Z5181,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1831,Z5998,Z1831,Z1831⟩,⟨(R Z2731 u125 125),Z7646,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u8 Z262 8),(R Z4293 u20 20),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1228,(R (R Z5319 u20 20) u103 103),Z1228,Z1228⟩,⟨Z2002,(R (R Z6811 u44 44) u108 108),Z2002,Z2002⟩,Z2982⟩,⟨⟨Z504,Z4526,Z504,Z504⟩,⟨Z1414,Z5468,Z1414,Z1414⟩,⟨(R u45 Z2298 45),Z6996,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3339⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5075 u20 20),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1582 93),Z5638,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2510 113),(R (R Z7258 u44 44) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4150,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1119,(R Z5214 u103 103),Z1119,Z1119⟩,⟨(R Z1868 u108 108),(R (R Z6142 u44 44) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u120 Z2775 120),(R (R Z7712 u44 44) u108 108),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z300,Z4336,Z300,Z300⟩,⟨(R u93 Z1286 93),(R Z5354 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z6856 u44 44) u108 108),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R u127 Z3042 127)⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4570,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1470 29),Z5521,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2324 109),Z7060,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3454⟩,⟨⟨Z926,Z5095,Z926,Z926⟩,⟨(R Z1654 u128 128),(R Z5685 u103 103),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2529 49),(R (R Z7346 u44 44) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4198,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1146,Z5242,Z1146,Z1146⟩,⟨Z1946,Z6458,Z1946,Z1946⟩,⟨(R u127 Z2831 127),(R (R Z7769 u44 44) u108 108),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4392 u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1346,(R Z5398 u20 20),Z1346,Z1346⟩,⟨Z2161,Z6898,Z2161,Z2161⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z671,(R Z4631 u103 103),Z671,Z671⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5551 u103 103),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2358 109),Z7115,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3498⟩,⟨⟨Z979,Z5118,Z979,Z979⟩,⟨Z1750,(R Z5727 u103 103),Z1750,Z1750⟩,⟨(R u49 Z2576 49),Z7509,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3737⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4236,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1184,Z5278,Z1184,Z1184⟩,⟨Z1971,(R (R Z6602 u44 44) u108 108),Z1971,Z1971⟩,⟨(R (R u120 Z2892 120) u128 128),(R (R Z7823 u44 44) u108 108),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨(R u1 Z408 1),Z4464,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1383,Z5438,Z1383,Z1383⟩,⟨(R Z2211 u44 44),Z6966,(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u80 Z755 80),Z4703,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1531 93),Z5596,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2409 109),(R (R Z7152 u44 44) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3566⟩,⟨⟨Z1028,Z5143,Z1028,Z1028⟩,⟨Z1791,Z5797,Z1791,Z1791⟩,⟨(R u113 Z2617 113),(R (R Z7590 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4122,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1083 93),(R Z5196 u20 20),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1845,Z6070,Z1845,Z1845⟩,⟨(R Z2755 u56 56),Z7657,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z282,(R Z4306 u20 20),Z282,Z282⟩,⟨(R u120 Z1234 120),(R Z5329 u20 20),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2032,Z6821,Z2032,Z2032⟩,Z2992⟩,⟨⟨(R Z533 u12 12),Z4533,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R (R Z1434 u12 12) u20 20),Z5476,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u45 Z2303 45),Z7004,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3357⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5079 u20 20),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5655 u103 103),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2514 113),(R (R Z7275 u44 44) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4156,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1133,Z5223,Z1133,Z1133⟩,⟨(R u45 Z1873 45),(R (R Z6266 u44 44) u108 108),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2780,(R (R Z7716 u44 44) u108 108),Z2780,Z2780⟩⟩,⟨⟨(R u8 Z308 8),Z4351,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1304,(R Z5364 u20 20),Z1304,Z1304⟩,⟨(R u109 Z2115 109),(R (R Z6863 u44 44) u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u64 (R u60 Z3053 60) 64)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4591 u103 103),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1476 29),Z5527,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2330 45),Z7092,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3460⟩,⟨⟨Z932,Z5102,Z932,Z932⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5708,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2549 113),Z7368,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4210,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1154,Z5253,Z1154,Z1154⟩,⟨Z1954,Z6478,Z1954,Z1954⟩,⟨(R u120 Z2872 120),(R (R Z7777 u44 44) u108 108),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u8 Z359 8),Z4414,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1356,Z5418,Z1356,Z1356⟩,⟨Z2180,Z6920,Z2180,Z2180⟩,Z3183⟩,⟨⟨(R Z695 u16 16),(R Z4644 u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1503 29),(R Z5559 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2362 109),Z7120,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3505⟩,⟨⟨Z988,Z5125,Z988,Z988⟩,⟨Z1754,Z5738,Z1754,Z1754⟩,⟨(R u49 Z2588 49),(R (R Z7532 u44 44) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3758⟩⟩,⟨⟨⟨Z194,(R Z4256 u20 20),Z194,Z194⟩,⟨Z1195,(R Z5286 u103 103),Z1195,Z1195⟩,⟨Z1975,(R (R Z6634 u44 44) u108 108),Z1975,Z1975⟩,(R u113 Z2933 113)⟩,⟨⟨Z476,Z4494,Z476,Z476⟩,⟨Z1393,Z5445,Z1393,Z1393⟩,⟨Z2215,Z6976,Z2215,Z2215⟩,(R u64 Z3280 64)⟩,⟨⟨(R u80 Z806 80),Z5059,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1535 93),Z5602,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z7156 u44 44) u108 108),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3582⟩,⟨⟨Z1033,Z5152,Z1033,Z1033⟩,⟨(R Z1813 u103 103),Z5809,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u120 Z2661 120),(R (R Z7613 u44 44) u108 108),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1038,Z5160,Z1038,Z1038⟩,⟨Z1819,(R Z5830 u103 103),Z1819,Z1819⟩,⟨Z2681,Z7635,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z232 65),(R Z4270 u20 20),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1200,Z5298,Z1200,Z1200⟩,⟨Z1989,(R (R Z6724 u44 44) u108 108),Z1989,Z1989⟩,(R u60 Z2949 60)⟩,⟨⟨Z495,Z4516,Z495,Z495⟩,⟨Z1406,(R Z5456 u103 103),Z1406,Z1406⟩,⟨Z2235,Z6984,Z2235,Z2235⟩,Z3323⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z5065 u103 103),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u29 Z1555 29),Z5619,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z7227,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4132,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1102,(R Z5203 u20 20),Z1102,Z1102⟩,⟨Z1854,Z6122,Z1854,Z1854⟩,⟨(R u120 Z2764 120),(R (R Z7669 u44 44) u108 108),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z293,Z4322,Z293,Z293⟩,⟨(R u120 Z1245 120),(R Z5340 u20 20),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u8 Z2043 8),(R (R Z6832 u44 44) u108 108),(R u8 Z2043 8),(R u8 Z2043 8)⟩,Z2997⟩,⟨⟨(R u76 Z545 76),Z4547,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u76 Z1447 76),Z5494,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u109 Z2314 109),(R (R Z7017 u44 44) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3397⟩,⟨⟨(R Z907 u20 20),Z5088,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u64 Z1624 64),Z5663,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2519 113),(R (R Z7325 u44 44) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4170,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1139,Z5229,Z1139,Z1139⟩,⟨Z1924,Z6386,Z1924,Z1924⟩,⟨(R Z2810 u56 56),Z7743,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z340,Z4375,Z340,Z340⟩,⟨Z1322,(R (R Z5374 u20 20) u103 103),Z1322,Z1322⟩,⟨Z2133,Z6869,Z2133,Z2133⟩,(R u60 Z3061 60)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4603,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1486 93),Z5535,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2335 45),Z7107,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3467⟩,⟨⟨(R Z959 u20 20),(R Z5107 u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5717 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2554 113),(R (R Z7380 u44 44) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4219,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1169,Z5261,Z1169,Z1169⟩,⟨Z1963,(R (R Z6541 u44 44) u108 108),Z1963,Z1963⟩,⟨(R u120 Z2882 120),(R (R Z7799 u44 44) u108 108),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u8 Z369 8),Z4430,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1362,(R Z5423 u103 103),Z1362,Z1362⟩,⟨(R Z2185 u108 108),(R (R Z6952 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨Z722,Z4668,Z722,Z722⟩,⟨(R u29 Z1508 29),Z5572,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2382,Z7126,Z2382,Z2382⟩,Z3533⟩,⟨⟨Z1020,Z5133,Z1020,Z1020⟩,⟨Z1761,(R Z5763 u103 103),Z1761,Z1761⟩,⟨(R u113 Z2604 113),(R (R Z7549 u44 44) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1042,Z5173,Z1042,Z1042⟩,⟨Z1825,Z5907,Z1825,Z1825⟩,⟨(R u113 Z2714 113),Z7641,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z249 8),(R Z4278 u20 20),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u8 Z1209 8),(R Z5314 u20 20),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1999,Z6740,Z1999,Z1999⟩,Z2965⟩,⟨⟨(R u76 Z500 76),(R Z4522 u103 103),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1410,Z5462,Z1410,Z1410⟩,⟨(R Z2239 u108 108),Z6989,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3333⟩,⟨⟨Z830,Z5071,Z830,Z830⟩,⟨(R u29 Z1567 29),(R Z5627 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2507 113),Z7240,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4146,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,Z5210,Z1114,Z1114⟩,⟨Z1863,Z6134,Z1863,Z1863⟩,⟨(R u120 Z2772 120),(R (R Z7698 u44 44) u108 108),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z297 u72 72),Z4329,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u29 Z1266 29),(R Z5347 u20 20),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u120 Z2068 120),Z6843,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u127 Z3037 127)⟩,⟨⟨Z551,Z4556,Z551,Z551⟩,⟨(R u76 Z1456 76),Z5510,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u109 Z2319 109),(R (R Z7046 u44 44) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3428⟩,⟨⟨Z922,Z5092,Z922,Z922⟩,⟨(R u80 Z1644 80),Z5675,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2525 49),Z7338,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4183,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1143,Z5238,Z1143,Z1143⟩,⟨Z1938,Z6449,Z1938,Z1938⟩,⟨(R u120 Z2820 120),(R (R Z7751 u44 44) u108 108),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4384,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1335,(R Z5388 u20 20),Z1335,Z1335⟩,⟨(R Z2157 u44 44),(R (R Z6894 u44 44) u108 108),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u64 (R u60 Z3070 60) 64)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4623 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1491 93),Z5542,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2339 45),(R (R Z7111 u44 44) u108 108),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3493⟩,⟨⟨Z969,Z5113,Z969,Z969⟩,⟨Z1736,Z5723,Z1736,Z1736⟩,⟨(R u113 Z2558 113),Z7501,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3724⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4227,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1180,Z5268,Z1180,Z1180⟩,⟨Z1967,(R (R Z6574 u44 44) u108 108),Z1967,Z1967⟩,⟨(R u120 Z2889 120),(R (R Z7819 u44 44) u108 108),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4451,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1374,Z5429,Z1374,Z1374⟩,⟨Z2204,Z6962,Z2204,Z2204⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R Z747 u16 16),Z4686,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1528 93),Z5589,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2393 45),(R (R Z7138 u44 44) u108 108),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3543⟩,⟨⟨Z1024,(R Z5140 u103 103),Z1024,Z1024⟩,⟨Z1770,(R Z5790 u103 103),Z1770,Z1770⟩,⟨(R u113 Z2614 113),Z7573,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3879,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1076 93),Z5185,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1834,(R (R Z6002 u44 44) u108 108),Z1834,Z1834⟩,⟨Z2734,(R (R Z7653 u44 44) u108 108),Z2734,Z2734⟩⟩,⟨⟨(R u8 Z263 8),(R Z4294 u20 20),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1229,(R Z5322 u20 20),Z1229,Z1229⟩,⟨Z2003,Z6818,Z2003,Z2003⟩,Z2989⟩,⟨⟨Z510,Z4527,Z510,Z510⟩,⟨(R u60 Z1417 60),(R Z5473 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2299 45),Z7001,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3341⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5076 u20 20),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5645,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2511 113),Z7269,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4151,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1124,Z5217,Z1124,Z1124⟩,⟨(R Z1869 u108 108),Z6146,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u120 Z2776 120),(R (R Z7713 u44 44) u108 108),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u8 Z302 8),(R Z4338 u103 103),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u93 Z1287 93),(R (R Z5355 u20 20) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2083,Z6857,Z2083,Z2083⟩,(R u127 Z3043 127)⟩,⟨⟨(R u76 Z593 76),Z4572,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1472 29),Z5522,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2326 109),(R (R Z7061 u44 44) u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3455⟩,⟨⟨Z927,Z5096,Z927,Z927⟩,⟨Z1659,Z5688,Z1659,Z1659⟩,⟨(R u49 Z2530 49),(R (R Z7355 u44 44) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4199,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1147,Z5245,Z1147,Z1147⟩,⟨Z1948,Z6462,Z1948,Z1948⟩,⟨(R u120 Z2867 120),Z7770,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u8 Z354 8),Z4402,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1353,(R Z5403 u20 20),Z1353,Z1353⟩,⟨Z2170,Z6905,Z2170,Z2170⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R Z692 u16 16),(R Z4632 u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1500,Z5552,Z1500,Z1500⟩,⟨(R u109 Z2359 109),Z7116,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3500⟩,⟨⟨Z984,(R Z5119 u103 103),Z984,Z984⟩,⟨Z1751,(R Z5730 u103 103),Z1751,Z1751⟩,⟨(R u49 Z2578 49),(R (R Z7515 u44 44) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3738⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4246,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1186,Z5280,Z1186,Z1186⟩,⟨Z1972,Z6606,Z1972,Z1972⟩,⟨(R u113 Z2921 113),(R (R Z7824 u44 44) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z455,Z4470,Z455,Z455⟩,⟨Z1386,Z5441,Z1386,Z1386⟩,⟨(R Z2212 u44 44),Z6971,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u80 Z759 80),Z4704,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1532 93),Z5599,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z7153 u44 44) u108 108),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3570⟩,⟨⟨Z1029,Z5146,Z1029,Z1029⟩,⟨Z1799,Z5800,Z1799,Z1799⟩,⟨Z2628,(R (R Z7598 u44 44) u108 108),Z2628,Z2628⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4123,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1088 93),(R Z5197 u20 20),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1847,(R (R Z6074 u44 44) u108 108),Z1847,Z1847⟩,⟨(R Z2756 u56 56),(R (R Z7660 u44 44) u108 108),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z283,(R Z4308 u20 20),Z283,Z283⟩,⟨(R u120 Z1236 120),(R Z5331 u20 20),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u8 Z2034 8),(R (R Z6822 u44 44) u108 108),(R u8 Z2034 8),(R u8 Z2034 8)⟩,(R Z2993 u124 124)⟩,⟨⟨(R Z536 u12 12),Z4534,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1440,Z5479,Z1440,Z1440⟩,⟨(R u45 Z2304 45),Z7006,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3361⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5080 u20 20) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1593 93),Z5656,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2515 113),(R (R Z7313 u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4158 u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1134,Z5224,Z1134,Z1134⟩,⟨(R u109 Z1905 109),Z6354,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2785,Z7733,Z2785,Z2785⟩⟩,⟨⟨(R u8 Z309 8),Z4352,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1307,(R (R Z5365 u20 20) u103 103),Z1307,Z1307⟩,⟨(R u109 Z2116 109),(R (R Z6864 u44 44) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u60 Z3054 60)⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4592 u103 103),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1477 29),Z5530,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2331 45),Z7095,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3462⟩,⟨⟨Z933,Z5103,Z933,Z933⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5709 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2550 113),(R (R Z7370 u44 44) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4211,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1155,Z5256,Z1155,Z1155⟩,⟨Z1956,Z6499,Z1956,Z1956⟩,⟨(R u120 Z2873 120),(R (R Z7778 u44 44) u108 108),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u8 Z360 8),Z4415,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1357,Z5419,Z1357,Z1357⟩,⟨Z2181,Z6924,Z2181,Z2181⟩,Z3202⟩,⟨⟨Z696,Z4655,Z696,Z696⟩,⟨(R u29 Z1504 29),(R Z5560 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2363 109),(R (R Z7121 u44 44) u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3506⟩,⟨⟨Z1016,Z5127,Z1016,Z1016⟩,⟨Z1755,Z5741,Z1755,Z1755⟩,⟨(R u49 Z2590 49),(R (R Z7539 u44 44) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3759⟩⟩,⟨⟨⟨Z218,(R Z4258 u20 20),Z218,Z218⟩,⟨Z1196,(R Z5287 u103 103),Z1196,Z1196⟩,⟨Z1976,Z6713,Z1976,Z1976⟩,(R u113 Z2934 113)⟩,⟨⟨Z478,Z4495,Z478,Z478⟩,⟨Z1395,Z5449,Z1395,Z1395⟩,⟨Z2229,Z6977,Z2229,Z2229⟩,(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨(R u80 Z807 80),Z5060,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1536 93),Z5603,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2435,(R (R Z7181 u44 44) u108 108),Z2435,Z2435⟩,Z3585⟩,⟨⟨Z1034,Z5155,Z1034,Z1034⟩,⟨(R Z1814 u103 103),(R Z5818 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u120 Z2666 120),(R (R Z7614 u44 44) u108 108),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27955 ok27955)
