import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s11066 : Store4 := (node (node (node (node (node (lf 1161938600137375748) (lf 1548459) (lf 3277145) (lf 1161938600137375748)) (node (lf 96216999387271) (lf 1925323) (lf 1130500272620437512) (lf 96216999387271)) (node (lf 972861642219094152) (lf 7047258181) (lf 1130533260654116912) (lf 972861642219094152)) (node (lf 61026184060943) (lf 16577880275) (lf 8560226073697495678984) (lf 61026184060943))) (node (node (lf 11074183301) (lf 21475295280) (lf 3252619) (lf 11074183301)) (node (lf 97316510998665) (lf 1990867) (lf 1130500273023090702) (lf 97316510998665)) (node (lf 125356406571173) (lf 16040927463) (lf 1130537660042870852) (lf 125356406571173)) (node (lf 401453) (lf 2023669) (lf 8560036937906308562980) (lf 401453))) (node (node (lf 13355901063) (lf 1646665) (lf 95667175669776) (lf 13355901063)) (node (lf 10268876933) (lf 65426780905495) (lf 1130512368188047382) (lf 10268876933)) (node (lf 3288653833) (lf 1908965) (lf 1130534363923857512) (lf 3288653833)) (node (lf 101716973625493) (lf 15638143161) (lf 8560262118987189125158) (lf 101716973625493))) (node (node (lf 1155085) (lf 57729259970569) (lf 100067235512366) (lf 1155085)) (node (lf 100615582834823) (lf 1777817) (lf 1130504672680280102) (lf 100615582834823)) (node (lf 11745468587) (lf 131407344877742) (lf 8560036922513145774088) (lf 11745468587)) (node (lf 9076626847213796245654) (lf 3359023) (lf 8560226106682844512324) (lf 9076626847213796245654)))) (node (node (node (lf 1204359) (lf 2056383) (lf 3228003) (lf 1204359)) (node (lf 711647915559436422) (lf 14027366541) (lf 1130517864806744072) (lf 711647915559436422)) (node (lf 1540244) (lf 16443580645) (lf 1130512370469748792) (lf 1540244)) (node (lf 131403519221927) (lf 2007283) (lf 114358739402766) (lf 131403519221927))) (node (node (lf 2617368583) (lf 178127595176005) (lf 3391869) (lf 2617368583)) (node (lf 936845489248256136) (lf 16443449541) (lf 1130517865209397262) (lf 936845489248256136)) (node (lf 6912598055) (lf 16577847527) (lf 1130533262130511942) (lf 6912598055)) (node (lf 11879702673) (lf 2023609) (lf 7305739405685070168100) (lf 11879702673))) (node (node (lf 40133852274697) (lf 40136939708425) (lf 1179664) (lf 40133852274697)) (node (lf 12147925125) (lf 9076798002144061571270) (lf 16845684774) (lf 12147925125)) (node (lf 7046750217) (lf 9224444023324234301610) (lf 76974940848136) (lf 7046750217)) (node (lf 9002857885867424759972) (lf 25502318700) (lf 7674728336952530599984) (lf 9002857885867424759972))) (node (node (lf 9731940485) (lf 57730333745161) (lf 1425454) (lf 9731940485)) (node (lf 118209782145171) (lf 1728715) (lf 1130522264866586662) (lf 118209782145171)) (node (lf 59926672416781) (lf 16040927441) (lf 7674638242969750470664) (lf 59926672416781)) (node (lf 3825655861) (lf 3375425) (lf 8560262136579375169606) (lf 3825655861)))) (node (node (node (lf 1409392645) (lf 1126004373065187498) (lf 3244397) (lf 1409392645)) (node (lf 44531361898509) (lf 129755929673868) (lf 1130534357481406472) (lf 44531361898509)) (node (lf 19193389070) (lf 16443547813) (lf 1130533261190987832) (lf 19193389070)) (node (lf 8781505959783715651726) (lf 2023543) (lf 114360215797796) (lf 8781505959783715651726))) (node (node (lf 9597689991) (lf 1468229558448218118) (lf 3441023) (lf 9597689991)) (node (lf 14161207443) (lf 118761350267028) (lf 1130538755930636302) (lf 14161207443)) (node (lf 100067236438150) (lf 16577781927) (lf 1130531063778312272) (lf 100067236438150)) (node (lf 12282405043) (lf 2007257) (lf 8560262117887677497380) (lf 12282405043))) (node (node (lf 684626317392527492) (lf 57730333745223) (lf 94568603549726) (lf 684626317392527492)) (node (lf 30238650343447) (lf 9076798001593970114710) (lf 16845946950) (lf 30238650343447)) (node (lf 7046897701) (lf 1639370194860933164) (lf 101164197019656) (lf 7046897701)) (node (lf 65424767508503) (lf 3260675) (lf 7969930285327948841008) (lf 65424767508503))) (node (node (lf 11611021453) (lf 119310502109321) (lf 1490998) (lf 11611021453)) (node (lf 1253401) (lf 1594336947366314084) (lf 1130537658029604902) (lf 1253401)) (node (lf 130304007577765) (lf 1941737) (lf 7305793433487435923464) (lf 130304007577765)) (node (lf 466969) (lf 3178821) (lf 466969) (lf 466969)))) (node (node (node (lf 11074084997) (lf 12819292335) (lf 3309935) (lf 11074084997)) (node (lf 44533509398537) (lf 184723389874192) (lf 1130512367516958732) (lf 44533509398537)) (node (lf 999903581552427150) (lf 7047274535) (lf 1130517868833275972) (lf 999903581552427150)) (node (lf 3288719405) (lf 16577781943) (lf 127556637229126) (lf 3288719405))) (node (node (lf 10134610055) (lf 117661167575174) (lf 86871082516496) (lf 10134610055)) (node (lf 99516071190675) (lf 1761367) (lf 1130494776001740822) (lf 99516071190675)) (node (lf 3825524773) (lf 1621353597059760200) (lf 1130533263338471512) (lf 3825524773)) (node (lf 1482805) (lf 16443449529) (lf 8560081975002093977638) (lf 1482805))) (node (node (lf 900803498022609028) (lf 57729796874309) (lf 109961766567966) (lf 900803498022609028)) (node (lf 100615582834835) (lf 14564384921) (lf 16846258284) (lf 100615582834835)) (node (lf 7046832137) (lf 1957999) (lf 127552476479496) (lf 7046832137)) (node (lf 135802102669479) (lf 3490079) (lf 8560226100085774745656) (lf 135802102669479))) (node (node (lf 25840603766799) (lf 8560262142083443769540) (lf 1130481580922486792) (lf 25840603766799)) (node (lf 119307280507017) (lf 1990887) (lf 1130512369932877872) (lf 119307280507017)) (node (lf 8707709976289488486540) (lf 15638077617) (lf 7674737322161552801800) (lf 8707709976289488486540)) (node (lf 101717040857240) (lf 3293511) (lf 101717040857240) (lf 101717040857240))))) (node (node (node (node (lf 1106053) (lf 2056381) (lf 3318163) (lf 1106053)) (node (lf 96217938927759) (lf 1663115) (lf 1130504670667014152) (lf 96217938927759)) (node (lf 972878684850667668) (lf 7852630117) (lf 1130534360165761072) (lf 972878684850667668)) (node (lf 61026049777679) (lf 9224480056519836713138) (lf 8560262102494514708488) (lf 61026049777679))) (node (node (lf 13221798021) (lf 2621496) (lf 3449251) (lf 13221798021)) (node (lf 114908697043081) (lf 1728659) (lf 1130504671069667342) (lf 114908697043081)) (node (lf 125355869642884) (lf 16577798375) (lf 1130517868967493702) (lf 125355869642884)) (node (lf 3288702993) (lf 16577896633) (lf 6789194542823244169252) (lf 3288702993))) (node (node (lf 13356032135) (lf 44535120453701) (lf 100065222246416) (lf 13356032135)) (node (lf 12147957909) (lf 135804250415303) (lf 1130517865746268182) (lf 12147957909)) (node (lf 7046832167) (lf 1908937) (lf 1130537662458789992) (lf 7046832167)) (node (lf 134702591025317) (lf 1108019664322756792) (lf 7305739412282139934768) (lf 134702591025317))) (node (node (lf 9731940491) (lf 57730333810761) (lf 7896026214343152943150) (lf 9731940491)) (node (lf 118207768879239) (lf 1827027) (lf 1130511269750145062) (lf 118207768879239)) (node (lf 11745452171) (lf 16040960233) (lf 6789194527430081380360) (lf 11745452171)) (node (lf 9076653869361651826838) (lf 3424567) (lf 8560262135479863541828) (lf 9076653869361651826838)))) (node (node (node (lf 1204363) (lf 1466539) (lf 3342691) (lf 1204363)) (node (lf 783713206178758790) (lf 129756332376260) (lf 1130522262853320712) (lf 783713206178758790)) (node (lf 1540236) (lf 15638241445) (lf 1130517868027969592) (lf 1540236)) (node (lf 7010555477762724118670) (lf 16443662517) (lf 8560081965106489327636) (lf 7010555477762724118670))) (node (node (lf 4764852231) (lf 1459221259681832964) (lf 3416479) (lf 4764852231)) (node (lf 936845489248239752) (lf 14564237461) (lf 1130522263255973902) (lf 936845489248239752)) (node (lf 10847144912193109417990) (lf 16040911047) (lf 1130534361642156102) (lf 10847144912193109417990)) (node (lf 11879686289) (lf 16577798361) (lf 7969822192339821985828) (lf 11879686289))) (node (node (lf 4899086345) (lf 48933703852103) (lf 98966247473176) (lf 4899086345)) (node (lf 1220741) (lf 9076798002144061571222) (lf 16845766704) (lf 1220741)) (node (lf 3825606693) (lf 1941613) (lf 78074452492296) (lf 3825606693)) (node (lf 9002857885867424759956) (lf 3129462) (lf 7969876242132420296752) (lf 9002857885867424759956))) (node (node (lf 95117487743109) (lf 110514274869385) (lf 1474612) (lf 95117487743109)) (node (lf 100615985488007) (lf 2056403) (lf 1130531060959739942) (lf 100615985488007)) (node (lf 11068262641749675245580) (lf 16040927409) (lf 7969786148149640167432) (lf 11068262641749675245580)) (node (lf 3825655833) (lf 3408193) (lf 8560262142076933308496) (lf 3825655833)))) (node (node (node (lf 4630618117) (lf 12685058221) (lf 3260781) (lf 4630618117)) (node (lf 44531361898505) (lf 129756332327052) (lf 1130537656016338952) (lf 44531361898505)) (node (lf 104464276177038) (lf 15369543845) (lf 1130534360702631992) (lf 104464276177038)) (node (lf 8781505959783715618958) (lf 7986667575) (lf 101166881374256) (lf 8781505959783715618958))) (node (node (lf 10134560903) (lf 12027736550504451858438) (lf 3506559) (lf 10134560903)) (node (lf 945853788350218387) (lf 134154915823764) (lf 1130512368053829652) (lf 945853788350218387)) (node (lf 126455515504774) (lf 15503777959) (lf 1130534362313244752) (lf 126455515504774)) (node (lf 12148170899) (lf 2007225) (lf 6789194543922755797030) (lf 12148170899))) (node (node (lf 900799099506311300) (lf 48933166964745) (lf 95668115193886) (lf 900799099506311300)) (node (lf 47830836387863) (lf 1777753) (lf 16846028880) (lf 47830836387863)) (node (lf 7046733833) (lf 1941739) (lf 107761266884616) (lf 7046733833)) (node (lf 65424633159703) (lf 3547567) (lf 8560226095687728234544) (lf 65424633159703))) (node (node (lf 1155205) (lf 128106595131529) (lf 117661166649416) (lf 1155205)) (node (lf 48932092846101) (lf 1892581) (lf 1130538757541249062) (lf 48932092846101)) (node (lf 130303739076749) (lf 1941713) (lf 7674728314962298044424) (lf 130303739076749)) (node (lf 12416639157) (lf 3195205) (lf 12416639157) (lf 12416639157)))) (node (node (node (lf 10000375941) (lf 12819292319) (lf 3482023) (lf 10000375941)) (node (lf 79724190736521) (lf 1712329) (lf 1130531059214909452) (lf 79724190736521)) (node (lf 3557138469) (lf 7449927751) (lf 1130522266879852612) (lf 3557138469)) (node (lf 401455) (lf 16577650871) (lf 6494001601647080685604) (lf 401455))) (node (node (lf 11208351879) (lf 126457260597382) (lf 86871082516496) (lf 11208351879)) (node (lf 10268876947) (lf 65426915254343) (lf 1130500273559961622) (lf 10268876947)) (node (lf 2617548809) (lf 1908967) (lf 1130534362850115672) (lf 2617548809)) (node (lf 64324987412517) (lf 1908953) (lf 8560118003799113007142) (lf 64324987412517))) (node (node (lf 1006739467) (lf 44535120437257) (lf 1294366) (lf 1006739467)) (node (lf 118207768879251) (lf 14564384969) (lf 16846274670) (lf 118207768879251)) (node (lf 7046897673) (lf 1648378493627318318) (lf 6493992579054663139336) (lf 7046897673)) (node (lf 7010591510958326464662) (lf 3326247) (lf 7674737355146901635140) (lf 7010591510958326464662))) (node (node (lf 87420906365067) (lf 8560226109437932765320) (lf 1130485978969063432) (lf 87420906365067)) (node (lf 119307280490633) (lf 133056612319460) (lf 1130517867491098672) (lf 119307280490633)) (node (lf 8707709976289488437388) (lf 1712305) (lf 7969885227341442498568) (lf 8707709976289488437388)) (node (lf 21072592938) (lf 3178833) (lf 21072592938) (lf 21072592938))))) (node (node (node (node (lf 1138821) (lf 1564851) (lf 3514795) (lf 1138821)) (node (lf 96217938911371) (lf 15906463941) (lf 1130511267736879112) (lf 96217938911371)) (node (lf 12617678988) (lf 7315693637) (lf 1130538758212337712) (lf 12617678988)) (node (lf 11142328842871013457958) (lf 2007157) (lf 78074720927756) (lf 11142328842871013457958))) (node (node (lf 1105927) (lf 2621488) (lf 3187075) (lf 1105927)) (node (lf 114910844559497) (lf 16309215443) (lf 1130511268139532302) (lf 114910844559497)) (node (lf 125356406513796) (lf 15638257863) (lf 1130522267014070342) (lf 125356406513796)) (node (lf 401425) (lf 2023657) (lf 7969786163542802956324) (lf 401425))) (node (node (lf 1122313) (lf 48933166964805) (lf 100065222246416) (lf 1122313)) (node (lf 1253525) (lf 118211661586583) (lf 1130522263792844822) (lf 1253525)) (node (lf 3825524745) (lf 7449976939) (lf 1130538761970434152) (lf 3825524745)) (node (lf 134702322458773) (lf 2056435) (lf 7674674293757002055728) (lf 134702322458773))) (node (node (lf 95117487743115) (lf 48933703852041) (lf 109962840309806) (lf 95117487743115)) (node (lf 118209782161559) (lf 1827019) (lf 1130512369261789222) (lf 118209782161559)) (node (lf 15772016811) (lf 1958125) (lf 7231916385199915925512) (lf 15772016811)) (node (lf 9076653868811560468630) (lf 3391803) (lf 7969930297422576746566) (lf 9076653868811560468630)))) (node (node (node (lf 80273610948740) (lf 2056371) (lf 3178857) (lf 80273610948740)) (node (lf 1187857) (lf 114362766885004) (lf 1130531058946473992) (lf 1187857)) (node (lf 12617678988) (lf 15906676933) (lf 1130522266074546232) (lf 12617678988)) (node (lf 8781505959783715651750) (lf 16443547829) (lf 8560081966206000955414) (lf 8781505959783715651750))) (node (node (lf 4764917767) (lf 1459221259681832964) (lf 3359103) (lf 4764917767)) (node (lf 1204243) (lf 16443285653) (lf 1130531059349127182) (lf 1204243)) (node (lf 100617059360903) (lf 16040911015) (lf 1130538759688732742) (lf 100617059360903)) (node (lf 3691421747) (lf 16577667257) (lf 8560118002699601379364) (lf 3691421747))) (node (node (lf 84122371432583) (lf 57729796874311) (lf 109961363914776) (lf 84122371432583)) (node (lf 1482901) (lf 9076770979996205891734) (lf 16845832248) (lf 1482901)) (node (lf 7046832165) (lf 7315742765) (lf 90169080578056) (lf 7046832165)) (node (lf 9002839869819446395028) (lf 3129454) (lf 8560172052492199690288) (lf 9002839869819446395028))) (node (node (lf 11611021453) (lf 119311039013063) (lf 109963377180726) (lf 11611021453)) (node (lf 118209782145159) (lf 2056395) (lf 1130533259983028262) (lf 118209782145159)) (node (lf 11068532859376786292772) (lf 1958097) (lf 8560081958509419560968) (lf 11068532859376786292772)) (node (lf 466997) (lf 3473729) (lf 466997) (lf 466997)))) (node (node (node (lf 9463472261) (lf 1548469) (lf 3309933) (lf 9463472261)) (node (lf 44533509398543) (lf 1712209) (lf 1130538755527983112) (lf 44533509398543)) (node (lf 122058542669974) (lf 1892455) (lf 1130538758749208632) (lf 122058542669974)) (node (lf 8781505959233624260750) (lf 16577880247) (lf 108864805060676) (lf 8781505959233624260750))) (node (node (lf 11208302727) (lf 1468229559387742214) (lf 3539327) (lf 11208302727)) (node (lf 10182836929063844724740) (lf 134154513055892) (lf 1130531059751780372) (lf 10182836929063844724740)) (node (lf 126456052375686) (lf 9076870068535266164902) (lf 1130537660848177232) (lf 126456052375686)) (node (lf 12282388627) (lf 16443580633) (lf 7674638259462424887334) (lf 12282388627))) (node (node (lf 900803497552822404) (lf 57729259986953) (lf 98966650126366) (lf 900803497552822404)) (node (lf 47832447049751) (lf 1549287205854838808) (lf 16846094424) (lf 47832447049751)) (node (lf 3825606665) (lf 1941733) (lf 108860778528776) (lf 3825606665)) (node (lf 11437512781245968695318) (lf 3277077) (lf 8560262124484747264048) (lf 11437512781245968695318))) (node (node (lf 1417357) (lf 119311039013001) (lf 1638472) (lf 1417357)) (node (lf 84122774184073) (lf 1925349) (lf 1130504673351368752) (lf 84122774184073)) (node (lf 6936768500368374268044) (lf 15906513073) (lf 7969876220142187741192) (lf 6936768500368374268044)) (node (lf 12416639129) (lf 3293509) (lf 12416639129) (lf 12416639129)))) (node (node (node (lf 11074117765) (lf 12819226783) (lf 3178869) (lf 11074117765)) (node (lf 97316511015049) (lf 1712273) (lf 1130485979371716622) (lf 97316511015049)) (node (lf 125906229502117) (lf 7986798663) (lf 1130531062973005892) (lf 125906229502117)) (node (lf 3288719377) (lf 135805995245751) (lf 6789149506826970382372) (lf 3288719377))) (node (node (lf 13355835527) (lf 1035945575462789254) (lf 6420241635954756255760) (lf 13355835527)) (node (lf 12147925139) (lf 48934106488855) (lf 1130504671606538262) (lf 12147925139)) (node (lf 7046750245) (lf 15638257865) (lf 1130538760896692312) (lf 7046750245)) (node (lf 101716973740197) (lf 1908921) (lf 8560172046994641551398) (lf 101716973740197))) (node (node (lf 9597722763) (lf 57730333745221) (lf 95669054717996) (lf 9597722763)) (node (lf 87421443301511) (lf 14564384921) (lf 16846340214) (lf 87421443301511)) (node (lf 10920940896786848202788) (lf 16040943791) (lf 6494001586253917896712) (lf 10920940896786848202788)) (node (lf 9076653869361651925158) (lf 3457321) (lf 8560181070686570725444) (lf 9076653869361651925158))) (node (node (lf 96216999387275) (lf 8560262142083443769480) (lf 16845438984) (lf 96216999387275)) (node (lf 119309428007049) (lf 7315726437) (lf 1130522265537675312) (lf 119309428007049)) (node (lf 26941189316623) (lf 1071986469257216176) (lf 8560181037701221892104) (lf 26941189316623)) (node (lf 1564861) (lf 3244369) (lf 1564861) (lf 1564861))))) (node (node (node (node (lf 1204357) (lf 1564843) (lf 3162467) (lf 1204357)) (node (lf 96217938911367) (lf 15906513093) (lf 1130512367248523272) (lf 96217938911367)) (node (lf 1212556) (lf 7852564549) (lf 1130511270958104632) (lf 1212556)) (node (lf 97318524477583) (lf 1675403390463279156) (lf 114358605185036) (lf 97318524477583))) (node (node (lf 4764803079) (lf 1613893) (lf 3219847) (lf 4764803079)) (node (lf 936845489248256140) (lf 14430134419) (lf 1130512367651176462) (lf 936845489248256140)) (node (lf 1026919682631049348) (lf 15638257831) (lf 1130531063107223622) (lf 1026919682631049348)) (node (lf 11879702701) (lf 2023641) (lf 8560081973902582349860) (lf 11879702701))) (node (node (lf 1677860873) (lf 57729259987013) (lf 117657408552976) (lf 1677860873)) (node (lf 12147957909) (lf 122609976533143) (lf 1130531059885998102) (lf 12147957909)) (node (lf 7046897703) (lf 16040960235) (lf 1130537662727225452) (lf 7046897703)) (node (lf 6936804533563976614036) (lf 2056427) (lf 8560118009296671146032) (lf 6936804533563976614036))) (node (node (lf 1155211) (lf 57729796874249) (lf 117659421818926) (lf 1155211)) (node (lf 100615985488019) (lf 2056415) (lf 1130517866820010022) (lf 100615985488019)) (node (lf 1417261) (lf 1958121) (lf 7305703361494888349704) (lf 1417261)) (node (lf 1515577) (lf 3350935) (lf 8560226107782356140102) (lf 1515577)))) (node (node (node (lf 4630585349) (lf 2056363) (lf 3211625) (lf 4630585349)) (node (lf 9346855575561) (lf 129756332376204) (lf 1130533257969762312) (lf 9346855575561)) (node (lf 19193389078) (lf 15906676901) (lf 1130531062167699512) (lf 19193389078)) (node (lf 8781442908838841073806) (lf 2007221) (lf 96768029491236) (lf 8781442908838841073806))) (node (node (lf 4765048839) (lf 1646789) (lf 3383707) (lf 4765048839)) (node (lf 10134659219) (lf 134154915823812) (lf 1130534357884059662) (lf 10134659219)) (node (lf 127005875364007) (lf 16577781959) (lf 1130522267685158992) (lf 127005875364007)) (node (lf 7717953587) (lf 2007273) (lf 8560172045895129923620) (lf 7717953587))) (node (node (lf 110510650499205) (lf 44535120453641) (lf 1245208) (lf 110510650499205)) (node (lf 1237015) (lf 9076798002144061472918) (lf 16845930564) (lf 1237015)) (node (lf 3825508361) (lf 7315693613) (lf 96766150443016) (lf 3825508361)) (node (lf 9002857885867424645268) (lf 3187075) (lf 8560181059691454447664) (lf 9002857885867424645268))) (node (node (lf 1187981) (lf 114912455614601) (lf 117659958689846) (lf 1187981)) (node (lf 7895918115861830975622) (lf 137453853360330) (lf 1130534359494672422) (lf 7895918115861830975622)) (node (lf 97318390243469) (lf 16040730801) (lf 8560117987306438590472) (lf 97318390243469)) (node (lf 3825639449) (lf 3522881) (lf 3825639449) (lf 3825639449)))) (node (node (node (lf 10000343173) (lf 1548461) (lf 3285391) (lf 10000343173)) (node (lf 44531361882121) (lf 22549241872) (lf 1130500272888872972) (lf 44531361882121)) (node (lf 122058542669966) (lf 7449944167) (lf 1130512371275055172) (lf 122058542669966)) (node (lf 1450033) (lf 16577781975) (lf 127556503011396) (lf 1450033))) (node (node (lf 13355786375) (lf 127008023060679) (lf 6346391609265000529936) (lf 13355786375)) (node (lf 10268876947) (lf 134154915709076) (lf 16845553686) (lf 10268876947)) (node (lf 3288653861) (lf 1908841) (lf 1130531064315183192) (lf 3288653861)) (node (lf 16308953267) (lf 16443580601) (lf 7969786164642314584102) (lf 16308953267))) (node (node (lf 900803498022609030) (lf 48933703852101) (lf 100066161770526) (lf 900803498022609030)) (node (lf 87421443301523) (lf 1777879) (lf 16846225512) (lf 87421443301523)) (node (lf 7046897713) (lf 1941677) (lf 114358336749576) (lf 7046897713)) (node (lf 101717107859607) (lf 3359007) (lf 9076843016143592292400) (lf 101717107859607))) (node (node (lf 1171471) (lf 128107132035209) (lf 1753174) (lf 1171471)) (node (lf 101715094462601) (lf 1925351) (lf 1130511270421233712) (lf 101715094462601)) (node (lf 8707655931444491223180) (lf 1908945) (lf 8560172030501967134728) (lf 8707655931444491223180)) (node (lf 12416622745) (lf 3162439) (lf 12416622745) (lf 12416622745)))) (node (node (node (lf 13221601413) (lf 21475295280) (lf 3277173) (lf 13221601413)) (node (lf 114908697059465) (lf 1761491) (lf 1130494775464869902) (lf 114908697059465)) (node (lf 98967590576260) (lf 6912794663) (lf 1130534361507938372) (lf 98967590576260)) (node (lf 3288719377) (lf 1112522164304265398) (lf 7969741127546529169444) (lf 3288719377))) (node (node (lf 11208417415) (lf 126458200121478) (lf 94567664025616) (lf 11208417415)) (node (lf 1220755) (lf 65426915254295) (lf 1130511268676403222) (lf 1220755)) (node (lf 3825606695) (lf 15638257865) (lf 1130533264412213352) (lf 3825606695)) (node (lf 103916265447589) (lf 1777849) (lf 8560226090190170095654) (lf 103916265447589))) (node (node (lf 909820592747806859) (lf 48933166948361) (lf 1409068) (lf 909820592747806859)) (node (lf 100615985504407) (lf 1777865) (lf 1130500274633703462) (lf 100615985504407)) (node (lf 3154485291) (lf 16040911023) (lf 6789149491433807593480) (lf 3154485291)) (node (lf 9076653869361651925142) (lf 3391789) (lf 7969930296323065118788) (lf 9076653869361651925142))) (node (node (lf 87420906365063) (lf 8560262142083443753096) (lf 1130494775062216712) (lf 87420906365063)) (node (lf 828746454143238280) (lf 7852597349) (lf 1130531061630828592) (lf 828746454143238280)) (node (lf 61026184060967) (lf 7986913395) (lf 7969930263337716285448) (lf 61026184060967)) (node (lf 1548467) (lf 3260753) (lf 1548467) (lf 1548467))))))
set_option maxRecDepth 524288 in
private def p11066 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x49c31b8290870301cc08341fb865e0e020ddc15f03f501d61ab807482db0f7c0fd81bb02d907760db81dc84270f5c216821287270b7c22941df836a077a192c32505f507561c981d50c750e261858124854306dc1c482a088630f5c21684310416084a072c39b01ca185405a867685d30ac417486088aa3008c30f4021839600840e4429185220ba415a44058b4e00640e3404780ae011c2a840d184461014068429982c6019c14c468386b201dc0c742b1845e0ac22fbc5f7079918fe31f83cc8b4f071c2d381228d0306c41c6838b0c9119fe14a837c81d703ac073800c826b06440c5832d026918b62d3862d038d10c61eb842d0861169e0e383110395166e0e4830f0cd505ae0af816a885f10bc112455b82a216e20a9c2eb056104ee0a985a7027615b20a9c55b0292054c2cd467d867a0df233dc0e100d5156e2ad813d0ab919e60aa8159028216ea1ecc3d9079919de16e82cc8ceb091c2bc4673802a0142331c6350906055c2464635890213d40ad84fe889b18ec06a83d887cf00d421541878362061c1f383c50c69011e023804b089918d60d883e704320f1c324417786ae05da01cc031007204022fbc66308690f661ec810e88630f2c31a810e84270f342fb8110830f084c08e838d0391037606e8186853f00c402940c981ae191a043c2d9053e10c2042c087010902f605e80c9001919c62028224810b0214006466f81720032336c1f10b2519ae0e481cb0042048a334c1b30019199e03c8110805710341fb802a8ccb101410f461b861a09fc30d8278842300d409841bd837a084215bc2df056d198e1e9822280eb085c03a81788c7b085431e42b7845e0ada324c2fb0c9204bc0ee4649872a0e6417d435d86ba0d7c17d405b871e016a20dc3170835081e14f82068c8306ac32045b1806e198a07ac03301e908ce0168232882b008c2d843dd80860f72093c023024d0336084810b00ba032a02dc1b1019a1052008c06f0cad000602d80110001034e069810e85df0e3c3244285850a0bba331c26f0cb919860c1817288df000c11d4453845e09fa0b9c1d308c1007600e817282e3008c0b84417882e0e1a0b9c30f02e6048a15ec2bd03a611ba1fec18307fa114a326c01902e305c4326465f8782072a32ec0a3002a014a32dc1c10565022e001808a8c0b101411140b580861812000c001016910560f981ca868f0d1c30643f5882a0fd411543558586077a1a9c35306aa0bea32cc1630321195610d80eb0225081e16c8654832717842c082490bcd063e0c98207031d195e06281068cab0314158461d8c3a0632329c06f020d194605b82a70165193e01d81308c9b0c3c09145f780ee17da1f1c30f024101ae09683e280cb01ac032800c8c970ba41474649818e0aca323c2a3016504ee09d85b88c8b0704321c021024919061ab807102f118fe1ec81108c7b0334084463b87260f2a31cc01900a918de010811e8c6b033c1c881de8c670c2c09040f581ea02ba318c30b0c5f00640914433807a10ca316c01d024518ae1888120838b008418881c502490a0614083488c5306c40ef462785e608ea312c0db0165188e18581228c4303d4028461f862604922d8c313024516b601980f700a1168600c811e8b3b0d5c1be44678362071a215c331026505960b282fa884b050c2d844218402042a20dc2fd0671102e195823e881307f40f243fd88ce035423043e5836a02ca1eac3d50b5a16740a185a2831300d40c442998506017a118c231084a0a62031c06300190f561ea85a7027e16821eac14702ae166a0c4c189065a04ca000c3d500010f76199823c87a3106c1ee41fb885607ea18fc42107f90bc620582f08637102417841fb87ca07ea000c3d1000100ae015831a85430f14150402f805e0c7a1c1c3c507050d261e383488c3b082c10381dc830f035c006417b806a061c099417782ee08040bd461b806e08fa30cc03708670cac11d43e7843210ca1edc3e707b5075e0eb85f48c2f00f411f416982d20c141a8440381f6100a30ac39b03c1184e07a80548833005c0284403802e0152164c2e905ca0b221fcc20b03150d461a2835086370c6c118435b87f20d6c2018418845b003c11642cf81fa015a166c2cd05c60b3a213c043084d08ce18e82c1046503e607c81e3806601520f0c1e1040a078a308c00301dd073e01e823a839b073c0ff81cc8beb010c2fa4431818a0aca211c01d023d049e1898126883f0d841be43e38432076a057c0af01dd07560ea843108460f8a150c2a10705022602e8088863f0c7c1184417882e107a307c1b10421183619682fa8c1700d4099442587ee0fea1c0c2fb078a0e0417743f7884a0fda203c21b080d1826117828c81a3034408746078032016618881c30249015e02c800300ad181619981328c070c9c0994601836e08422ffc38f078517f60d881dc8bf7008c00643f588060fd22fcc3250475100620b84008bef0d640c84427866608ea065c0cb017e00321eac41707a91046210841087e7109c1f945f5866604d21efc42b07bd17ce0b0818c8be305840bc4433836205841098210885f10a41f540c3842a030c084440781be04521f7c43504420f4e1e983ee879f0f3c20382f087c310bc1f04429885610a2202c3e907af10bc1eb43d9886610141ec442d885e10b22f7c075042e042a2f6c0c50211) (ReplayFast.packedGroup 6 0xf04262406589921344104820f03160f1c1e282e7041a0bac03284ad09420c2c17d83230642079416884b10ac612ba032c209041e062c10482e702320f1c1e2820d05d6135c18582fb06460c840f282d107fa136a01fc209000200c40198035004a0f1c10783c5041a00fc25384e509820194293830b06f20bec0c584f9064605f4048c1e502e614b2032c001004a00d427281470a1203f4032403f800200d401f8251048e02440f38147013b080c10684e909c603ec2ab40918406083403280fd01f6155c2834065804a0bac2ba86070cb500fe01f837909ad00fe000820900620b9c0198119006a0094107820d05d6062c01f84d706460c840f282d103ee014c28184a109be0ff425d4053841208340f282e70232013425c813f09790136026849f027e128a026c04d09c213cc27782c103a20604231404d87fa04fc289404189d604fc287403f8412083c0008031006a062c02683c7078a0bec185811d03c213fa014c51d048614c2000c2410032014c02a820f05da080c1068001005200fc0b3812b0aa100fe176820f0482006402980010052002c02a8025040608340a2840301fa00fc032862d023d00fe00c824100aa0094176820f00a60004014814501fa03e4104805f013a01f402c842b007e133c12184d0807f13ec285813f09cd00a632e809f00bd000600c824100aa03c40298025041e080c104820d05d6003405680410142059c32e809f00b206e404880b301ee0364202813502f200fc143800109fa143409f84e88003070c2728499094e12cc01480008387091427184f7027e141a0b3c2410032015401282eb028a0bbc2a840a185da193405280a1051d05160a281670a4a090c297416784ae091429141458a2e1464125851a80b3083c101811f024a0c3c0bc404181f2100c0594025804a133c1208059008210f410782030c821052095c2a902550166012832500b214741898551047a13ac0e0817102d214fc0b38303028a150a0e0c325062608f4275814109fd05a6176817102d20a3a0b3c059064a009428e8313047a13ac2a88167028a07042a14145838605120e0c2eb070a0acc0e08145828a143a0b3c059064a009428e83130a420cac2a082870a7e0d1417383c705da07ec2a283150aa206e4154854306fe0e1c1e7841c80b30094120826704d2073c0ad814900b2109c2714059878e0bb41738023082a0c4c2a8852102ce08f40fd81b906560e7c27084f309de01641a884f108260dfc20b41cf804a073c28d83b107c5073e2a8838f05f901060128325091a12142a8804105fe0e3c2494041804a1214189823d08fe1484195849105ce0f1c17681fb092a0c540118325091a073c24482870082123c208834506360dfc2498059028e120a0e7c521062a15440dc826309160aa4249837f070e10741e78345091e050c0b88480808314841958491082a059c1438351091d00961e3820f05da0f141738209041a0f741308025047a07ec17d832b039e010401e803708f607940ca847908fe12543308490839f0f741308025047a090412e8259039e12241bd82c388fe050c24041cf847a083c176820d05d6006421e8123039e03e420180b3001a019402f809d013e13ec0a184e6839f14bc05284fd028613a2095c40301fa072a012c3dd04b209741308227048208241068025091215bc00c803700aa03e407e83550a16051c273402586220c3c1798301041208340e78627004a0104021803708f611fc245848f092611e418c832f09220d140c1812b092a0eb40ed82c282570dfc0e982f107b604aa05cc20f05da080c21e85b100aa029402f8179001a02e408f43dd864a135a1b0c1b900aa03c410782ed013e028c256849b00be00a40068091015a000425a432586160c92197c36f06c10b0e1e2832f05850d562fa835507b908f61e383c504790bf617e82ff0a8e0a1c29a4361878e083c104832b0866062c1b04325878e0f14192439f89ce138c14384ec85870b0c1cf456383a60b042b1456f8ade146c12c852e8aeb143412885088adf097413185188ac705fc23145618ac2093412c85168ac3148c12385188abf157c12382510a35157e292825d0a2d14861e383c506260bea1f1c30105fe148211ac03507c500b601682c104690fd601980170c2505a60b784148027004c1fa8168807700ec30140c98176032202dc21500b50ab60a681370b7d071e2ba82590b0506ce0e482ad038d02e605c81b28aaf0aa40e5423d86660bea015c02b08350816179823c837b08140fe81c8827704ec0de84ff0902152e0a484de859b0b3431a454984c2177a166c66302aa056428742118a9208420dfc1a5037d0a9e06782cc83670a9c0d9442b8c9e10ac314430986120c2c0e445498cf215240a181570abd152633c8561027e15ba05ec2150cd202f40e54437861e18ba0d9c1b30c4906fe0d084368037006c33740938bca17ac12a857e8123005c3378054811f06fc0488587011e155a048c0910126152221ec03707c7006402941bf8b12161404b854a837b06fc0de4211842216cc2dc815b0ab90846108856d028e158a108c149028a171a0f0c1a503c1042e037810a83c3066c0d0843c826310541f18423052503fe070812d03c100fe0988211007e03fa1c0c0c107010fbe1f7863a83ab03540ea4453802a03fa218c21908610a4631583e30846)) (q (ReplayFast.packedGroup 6 0x740128325038205c429f4025801e1484294852702e20c9c27c814109c9007600d800f0002004c00e852902e2056427c401d852a003c0b4800f0aa2006c189823d066e00a200dc00f0002004c189848f090e05c4192823d05861232000c045001e148418983c7078a0004193860d001e105414a859c8003000400785210036009400e8027001e148418a8001046100961078209090211fc2468321031a12440bf833d08c900760098099012e140400e849680370cdc007855100520b0a009c00f069601141898013005e006c240848d052a0f1c1e2814308fe18341be401b805e003c20a834b041e080c02281790a4200fc028832d0036149c27c814309c9006e007852100a20ca419684150696083c101804502f200fc01780230002006c038804d0b5a0092026c209041e062c173820d05d6046416881e5009a09c4029805900ba019404a817d0872111c06a84b880bb127c24e81d309610166230819d0885014e104820d03ca13f426f8505057a12ea028c34b008a00bc33f401b801e1544011820d05d6006a01fc00f082a09ac038843c803700c404d805d011201442fd80dd003602ca017c00f082a0d2c1078203008a05e40098521062a1544000832506420c9c017827300e2015c063803e809b11cc236844d08b100be2438481092211fc1a2817f06b600ba022c29502d2003a021c5ff0aa1010632282b2805301141078209059a056409d4025899a13240a384d68027003c1a5829502d214840098025064e0df2012c4c90282132a009c00f0a420cb419084d702921322007c00f052a0102007c00f0002134c014834b0086013401285270a3a123418280530b62004c0484025864a121c13b863106d2009402c852a809b010c269800f009a149c1de800f0a120de40aa84f8809b0c9426b8043809a134c021809c806700cc310409d801e1344048836d09210246137861909b5010e02684d30086003c1b6852a80870134269809109b60dbc02181590a95024602684d301220dbc0ad851281230114048404d89a601341bd84ca80b300641ac8001041e082411a829f09ca129c0ca818308c9014e02984ca809b134c014834b009a016400c803704de10f404f802501720814091405980b20564242404385ce0bac19985f50086075c0ec823b047e09b41654059862e0162048c3370599013600784d08053003c01483730a5100a619280290a7e0c3c1ba823d09fe13ac0a0848d003200dc137843d06c20492014c0290099014e13780a508790136026823d061e109c1378052809b132c0a184c88057026c339400f8082003c169804d0055014e24781590a0101360e281528057003c16982eb055d003e000800f00a60134048850d0a7a056c0a38157091613a427e833106ea06240bd85390a7600ac2554091809a014c00783a70a2a056c0a38157092a13cc13a8235014a132a029c00f09ba0eb400783a90a79003e048800f099e014c18e805980020c0419c840f07e608a2029c37700b2014c1dc831d05d6150c246830706fe02741f882b50c8a0c3c29f83cf068a0db42a0409d860e0004116405989ae000418e8301067210341fb8233096d003e28d83770a6e024402c848b001e0c04000815909fa08ac1ba836f07e614e429d840f0835024604884d48027004c24d4091809a02441bb8301063a000419c840d07ee08cc04e837b0599027602984b68123141c1bb851d06f6055c27b405985d6181c1574053803209d407c404d86ee135a014c37509b1009610782030099000601480530aa20004012803f0556134423e825309a9014e000802509a211f412484ce80830bb4146801d051500fe101820d05d60e3c32f82b28053135c012800109a2095423e4001804a090410782030032000401f8389023e1544092830f0052149c2b0855f0082015c026c0a3014a05e2020c03509ca03f40a38508805300fc2a880190712000401a8025048200a402680590146015c2678247048a13fc29b80fd00810136012803f0aa200641c48029000200d4052804d048e135a026c2410a3a138c2af82cf028e141a01fc209000200c41738033023200d4012820f041a0bac01f804d00a605a40a2802907560dac0f282d1032a024412184a909ce130c1fe85328123083c104819505ce046427184a5097e0ff428f40298ac200a2029c03f004a014c18583130ac2149a029c04d0c9a00fc00c82ed024605bc147404d800200c4012803f006600d41078209041a062c02681450ac2014c25384e5098213e4293817d07560242029c025007e01342b083c7078a00a4185833b05f5013601f82410406083420a805300ae031c050804d09f6092c27e80fd0aad01360008035007e089c12084150a42014c02b80a1013a00c401980ad00990276273824b09d203f404e404d8482015c104820f03160b9c08c820d093a12a4125824d0956135c07e83ab05b20c840ed804c815b000420a80530412083c0188035031605f40d2844081430094000803f082a014c104820f006200d40c58523094e139427c817d00cb02542204053841e080c320403f804a09041078203007e015c05180a509a2014c12384cf082a0a1c0bc4053804a00040188035006600fc1208057014602942688209041e062c1e383c504060b9c1758065098e12ec318830b02f20bec1438323064212fc168824500a6) (ReplayFast.packedGroup 6 0x1ec1f483d70221009e31e846b08ea0124078808d0c7a011402b854f034e01042a68121082a0c2c08f82f308de009a022c197008a0fa41eb842d05ae027200dc01b08e90106235811b08bd006e00d8067008201cc2bd408b823e108c00c80aa810f0864065408583da112a039c067049a160a033c01b0082098c125857c8083099c132811880370394049826904a6179a009c0670026006c02040678026019c12d82430af9019e2bb824f0bb901360b280ba806f0d740b28190803f013423b82dd018a021c2f68657040e07fc00f8067010a035c06d803700e60e8c33b408587020404083806701b501ce062865705b203ec08180e300e501fe06880c1010a01fc12d85e2810b099c2a4404d8186013203ac39501590136235804d012a022c0428075012e115c22881e903460fba04bc04d012d022e0268095088a06b40f4808503aa10ea026c1f5012a02cc15c8075016e01340df808b03da08841f482e1017e0a4421685ab07960aec1c885a901fe08e2026c07503ea037402683e903da046c1708291013616aa06ec07508bd02de04a8075087e07b40d0822107d20b8421680b70795025e04b847081b318f423540958072116c2348095089102de1c886570bda031405b807301c2040401a810480f301e423440cf86a60bec1a0837c80530ef401440bf86860a6c067822f05be02fc13c803700e6182407e82e881af036c328800c81ab0bcc17a841e81a7086430e40bb868202ea060c2d301d5022600b808881770d9c08440b781b202ea04dc3d7085a026c087402983da00a204bc1e9012d02ce06f81f501aa03042298106810b0e0405980d7010a0372059c21d01a6045405b80f905c602ca06ac40701be039a04ec3cb021e02741c8812a812f035404b413182ca0a02094c5c30ace056c2e74001836201b400081c88233093c2f44021841608040104117861219aa086c33b06a5042e18483c2814700fc2d0821080e30e541504017853a01c41ab80a3002d01a61c08653021602dc0ff867b00d1029e14e806f014d03260b2818c81130a74098407d81b2077a034c00d00fa0a62030c46b0356117c0f68197035608841f683d107d60f7c1f483e1053a023408d810d02be01a4064806106960d341a78089022e06ec0d78297063e0c6a08bc129030a0c5c0ae410d835211a2068c0eb01a104160ff8408816707fc05940eb81d6045c03f40eb84ae098c132857681cb160404982510af103460e3857e8117046c2284005800a022a066c07d0cb102ee0da80bb0c8d032e1fc81e4814b0294111407f8bc217ac12f858080f707bc10f4069833205aa02fc07f00be01ec06680d1019607fc034805301d6191a05ec16300d901960b18201021a019404080ca80db086430740438352085c0b0806d0172010c08c86430209026610c81a9042e058403680bd01ca046404c4065843206a40328659025a032a095c427054d00ae018802a81230864048412382461642092c237067e0e5c19a4123855a16d409e85d2823b0a941ce80ac804b00942d285b7027a175208cc179061e05d208bc26904ba15ca084c37106760422013c1170232091c01341198b3209842aa41178b2a165c12a855281d303b4074800c82130d2417d40fd8506032a009c1930036004c2ed40db81c6036c00640fb81b602dc08140a1825e028205fc2a3017d03e605b810881cf034c17180b707c903961e28600819f08bc16f80ce819310a40b683c880eb069c03a4085810a0a6205fc0bf056101ce0338073001900e606285ed0702195c0ff80670192037400681fd05c200e408940d3843a0214089405f80fe086c089811701ce0b94029805f01a101fe03f865481a3032c083409b857e0f2a012c0250135033e1a1829b04fd02f610b806d0179017e029842100bd031e10a810a817b069c2f840a38aa20a4a007c00f0b2100ce0f980bc8037096400d40178356028a004c0170065001e0038008817b086434040b983e6061a056c1b70705029621883e880eb058403a40a380e205da021c2170085028610c81e4813f07d4072409d82221a0c1e6409b884a167a04cc191068e062a04bc605021d01ae0d8806a812b067c33886668017033c1ac83d88013002c00480bc81230bdc0f981b105f20bcc324403d807a08e2044c293024e1642032c1a9031d018e0f985fc80bb07ac0684059806a0bcc099405380d2018a028c0070c2101360d18224808b07bc111404380da05d201fc3d5007e052c0a681370b7500fe01f81390ab5010612682670ae100fe2d9813d0b8d00be33280d2805b01dc31f401384aa15ca007c013001d00a608d81a10b45009e1248558804b053409b85c080470c74016401d837a17f200dc2610ce9004e0a6800f02a21712007c5d90296174a000c00109a6003c20a8287041e080c144837b02f100060078551082a008c101820d052a0004009827105520aac0b481cb01fa015402b803100e2029a009c01b0026003c290802500520cc40138171003900a6012801b066e010c007402789da051c28840258002003c18982eb0c0e010200ec01d09ea051c26f401d8286055c270401b8002003c00d827309ad006e000800f0aa2105400e820f04060094063801a804b080c106838f03950076007800106261054107820305d6181c32282b301fa006e32080568003004c00780010036))) (q (q (ReplayFast.packedGroup 5 0xa74005822307d20f5c00b8009000217dc03b835902220df4228802908a9005e14e8061024e047c2d08633000601cc009400d803e112414e8061075e0df2005c011001604bc038835280170d9400583a9002e007c2248061031e020410c818d0416033400581f5053a079401080e9001a0efc1d9811d02ca0c3403c804f0049003610c83b7023a0032010c01f089201840c78081031a082c004861701de02c401083b707060032010c20b003e112414e8009077e0ecc00d8383008a186c0b24017803e1124030818f010208640c6820f0416002c0fa8009073200bc05083b3002e00f405782b6802f007c224829d00c20cec1df81f500f60494012400b803e1124030800b07320d7c069400b8432005c00f844900c2002c006c34106c60322005c219002e00340054017872a0772006c01f089201841ae830f007d002e00f844900c208640c685f301a6082c10083a10b36028a003c02d00030004008801f0892018402d84690112005c0cd809a8003004401c8001003e1124030821904460fa4109801f089217dc1ac806f00c9000600f84490022026410c806103ce014410a81b10122000403680bd006e001c2cd8021022e00341be800b00d500e6004845a805718bc21b80d4802300ac00f8011089100ce1a0833b021a0d7409880ce8057113c004802a8063007c2248061034219b2013c08b0135007e00f8009004e113a000c3c7041e080c0f98033000100ae238805d08b500560f880a4801318f401c8051001201842f7804900bd0026004829b001211240d2803900ae012c1bd854e801317bc14880390012015c224804b00821532004c039005607e410d8009077a0e4a004c449002a041c0048031083100ae01c809d03e202fc0238448802b00ac00a85ad0225012602480828013044c0838009011d017e2c9805f03f10276224801f089d009603c86390049021e04385cb0ba202742b540a78736018a04dc0410b1d009e013845a810f029c04d80870ac9029e2b480a70b91024e1da811680c3031c030408d8ba6024c2e74025804a048c04680870b7a173409b85ae8157090416a40a784be11d2025c04b08e9027612d84748137099423a4097849e11d204ac24d08e9024e1258474811b098c23a404581ee011200fc08d003d021e12b8474810b03b4040812d010d020e0d0819b08b901fe1c6810a80f70b14163828480f301fc13f847480e708e4205867d047d019e20a81b2806f0e341c5803680a307c4042401b84fa006a024c0830352029a009c27b002611d2022c05103c500be19d839906be04bc19a4027834a011406c81ef005e11dc05f8026808b18f42358079034a) (ReplayFast.packedGroup 4 0x4e0f981b10c2a00fc053834303fa119c049806707ea021a001c39b013e07cc0d880030c2a004c053821103fa18bc00c81e305b601fa006c00b000e00440f98083003e112414e8061001a000c009802b0421004e20a81f303620d0c318808701260eac0fe80628007105405a80150026188c0018602802b0164317400d8016001c00881f30106007c224829d001201842c7800d02a2053c00b80b5002a15b400785cf07ce175c14b83fb07fe0fdc20080230b1a03d40e6858b07621754079808d057602aa00ac007002e007c2248061053a005401d80a8802f001c041801f089201842c7800d0272053c005801103e600fc2ae8015800e002c008833b0c1607cc1d283af003900360058007002207cc041801f089201842c9400b800e020c00f8449053a01840134007803e1124003835900160f3421a83d3018e0144111400b803e112400881f500d1001e00f84490016018414e801106fa00341d283bd01a604b410c800700fa0a74030803300a6192c03a4007889e001c1a1801f0892018400a8011073602142fc836706760d040058011073600341dd811d05920132003c01f0892018414e800b01e200241be8359000e116a00ac011002e07cc05c8009002a00c42284015803e11240308014802f03c40f8801f0892010c00f844900c2)) (q (ReplayFast.packedGroup 2 0x1c00f8449053a0184041800b002207cc006839b0006004c05a8015001e005c305832d06fa0d2c00082db07860e1421783c88003002c006801f08920a74003801100c2020c0018013002a07cc05a800f002e00d404f800900aa001400040178252006c16d8095012e15b200ac29d00c20cec01d860b0151) (ReplayFast.packedGroup 0 0xbde))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11066 : (runProg 5 (evenMask 217) (s11066,get4 s11066 0) p11066).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h16 h20 h39 h46 h56 h62 h80 h84 h103 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u48 := (R u62 (R u46 (R u45 Z2332 45) 46) 62)
  have u42 := (R u62 (R u46 (R u45 Z2335 45) 46) 62)
  have u38 := (R u62 (R u46 (R u45 Z2337 45) 46) 62)
  have u14 := (R u62 (R u46 (R u45 Z2339 45) 46) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u96 := (R u128 (R u124 (R u120 Z3308 120) 124) 128)
  have u17 := (R (R (R (R Z4629 u39 39) u48 48) u103 103) u112 112)
  have u81 := (R (R (R (R Z4630 u39 39) u48 48) u103 103) u112 112)
  have u33 := (R (R (R (R Z4631 u39 39) u48 48) u103 103) u112 112)
  have u97 := (R (R (R (R Z4632 u39 39) u48 48) u103 103) u112 112)
  have u78 := (R (R (R (R (R Z5167 u14 14) u39 39) u48 48) u103 103) u112 112)
  have u32 := (R (R (R (R (R Z5727 u39 39) u48 48) u96 96) u103 103) u112 112)
  have u102 := (R (R (R (R (R Z5791 u38 38) u39 39) u48 48) u103 103) u112 112)
  have u106 := (R (R (R (R (R Z5818 u39 39) u42 42) u48 48) u103 103) u112 112)
  have u63 := (R (R (R (R (R Z5831 u39 39) u48 48) u103 103) u112 112) u127 127)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u30 := (R u62 (R u32 (R u29 Z1504 29) 32) 62)
  have u31 := (R u63 (R u32 (R u29 Z1557 29) 32) 63)
  have good : Claims4 f s11066 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u93 Z1486 93),Z3729,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z332,(R u109 (R u102 Z1905 102) 109),Z5984,Z332⟩,⟨(R Z613 u80 80),(R u49 Z2525 49),Z6476,(R Z613 u80 80)⟩,⟨Z1158,(R u113 Z2933 113),Z6857,Z1158⟩⟩,⟨⟨(R u65 Z69 65),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),Z3854,(R u65 Z69 65)⟩,⟨Z391,(R u109 (R u106 Z2115 106) 109),Z6124,Z391⟩,⟨(R (R Z931 u81 81) u84 84),(R u113 Z2602 113),Z6560,(R (R Z931 u81 81) u84 84)⟩,⟨(R u32 (R u20 Z1212 20) 32),(R u128 (R u124 Z3079 124) 128),Z7495,(R u32 (R u20 Z1212 20) 32)⟩⟩,⟨⟨(R u65 Z129 65),Z1818,(R (R Z4818 u39 39) u103 103),(R u65 Z129 65)⟩,⟨(R u78 Z496 78),Z2209,Z6260,(R u78 Z496 78)⟩,⟨(R u20 Z995 20),(R u124 (R u120 Z2665 120) 124),Z6660,(R u20 Z995 20)⟩,⟨Z1347,(R u124 Z3098 124),Z7612,Z1347⟩⟩,⟨⟨Z247,Z1834,(R (R Z5524 u39 39) u103 103),Z247⟩,⟨Z546,(R u124 (R u106 Z2284 106) 124),Z6408,Z546⟩,⟨(R u93 Z1070 93),(R (R Z2839 u103 103) u127 127),Z6812,(R u93 Z1070 93)⟩,⟨Z1410,Z3536,Z7742,Z1410⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u93 Z1492 93),Z3769,(R u65 Z25 65)⟩,⟨(R Z348 u103 103),(R u102 Z1963 102),Z6000,(R Z348 u103 103)⟩,⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R u113 Z2550 113),Z6500,(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110)⟩,⟨Z1181,(R u124 (R u106 Z2975 106) 124),(R (R Z7074 u16 16) u80 80),Z1181⟩⟩,⟨⟨(R u1 Z100 1),(R (R (R Z1733 u33 33) u38 38) u42 42),Z3874,(R u1 Z100 1)⟩,⟨(R Z404 u80 80),(R u106 Z2176 106),Z6140,(R Z404 u80 80)⟩,⟨(R u20 Z943 20),(R u113 Z2612 113),Z6584,(R u20 Z943 20)⟩,⟨(R u120 Z1237 120),(R u128 (R u124 Z3085 124) 128),Z7513,(R u120 Z1237 120)⟩⟩,⟨⟨Z159,Z1822,(R (R (R (R Z4878 u39 39) u48 48) u103 103) u112 112),Z159⟩,⟨(R u78 Z502 78),Z2236,(R (R Z6300 u16 16) u80 80),(R u78 Z502 78)⟩,⟨(R u20 Z999 20),Z2731,(R (R Z6716 u16 16) u80 80),(R u20 Z999 20)⟩,⟨Z1355,(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),Z7644,Z1355⟩⟩,⟨⟨(R u78 Z284 78),Z1838,(R (R (R (R Z5561 u39 39) u48 48) u103 103) u112 112),(R u78 Z284 78)⟩,⟨Z554,(R u109 Z2322 109),Z6424,Z554⟩,⟨Z1111,(R u120 Z2872 120),Z6821,Z1111⟩,⟨(R u32 Z1414 32),Z3614,Z7776,(R u32 Z1414 32)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u93 (R Z1499 u77 77) 93),Z3813,(R u1 Z40 1)⟩,⟨Z357,(R (R u102 Z1975 102) u110 110),Z6016,Z357⟩,⟨(R (R (R (R Z748 u13 13) u16 16) u31 31) u47 47),(R u113 Z2557 113),Z6516,(R (R (R (R Z748 u13 13) u16 16) u31 31) u47 47)⟩,⟨Z1198,Z2999,(R (R Z7403 u16 16) u80 80),Z1198⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1788 u33 33) u39 39),Z3883,(R u65 Z115 65)⟩,⟨(R u65 Z447 65),(R (R u106 Z2184 106) u110 110),Z6164,(R u65 Z447 65)⟩,⟨(R (R Z983 u81 81) u84 84),(R u113 Z2616 113),Z6608,(R (R Z983 u81 81) u84 84)⟩,⟨(R u93 Z1281 93),(R u128 (R u124 Z3090 124) 128),Z7546,(R u93 Z1281 93)⟩⟩,⟨⟨(R Z188 u84 84),Z1826,(R (R Z5217 u48 48) u112 112),(R Z188 u84 84)⟩,⟨Z518,Z2241,(R (R Z6316 u16 16) u80 80),Z518⟩,⟨(R u20 Z1004 20),(R (R Z2757 u38 38) u56 56),(R (R Z6782 u16 16) u80 80),(R u20 Z1004 20)⟩,⟨Z1370,Z3323,Z7660,Z1370⟩⟩,⟨⟨(R u102 Z289 102),Z1859,(R (R (R (R Z5682 u39 39) u48 48) u103 103) u112 112),(R u102 Z289 102)⟩,⟨Z565,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6440,Z565⟩,⟨Z1134,(R u128 (R u120 Z2877 120) 128),Z6839,Z1134⟩,⟨(R u32 (R u20 Z1430 20) 32),Z3632,(R u32 (R u20 Z1430 20) 32),(R u32 (R u20 Z1430 20) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u93 Z1590 93),Z3824,(R u65 Z64 65)⟩,⟨Z372,(R (R (R Z2055 u39 39) u48 48) u56 56),Z6068,Z372⟩,⟨(R Z776 u77 77),(R u49 Z2579 49),Z6540,(R Z776 u77 77)⟩,⟨(R u20 Z1202 20),(R u124 Z3034 124),(R (R Z7455 u16 16) u80 80),(R u20 Z1202 20)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1813 u97 97) u103 103),(R (R Z4776 u39 39) u103 103),(R u65 Z125 65)⟩,⟨Z488,Z2189,Z6244,Z488⟩,⟨(R u20 Z991 20),(R (R Z2649 u56 56) u60 60),Z6636,(R u20 Z991 20)⟩,⟨Z1307,(R u124 Z3094 124),Z7572,Z1307⟩⟩,⟨⟨(R Z193 u84 84),Z1830,(R (R Z5269 u39 39) u103 103),(R Z193 u84 84)⟩,⟨Z541,(R u106 Z2272 106),(R (R Z6332 u16 16) u80 80),Z541⟩,⟨(R u20 Z1008 20),Z2787,(R (R Z6787 u16 16) u80 80),(R u20 Z1008 20)⟩,⟨Z1395,Z3465,Z7706,Z1395⟩⟩,⟨⟨Z308,Z1865,Z5960,Z308⟩,⟨Z600,(R u113 Z2512 113),Z6460,Z600⟩,⟨Z1145,(R u120 Z2885 120),Z6848,Z1145⟩,⟨(R (R Z1460 u84 84) u96 96),Z3649,(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u93 Z1488 93),Z3756,(R u65 Z19 65)⟩,⟨Z334,(R u109 (R u102 Z1906 102) 109),Z5988,Z334⟩,⟨(R Z614 u80 80),(R u49 Z2527 49),Z6480,(R Z614 u80 80)⟩,⟨Z1167,Z2942,Z6863,Z1167⟩⟩,⟨⟨(R u65 Z71 65),(R (R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32) u64 64),Z3861,(R u65 Z71 65)⟩,⟨Z392,(R u109 (R u106 Z2116 106) 109),Z6128,Z392⟩,⟨(R (R Z932 u81 81) u84 84),(R u113 Z2603 113),Z6572,(R (R Z932 u81 81) u84 84)⟩,⟨(R u32 Z1215 32),(R u124 Z3082 124),Z7501,(R u32 Z1215 32)⟩⟩,⟨⟨(R u65 Z130 65),Z1819,(R (R Z4841 u39 39) u103 103),(R u65 Z130 65)⟩,⟨(R u78 Z497 78),Z2223,Z6264,(R u78 Z497 78)⟩,⟨(R u20 Z996 20),(R u124 (R u120 Z2671 120) 124),Z6664,(R u20 Z996 20)⟩,⟨Z1348,(R u124 Z3102 124),Z7634,Z1348⟩⟩,⟨⟨(R u78 Z275 78),Z1835,Z5526,(R u78 Z275 78)⟩,⟨Z547,(R u109 Z2318 109),Z6412,Z547⟩,⟨(R u93 Z1082 93),(R u120 Z2867 120),Z6818,(R u93 Z1082 93)⟩,⟨Z1411,Z3575,Z7748,Z1411⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u93 Z1493 93),Z3774,(R u65 Z28 65)⟩,⟨(R Z352 u103 103),(R (R u102 Z1971 102) u110 110),Z6004,(R Z352 u103 103)⟩,⟨(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R u113 Z2552 113),Z6504,(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110)⟩,⟨Z1195,(R u124 Z2976 124),Z7232,Z1195⟩⟩,⟨⟨(R u1 Z101 1),(R (R Z1735 u33 33) u38 38),Z3875,(R u1 Z101 1)⟩,⟨(R Z405 u80 80),(R u106 Z2177 106),Z6144,(R Z405 u80 80)⟩,⟨(R Z962 u17 17),(R u113 Z2613 113),Z6588,(R Z962 u17 17)⟩,⟨(R u120 Z1243 120),(R u124 Z3086 124),Z7515,(R u120 Z1243 120)⟩⟩,⟨⟨(R u20 Z160 20),Z1823,(R (R Z4986 u48 48) u112 112),(R u20 Z160 20)⟩,⟨(R u106 (R u78 Z503 78) 106),Z2238,(R (R Z6304 u16 16) u80 80),(R u106 (R u78 Z503 78) 106)⟩,⟨(R u20 Z1000 20),Z2734,(R (R Z6733 u16 16) u80 80),(R u20 Z1000 20)⟩,⟨Z1356,(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),Z7645,Z1356⟩⟩,⟨⟨Z285,Z1848,(R (R (R (R Z5627 u39 39) u48 48) u103 103) u112 112),Z285⟩,⟨Z555,(R u109 Z2323 109),Z6428,Z555⟩,⟨(R Z1116 u30 30),(R u120 Z2873 120),Z6822,(R Z1116 u30 30)⟩,⟨(R u32 Z1419 32),Z3615,Z7797,(R u32 Z1419 32)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u93 Z1531 93),Z3814,(R u1 Z42 1)⟩,⟨Z360,(R (R u102 Z1976 102) u110 110),Z6020,Z360⟩,⟨(R (R Z771 u77 77) u80 80),(R u113 Z2558 113),Z6520,(R (R Z771 u77 77) u80 80)⟩,⟨Z1199,(R u63 Z3018 63),(R (R Z7423 u16 16) u80 80),Z1199⟩⟩,⟨⟨(R u65 Z116 65),(R Z1789 u33 33),Z3885,(R u65 Z116 65)⟩,⟨(R Z455 u77 77),(R (R u106 Z2185 106) u110 110),Z6200,(R Z455 u77 77)⟩,⟨(R (R Z985 u81 81) u84 84),(R u113 Z2617 113),Z6616,(R (R Z985 u81 81) u84 84)⟩,⟨(R u93 Z1286 93),(R u128 (R u124 Z3091 124) 128),Z7567,(R u93 Z1286 93)⟩⟩,⟨⟨(R Z190 u84 84),Z1827,(R (R Z5227 u39 39) u103 103),(R Z190 u84 84)⟩,⟨Z519,Z2242,(R (R Z6320 u16 16) u80 80),Z519⟩,⟨(R u20 Z1005 20),(R u120 (R u102 Z2763 102) 120),(R (R Z6783 u16 16) u80 80),(R u20 Z1005 20)⟩,⟨Z1380,Z3339,Z7661,Z1380⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z1860,(R (R Z5762 u39 39) u103 103),(R u102 (R u78 Z291 78) 102)⟩,⟨Z581,(R u113 Z2506 113),Z6444,Z581⟩,⟨Z1140,(R u128 (R u120 Z2880 120) 128),Z6840,Z1140⟩,⟨(R u124 Z1443 124),Z3633,(R u124 Z1443 124),(R u124 Z1443 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u93 Z1591 93),Z3830,(R u65 Z66 65)⟩,⟨Z380,(R u120 (R u102 Z2068 102) 120),Z6080,Z380⟩,⟨(R u20 Z894 20),(R u49 Z2587 49),Z6544,(R u20 Z894 20)⟩,⟨(R u32 (R u20 Z1206 20) 32),(R u124 Z3035 124),Z7489,(R u32 (R u20 Z1206 20) 32)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1814 u97 97) u103 103),(R (R Z4779 u48 48) u112 112),(R u65 Z126 65)⟩,⟨(R u106 Z489 106),Z2197,Z6248,(R u106 Z489 106)⟩,⟨(R u20 Z992 20),(R u124 (R u120 Z2659 120) 124),Z6640,(R u20 Z992 20)⟩,⟨Z1316,(R u128 (R u124 Z3095 124) 128),Z7582,Z1316⟩⟩,⟨⟨(R u1 Z195 1),Z1831,(R (R (R (R Z5287 u39 39) u48 48) u103 103) u112 112),(R u1 Z195 1)⟩,⟨Z542,(R u124 Z2276 124),(R (R Z6336 u16 16) u80 80),Z542⟩,⟨(R u20 Z1009 20),(R (R Z2810 u39 39) u56 56),Z6794,(R u20 Z1009 20)⟩,⟨Z1407,Z3506,Z7733,Z1407⟩⟩,⟨⟨Z328,Z1867,Z5968,Z328⟩,⟨Z606,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6464,Z606⟩,⟨Z1147,(R u128 (R u120 Z2886 120) 128),Z6849,Z1147⟩,⟨(R (R (R (R u29 (R Z1483 u13 13) 29) u30 30) u31 31) u61 61),Z3689,(R (R (R (R u29 (R Z1483 u13 13) 29) u30 30) u31 31) u61 61),(R (R (R (R u29 (R Z1483 u13 13) 29) u30 30) u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u93 Z1489 93),Z3763,(R u65 Z20 65)⟩,⟨Z340,(R u102 Z1956 102),Z5992,Z340⟩,⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R u49 Z2528 49),Z6488,(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R Z1170 u31 31),Z2946,(R (R Z6886 u16 16) u80 80),(R Z1170 u31 31)⟩⟩,⟨⟨Z88,(R (R u32 (R (R (R Z1630 u16 16) u30 30) u31 31) 32) u64 64),Z3866,Z88⟩,⟨Z398,(R u109 Z2121 109),Z6132,Z398⟩,⟨(R (R Z933 u81 81) u84 84),(R u113 Z2604 113),Z6576,(R (R Z933 u81 81) u84 84)⟩,⟨(R u32 (R u20 Z1218 20) 32),(R u128 (R u124 Z3083 124) 128),Z7505,(R u32 (R u20 Z1218 20) 32)⟩⟩,⟨⟨Z141,Z1820,(R (R Z4844 u48 48) u112 112),Z141⟩,⟨(R u106 (R u78 Z498 78) 106),Z2230,Z6268,(R u106 (R u78 Z498 78) 106)⟩,⟨(R u20 Z997 20),(R u49 Z2682 49),Z6668,(R u20 Z997 20)⟩,⟨Z1353,(R u109 (R u93 Z3150 93) 109),Z7635,Z1353⟩⟩,⟨⟨Z276,Z1836,(R (R Z5543 u39 39) u103 103),Z276⟩,⟨Z548,(R u109 Z2319 109),Z6416,Z548⟩,⟨(R u93 Z1083 93),(R u128 (R u120 Z2868 120) 128),Z6819,(R u93 Z1083 93)⟩,⟨Z1412,Z3591,Z7769,Z1412⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u93 Z1495 93),Z3793,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z353,(R (R u102 Z1972 102) u110 110),Z6008,Z353⟩,⟨(R (R u78 (R Z722 u77 77) 78) u110 110),(R u113 Z2554 113),Z6508,(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨Z1196,(R u124 Z2987 124),Z7337,Z1196⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1736 u33 33) u42 42),Z3880,(R u1 Z103 1)⟩,⟨Z406,(R u106 Z2182 106),Z6148,Z406⟩,⟨Z979,(R u113 Z2614 113),Z6596,Z979⟩,⟨(R u29 Z1255 29),(R u124 Z3088 124),Z7516,(R u29 Z1255 29)⟩⟩,⟨⟨Z172,Z1824,(R (R Z5016 u48 48) u112 112),Z172⟩,⟨(R u106 (R u78 Z504 78) 106),Z2239,(R (R Z6308 u16 16) u80 80),(R u106 (R u78 Z504 78) 106)⟩,⟨(R u20 Z1002 20),(R u62 Z2743 62),(R (R Z6779 u16 16) u80 80),(R u20 Z1002 20)⟩,⟨Z1357,(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),Z7646,Z1357⟩⟩,⟨⟨(R u78 Z287 78),Z1849,(R (R Z5664 u39 39) u103 103),(R u78 Z287 78)⟩,⟨Z558,(R u109 Z2325 109),Z6432,Z558⟩,⟨(R Z1117 u30 30),(R u128 (R u120 Z2874 120) 128),Z6823,(R Z1117 u30 30)⟩,⟨(R u32 (R u20 Z1424 20) 32),Z3617,(R u32 (R u20 Z1424 20) 32),(R u32 (R u20 Z1424 20) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u93 (R u78 Z1532 78) 93),Z3816,(R u65 Z62 65)⟩,⟨Z363,Z2030,Z6024,Z363⟩,⟨(R (R Z773 u77 77) u80 80),Z2575,Z6528,(R (R Z773 u77 77) u80 80)⟩,⟨Z1200,(R u124 Z3029 124),(R (R Z7444 u16 16) u80 80),Z1200⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1791 u33 33) u39 39),Z3886,(R u65 Z117 65)⟩,⟨(R Z483 u42 42),(R (R u106 Z2187 106) u110 110),Z6212,(R Z483 u42 42)⟩,⟨(R (R Z986 u81 81) u84 84),Z2626,Z6620,(R (R Z986 u81 81) u84 84)⟩,⟨(R u93 Z1292 93),(R u124 Z3092 124),Z7570,(R u93 Z1292 93)⟩⟩,⟨⟨(R Z191 u84 84),Z1828,(R (R Z5242 u48 48) u112 112),(R Z191 u84 84)⟩,⟨Z531,(R (R Z2267 u48 48) u60 60),(R (R Z6324 u16 16) u80 80),Z531⟩,⟨(R u20 Z1006 20),(R u120 (R u102 Z2772 102) 120),(R (R Z6784 u16 16) u80 80),(R u20 Z1006 20)⟩,⟨(R Z1383 u31 31),Z3417,Z7667,(R Z1383 u31 31)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z1862,(R (R (R (R Z5763 u39 39) u48 48) u103 103) u112 112),(R u102 (R u78 Z293 78) 102)⟩,⟨Z593,(R u113 Z2507 113),Z6452,Z593⟩,⟨Z1142,(R u120 Z2882 120),Z6841,Z1142⟩,⟨(R u124 Z1449 124),Z3639,(R u124 Z1449 124),(R u124 Z1449 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u93 Z1593 93),Z3842,(R u65 Z67 65)⟩,⟨Z385,(R u120 (R u102 Z2072 102) 120),Z6108,Z385⟩,⟨Z927,(R u49 Z2589 49),Z6548,Z927⟩,⟨(R u20 Z1207 20),Z3041,Z7490,(R u20 Z1207 20)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1815 u97 97),Z4799,(R u65 Z127 65)⟩,⟨(R u78 Z491 78),Z2198,Z6252,(R u78 Z491 78)⟩,⟨(R u20 Z993 20),(R u120 Z2660 120),Z6648,(R u20 Z993 20)⟩,⟨Z1335,(R u128 (R u124 Z3096 124) 128),Z7591,Z1335⟩⟩,⟨⟨(R u65 Z221 65),Z1832,(R (R Z5426 u48 48) u112 112),(R u65 Z221 65)⟩,⟨Z543,(R u124 Z2278 124),(R (R Z6344 u16 16) u80 80),Z543⟩,⟨(R u20 Z1011 20),(R u120 Z2817 120),Z6806,(R u20 Z1011 20)⟩,⟨Z1408,Z3512,Z7735,Z1408⟩⟩,⟨⟨Z329,Z1869,(R (R Z5972 u16 16) u80 80),Z329⟩,⟨Z611,(R u49 Z2523 49),Z6468,Z611⟩,⟨Z1154,(R u120 Z2889 120),Z6850,Z1154⟩,⟨(R u93 Z1484 93),Z3691,(R u93 Z1484 93),(R u93 Z1484 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u93 Z1490 93),Z3765,(R u65 Z21 65)⟩,⟨Z343,(R u102 Z1962 102),Z5996,Z343⟩,⟨(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R u49 Z2530 49),Z6496,(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110)⟩,⟨Z1180,(R (R Z2970 u42 42) u60 60),(R (R Z6938 u16 16) u80 80),Z1180⟩⟩,⟨⟨(R u1 Z92 1),Z1712,Z3868,(R u1 Z92 1)⟩,⟨(R Z403 u80 80),(R u109 Z2122 109),Z6136,(R Z403 u80 80)⟩,⟨(R Z934 u81 81),(R u113 Z2605 113),Z6580,(R Z934 u81 81)⟩,⟨(R u120 Z1231 120),(R u128 (R u124 Z3084 124) 128),Z7506,(R u120 Z1231 120)⟩⟩,⟨⟨(R u20 Z158 20),Z1821,(R (R Z4877 u39 39) u103 103),(R u20 Z158 20)⟩,⟨(R u106 Z501 106),Z2233,Z6272,(R u106 Z501 106)⟩,⟨(R u20 Z998 20),(R u113 Z2708 113),Z6680,(R u20 Z998 20)⟩,⟨Z1354,(R u109 (R u93 Z3151 93) 109),Z7637,Z1354⟩⟩,⟨⟨(R u102 (R u78 Z282 78) 102),Z1837,(R (R Z5560 u39 39) u103 103),(R u102 (R u78 Z282 78) 102)⟩,⟨Z550,(R u109 Z2320 109),Z6420,Z550⟩,⟨Z1095,(R u128 (R u120 Z2871 120) 128),Z6820,Z1095⟩,⟨Z1413,Z3613,Z7770,Z1413⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u93 Z1497 93),Z3794,(R u1 Z39 1)⟩,⟨Z354,(R (R u102 Z1974 102) u110 110),Z6012,Z354⟩,⟨(R (R (R (R Z747 u13 13) u16 16) u31 31) u47 47),(R u113 Z2555 113),Z6512,(R (R (R (R Z747 u13 13) u16 16) u31 31) u47 47)⟩,⟨Z1197,(R u124 (R u106 Z2988 106) 124),(R (R Z7399 u16 16) u80 80),Z1197⟩⟩,⟨⟨(R u1 Z104 1),(R u106 (R u102 Z1749 102) 106),Z3881,(R u1 Z104 1)⟩,⟨(R u65 Z434 65),(R (R u106 Z2183 106) u110 110),Z6156,(R u65 Z434 65)⟩,⟨Z980,(R u113 Z2615 113),Z6604,Z980⟩,⟨(R u29 Z1261 29),(R u128 (R u124 Z3089 124) 128),Z7525,(R u29 Z1261 29)⟩⟩,⟨⟨Z180,Z1825,(R (R (R (R Z5031 u39 39) u48 48) u103 103) u112 112),Z180⟩,⟨Z512,Z2240,(R (R Z6312 u16 16) u80 80),Z512⟩,⟨(R u20 Z1003 20),(R u62 Z2752 62),(R (R Z6781 u16 16) u80 80),(R u20 Z1003 20)⟩,⟨Z1359,Z3318,Z7654,Z1359⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z1851,(R (R Z5681 u39 39) u103 103),(R u102 (R u78 Z288 78) 102)⟩,⟨Z560,(R (R u109 (R Z2328 u77 77) 109) u110 110),Z6436,Z560⟩,⟨Z1133,(R u120 Z2876 120),Z6833,Z1133⟩,⟨(R u32 Z1425 32),Z3619,(R u32 Z1425 32),(R u32 Z1425 32)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u93 (R u78 Z1534 78) 93),Z3823,(R u65 Z63 65)⟩,⟨Z366,(R (R (R (R Z2054 u38 38) u39 39) u48 48) u56 56),Z6056,Z366⟩,⟨(R (R Z774 u77 77) u80 80),(R u49 Z2576 49),Z6536,(R (R Z774 u77 77) u80 80)⟩,⟨Z1201,(R u124 Z3033 124),(R (R Z7447 u16 16) u80 80),Z1201⟩⟩,⟨⟨(R u65 Z118 65),Z1799,Z4769,(R u65 Z118 65)⟩,⟨(R u78 Z486 78),(R (R u106 Z2188 106) u110 110),(R (R Z6236 u16 16) u80 80),(R u78 Z486 78)⟩,⟨(R u20 Z990 20),Z2628,Z6632,(R u20 Z990 20)⟩,⟨(R u93 Z1293 93),(R u124 Z3093 124),Z7571,(R u93 Z1293 93)⟩⟩,⟨⟨(R Z192 u84 84),Z1829,(R (R Z5253 u48 48) u112 112),(R Z192 u84 84)⟩,⟨Z539,(R u124 (R u106 Z2271 106) 124),(R (R Z6328 u16 16) u80 80),Z539⟩,⟨(R u20 Z1007 20),(R u120 (R u102 Z2776 102) 120),(R (R Z6785 u16 16) u80 80),(R u20 Z1007 20)⟩,⟨Z1394,Z3460,Z7676,Z1394⟩⟩,⟨⟨Z300,Z1863,(R (R (R (R Z5823 u39 39) u48 48) u103 103) u112 112),Z300⟩,⟨Z599,(R u113 Z2511 113),Z6456,Z599⟩,⟨Z1144,(R u128 (R u120 Z2883 120) 128),Z6842,Z1144⟩,⟨(R u124 Z1455 124),Z3642,(R u124 Z1455 124),(R u124 Z1455 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u32 (R (R (R Z1627 u16 16) u30 30) u31 31) 32),Z3847,(R u65 Z68 65)⟩,⟨Z386,(R u109 (R u106 Z2110 106) 109),Z6120,Z386⟩,⟨(R (R Z930 u81 81) u84 84),(R u49 Z2591 49),Z6556,(R (R Z930 u81 81) u84 84)⟩,⟨(R u32 Z1209 32),(R Z3051 u127 127),Z7494,(R u32 Z1209 32)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1817 u97 97) u103 103),(R (R Z4808 u48 48) u112 112),(R u65 Z128 65)⟩,⟨(R u106 (R u78 Z492 78) 106),Z2199,Z6256,(R u106 (R u78 Z492 78) 106)⟩,⟨(R u20 Z994 20),(R u124 Z2662 124),Z6656,(R u20 Z994 20)⟩,⟨Z1344,(R u128 (R u124 Z3097 124) 128),Z7606,Z1344⟩⟩,⟨⟨(R Z244 u77 77),Z1833,(R (R (R (R Z5483 u39 39) u48 48) u103 103) u112 112),(R Z244 u77 77)⟩,⟨Z544,(R u124 (R u106 Z2282 106) 124),Z6404,Z544⟩,⟨(R u29 Z1044 29),(R u120 Z2820 120),Z6807,(R u29 Z1044 29)⟩,⟨Z1409,Z3528,Z7741,Z1409⟩⟩,⟨⟨Z331,Z1870,Z5980,Z331⟩,⟨(R Z612 u80 80),(R u49 Z2524 49),Z6472,(R Z612 u80 80)⟩,⟨Z1155,(R u49 Z2895 49),Z6856,Z1155⟩,⟨(R u93 Z1485 93),Z3692,(R u93 Z1485 93),(R u93 Z1485 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11066 ok11066)
