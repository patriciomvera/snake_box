import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s20458 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 86871619387416) (lf 57349) (lf 57349)) (node (lf 26941189365777) (lf 17046683700) (lf 26941189365777) (lf 26941189365777)) (node (lf 48934106603593) (lf 8560172052492199690288) (lf 48934106603593) (lf 48934106603593)) (lf 3473729)) (node (node (lf 1417355) (lf 7084324430306089467934) (lf 1417355) (lf 1417355)) (node (lf 12953526455) (lf 109956800544840) (lf 12953526455) (lf 12953526455)) (lf 843843) (lf 783715955024183312)) (node (node (lf 100615985488019) (lf 9371909846634584522782) (lf 100615985488019) (lf 100615985488019)) (node (lf 614467) (lf 127552476479496) (lf 614467) (lf 614467)) (lf 140203773452463) (lf 13087801408)) (node (node (lf 12416589991) (lf 963865983540690990) (lf 12416589991) (lf 12416589991)) (node (lf 8560262138234951729288) (lf 7969885235038023893014) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 3219847) (lf 9371657637358869921808))) (node (node (node (lf 4630585349) (lf 95667712540696) (lf 4630585349) (lf 4630585349)) (node (lf 106114751783057) (lf 109963377180726) (lf 106114751783057) (lf 106114751783057)) (node (lf 14564270233) (lf 9076689904751377694788) (lf 14564270233) (lf 14564270233)) (lf 3391829)) (node (node (lf 783705509597364358) (lf 819741997224329246) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1007679) (lf 15033172044) (lf 1007679) (lf 1007679)) (lf 7047274535) (lf 83567984533528)) (node (node (lf 1261056277933662230) (lf 11543150636) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 12027736542807803314182) (lf 9076770936559321677832) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16175194289) (lf 1597516)) (node (node (lf 1044931881714614408) (lf 8265006131814288850990) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 62128917192781) (lf 11141120038) (lf 62128917192781) (lf 62128917192781)) (lf 3457297) (lf 95667175669776))) (node (node (node (lf 13355786375) (lf 8264961083723387158552) (lf 13355786375) (lf 13355786375)) (node (lf 12282388627) (lf 9371909859828724056118) (lf 12282388627) (lf 12282388627)) (lf 6510321741) (lf 3375457)) (node (node (lf 14026940553) (lf 8855256897381701435422) (lf 14026940553) (lf 14026940553)) (node (lf 4228309039) (lf 139652339056726) (lf 4228309039) (lf 4228309039)) (lf 13282160193960349040712) (lf 86867056287774)) (node (node (lf 86441664369572064459407374) (lf 864785692092792876) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 57729796874311) (lf 7674737325460087685134) (lf 57729796874311) (lf 57729796874311)) (lf 16577781975) (lf 16107724912)) (node (node (lf 1351106279510458404) (lf 963865983540953134) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1080987069898621072) (lf 114362363281476) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 3309863) (lf 8264961079325340647440))) (node (node (node (lf 10268778631) (lf 963853888912982040) (lf 10268778631) (lf 10268778631)) (node (lf 135802505339063) (lf 12885590080) (lf 135802505339063) (lf 135802505339063)) (lf 1843297) (lf 3375473)) (node (node (lf 47830836387863) (lf 86867056361502) (lf 47830836387863) (lf 47830836387863)) (node (lf 9371810785588483047582) (lf 14496522328) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 16040943819) (lf 900827139535339566)) (node (node (lf 55528894275589) (lf 11543412780) (lf 55528894275589) (lf 55528894275589)) (node (lf 119310502125765) (lf 10067378198) (lf 119310502125765) (lf 119310502125765)) (lf 1040507) (lf 1144046255204073539)) (node (node (lf 91277957943850287122169894) (lf 12885426228) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 65426780905495) (lf 14496563288) (lf 65426780905495) (lf 65426780905495)) (lf 3473717) (lf 1080943082922934288)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6715389545532692463640) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 62125695688721) (lf 1008923970718318644) (lf 62125695688721) (lf 62125695688721)) (node (lf 48934106505241) (lf 936845488106897456) (lf 48934106505241) (lf 48934106505241)) (lf 3195205)) (node (node (lf 25840603766799) (lf 8264916051025648255006) (lf 25840603766799) (lf 25840603766799)) (node (lf 12953526425) (lf 117661166649416) (lf 12953526425) (lf 12953526425)) (lf 1892547) (lf 10939924496)) (node (node (lf 6715326495144419672198) (lf 783720896652492844) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1663171) (lf 7305739390291907379208) (lf 1663171) (lf 1663171)) (lf 1144046262788374702) (lf 1008913531800387648)) (node (node (lf 15637880999) (lf 7084369475098456277038) (lf 15637880999) (lf 15637880999)) (node (lf 128656485138570) (lf 9076734915458884042774) (lf 128656485138570) (lf 128656485138570)) (lf 3547567) (lf 7084324422609508073488))) (node (node (node (lf 1543577607) (lf 9371729699350954491928) (lf 1543577607) (lf 1543577607)) (node (lf 11879686289) (lf 963870381587398710) (lf 11879686289) (lf 11879686289)) (node (lf 761931) (lf 8560262135479863541828) (lf 761931) (lf 761931)) (lf 3539285)) (node (node (lf 26939175854089) (lf 86867056164894) (lf 26939175854089) (lf 26939175854089)) (node (lf 1564851) (lf 131948912214092) (lf 1564851) (lf 1564851)) (lf 7986798631) (lf 963853888912908312)) (node (node (lf 14563877015) (lf 1080958476085526572) (lf 14563877015) (lf 14563877015)) (node (lf 127008023044231) (lf 9076473702282449567758) (lf 127008023044231) (lf 127008023044231)) (lf 16175145137) (lf 131952334995532)) (node (node (lf 1400875) (lf 7896107279136445759534) (lf 1400875) (lf 1400875)) (node (lf 53331750363153) (lf 114361021104176) (lf 53331750363153) (lf 53331750363153)) (lf 3490073) (lf 9371729694952907980816))) (node (node (node (lf 11208417415) (lf 864774696439644184) (lf 11208417415) (lf 11208417415)) (node (lf 1387141674337476644) (lf 900825483691229248) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 8523620447) (lf 3490145)) (node (node (lf 1204243) (lf 105563719991326) (lf 1204243) (lf 1204243)) (node (lf 8523341871) (lf 1080981565829988436) (lf 8523341871) (lf 8523341871)) (lf 16175145191) (lf 1080953531370700830)) (node (node (lf 122058542669966) (lf 9371810775139363586092) (lf 122058542669966) (lf 122058542669966)) (node (lf 57729259986953) (lf 7969930266636251168782) (lf 57729259986953) (lf 57729259986953)) (lf 1144050110474928310) (lf 117653516222531)) (node (node (lf 11879686309) (lf 8855401021365870575662) (lf 11879686309) (lf 11879686309)) (node (lf 48933972369477) (lf 13154385988) (lf 48933972369477) (lf 48933972369477)) (lf 3391789) (lf 105562780467216))) (node (node (node (lf 110511187435657) (lf 117657945423896) (lf 110511187435657) (lf 110511187435657)) (node (lf 9076653869361651925158) (lf 139650862661696) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 106390194929471084095537232) (lf 3342711)) (node (node (lf 47830836371463) (lf 1144001175227039774) (lf 47830836371463) (lf 47830836371463)) (node (lf 96718788228421268288241712) (lf 118755846742104) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 16108044460) (lf 1144009973803499566)) (node (node (lf 10847144907794593103878) (lf 139649520484396) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128107132035271) (lf 7231871356900223533078) (lf 128107132035271) (lf 128107132035271)) (lf 115457138711704186634616894) (lf 83572547584016)) (node (node (lf 131403519221927) (lf 1144019866924613684) (lf 131403519221927) (lf 131403519221927)) (node (lf 119311441748167) (lf 135255903092846) (lf 119311441748167) (lf 119311441748167)) (lf 3408183) (lf 131951059927056)))) (node (node (node (node (lf 1597575) (lf 774702704428941336) (lf 1597575) (lf 1597575)) (node (lf 62126769446929) (lf 1144046255204073524) (lf 62126769446929) (lf 62126769446929)) (node (lf 53332287234073) (lf 7305793459875714990136) (lf 53332287234073) (lf 53332287234073)) (lf 3424585)) (node (node (lf 87420906365067) (lf 6715398556030482104350) (lf 87420906365067) (lf 87420906365067)) (node (lf 516157) (lf 963880277192114248) (lf 516157) (lf 516157)) (lf 128658297077922) (lf 963849490866397200)) (node (node (lf 7896026205551489900678) (lf 7895990184446622285868) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 46734412128261) (lf 7674728314962298044424) (lf 46734412128261) (lf 46734412128261)) (lf 70926084202545) (lf 13422362691)) (node (node (lf 15637880997) (lf 7896026214343152943150) (lf 15637880997) (lf 15637880997)) (node (lf 1495239061920104516) (lf 114360215797796) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3293449) (lf 774698306382430224))) (node (node (node (lf 2617368583) (lf 963853888912785432) (lf 2617368583) (lf 2617368583)) (node (lf 16174817457) (lf 12214501430) (lf 16174817457) (lf 16174817457)) (node (lf 778267) (lf 9076734941847163109446) (lf 778267) (lf 778267)) (lf 3490135)) (node (node (lf 1225005488064806920) (lf 1144001175226843166) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 4362575925) (lf 1144031961552699468) (lf 4362575925) (lf 4362575925)) (lf 15638257863) (lf 819741998096760862)) (node (node (lf 972878684850667656) (lf 100067101294636) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8486466154191170060422) (lf 118756785979406) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2023543) (lf 1597524)) (node (node (lf 11745468587) (lf 95663149383726) (lf 11745468587) (lf 11745468587)) (node (lf 123709085524113) (lf 135251742343216) (lf 123709085524113) (lf 123709085524113)) (lf 3473695) (lf 79169937899536))) (node (node (node (lf 40133852274697) (lf 8265006119719660945432) (lf 40133852274697) (lf 40133852274697)) (node (lf 65424767508503) (lf 8855337980866691924032) (lf 65424767508503) (lf 65424767508503)) (lf 8523603999) (lf 3309923)) (node (node (lf 12013723795) (lf 8855301933377975222302) (lf 12013723795) (lf 12013723795)) (node (lf 12953575583) (lf 8855446079352376918102) (lf 12953575583) (lf 12953575583)) (lf 16175145161) (lf 94562496708652)) (node (node (lf 352291) (lf 8855337969871575646252) (lf 352291) (lf 352291)) (node (lf 57730333745221) (lf 9076770939857856561166) (lf 57730333745221) (lf 57730333745221)) (lf 16577798361) (lf 1008923970718318659)) (node (node (lf 1433647) (lf 9372026949020989390894) (lf 1433647) (lf 1433647)) (node (lf 1531272257522516036) (lf 135253218738246) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3522861) (lf 900799095412162576))) (node (node (node (lf 1138699) (lf 1080947480969510936) (lf 1138699) (lf 1138699)) (node (lf 9076653868811560468630) (lf 1144019866924777536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 12987084341976450662480) (lf 3416479)) (node (node (lf 100615582834835) (lf 131951999451166) (lf 100615582834835) (lf 100615582834835)) (node (lf 11806492703664571351088) (lf 7674521149379438624776) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 69826572574767) (lf 12214362166)) (node (node (lf 15503581351) (lf 8855401020266358947884) (lf 15503581351) (lf 15503581351)) (node (lf 128106595147913) (lf 9076590800270807924758) (lf 128106595147913) (lf 128106595147913)) (lf 140204243140798) (lf 6346391609265000529936)) (node (node (lf 7010555477762724118670) (lf 117653516156980) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 135804116066455) (lf 9076689887159191650340) (lf 135804116066455) (lf 135804116066455)) (lf 3359035) (lf 8855446040869469945872)))) (node (node (node (node (lf 1335443) (lf 783709901536215064) (lf 1335443) (lf 1335443)) (node (lf 97318524526737) (lf 864791189650931766) (lf 97318524526737) (lf 97318524526737)) (node (lf 119311441666201) (lf 8560226100085774745656) (lf 119311441666201) (lf 119311441666201)) (lf 3457357)) (node (node (lf 96217938911371) (lf 7895990176750040891422) (lf 96217938911371) (lf 96217938911371)) (node (lf 1007677) (lf 8855446071655795523656) (lf 1007677) (lf 1007677)) (lf 1603338648727093284) (lf 1144003925214478352)) (node (node (lf 48929945346057) (lf 819749693805723692) (lf 48929945346057) (lf 48929945346057)) (node (lf 97926681115943859833552900) (lf 7969885227341442498568) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 62129454063665) (lf 1008916280780783688)) (node (node (lf 15637815433) (lf 864786791067549742) (lf 15637815433) (lf 15637815433)) (node (lf 1712209) (lf 96768163708966) (lf 1712209) (lf 1712209)) (lf 3244303) (lf 783705503489703952))) (node (node (node (lf 4765048839) (lf 819738700165857304) (lf 4765048839) (lf 4765048839)) (node (lf 1466419) (lf 139650191573046) (lf 1466419) (lf 1466419)) (node (lf 104576584825608356753915930) (lf 972891877311971408) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3440987)) (node (node (lf 11879456911) (lf 100066161770526) (lf 11879456911) (lf 11879456911)) (node (lf 4362592311) (lf 16107044948) (lf 4362592311) (lf 4362592311)) (lf 16577781959) (lf 86866519416862)) (node (node (lf 10551816850382935736334) (lf 8855256905078282829868) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 48933166964805) (lf 738668412804562958) (lf 48933166964805) (lf 48933166964805)) (lf 13798700558169410289718) (lf 15033172035)) (node (node (lf 8633859947400709554314) (lf 117659421818926) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 123159329702032) (lf 114361557975096) (lf 123159329702032) (lf 123159329702032)) (lf 3195173) (lf 7084369458605781860368))) (node (node (node (lf 9740205143287027277830) (lf 8855337958876459368472) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 93694038668630720082395158) (lf 963875879145537600) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 17114587351) (lf 3309929)) (node (node (lf 1237015) (lf 7896107270340352737310) (lf 1237015) (lf 1237015)) (node (lf 17114325175) (lf 13154345028) (lf 17114325175) (lf 17114325175)) (lf 13355992209000575352874) (lf 1008913530458210348)) (node (node (lf 1466531) (lf 963864884029259820) (lf 1466531) (lf 1466531)) (node (lf 57729796874249) (lf 114359276273686) (lf 57729796874249) (lf 57729796874249)) (lf 1908921) (lf 1080987066810892384)) (node (node (lf 61026049810471) (lf 1008906378532012084) (lf 61026049810471) (lf 61026049810471)) (node (lf 65426915254343) (lf 135253889826896) (lf 65426915254343) (lf 65426915254343)) (lf 3244337) (lf 9371846788543219826704))) (node (node (node (lf 1400971) (lf 8855446045267516456984) (lf 1400971) (lf 1400971)) (node (lf 35737953558553) (lf 8855446067257749012544) (lf 35737953558553) (lf 35737953558553)) (lf 15101313240) (lf 3441023)) (node (node (lf 118208171548823) (lf 1080950779504394270) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953567408) (lf 107761266884616) (lf 12953567408) (lf 12953567408)) (lf 140203907735783) (lf 1008913531129298998)) (node (node (lf 127005875364007) (lf 9372026947921477763116) (lf 127005875364007) (lf 127005875364007)) (node (lf 119311039013001) (lf 7674728322658879438870) (lf 119311039013001) (lf 119311039013001)) (lf 70927023743041) (lf 711647911062257680)) (node (node (lf 8781505959783715618958) (lf 688180) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9076798002144061472918) (lf 7969885243834116915238) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3350935) (lf 6420178589958019465240))))) (node (node (node (node (node (lf 548869) (lf 8855148807692109463576) (lf 548869) (lf 548869)) (node (lf 62125695688749) (lf 123151745450036) (lf 62125695688749) (lf 62125695688749)) (node (lf 48934106603545) (lf 7969885249331675054128) (lf 48934106603545) (lf 48934106603545)) (lf 3506497)) (node (node (lf 1417361) (lf 774706002426953758) (lf 1417361) (lf 1417361)) (node (lf 12416639129) (lf 1080973869248512072) (lf 12416639129) (lf 12416639129)) (lf 942147) (lf 864780748316999696)) (node (node (lf 118208171532435) (lf 8855446048566051340318) (lf 118208171532435) (lf 118208171532435)) (node (lf 680003) (lf 135249057988616) (lf 680003) (lf 680003)) (lf 1144046262788374758) (lf 105558753960000)) (node (node (lf 11879637129) (lf 1008901980485484590) (lf 11879637129) (lf 11879637129)) (node (lf 8560262142083443753096) (lf 8560181045397803286550) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 3293443) (lf 6420241635954756255760))) (node (node (node (lf 4630814725) (lf 783709903683698712) (lf 4630814725) (lf 4630814725)) (node (lf 132504104607919) (lf 7896107283534492270646) (lf 132504104607919) (lf 132504104607919)) (node (lf 1008925627905540248) (lf 7969930296323065118788) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3424597)) (node (node (lf 783713206245908618) (lf 864777994169122846) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 417835) (lf 16107044940) (lf 417835) (lf 417835)) (lf 7986864231) (lf 10201096216)) (node (node (lf 1261056277933662216) (lf 94563637559340) (lf 1261056277933662216) (lf 1261056277933662216)) (node (lf 98531217821732469624815622) (lf 82472901722126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 132507192074449) (lf 5637767235)) (node (node (lf 1044936279761125512) (lf 8855301942174068244526) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 53331750395921) (lf 101166881374256) (lf 53331750395921) (lf 53331750395921)) (lf 3326231) (lf 783705505637187600))) (node (node (node (lf 10134610055) (lf 8855256894083166552088) (lf 10134610055) (lf 10134610055)) (node (lf 100067571941522) (lf 8855446061760190873654) (lf 100067571941522) (lf 100067571941522)) (lf 6241820749) (lf 3408225)) (node (node (lf 14027202705) (lf 9371765731446508404766) (lf 14027202705) (lf 14027202705)) (node (lf 4228309023) (lf 131956428636256) (lf 4228309023) (lf 4228309023)) (lf 1621353597059760200) (lf 963857187447791646)) (node (node (lf 104464276177038) (lf 7896071249239915102252) (lf 104464276177038) (lf 104464276177038)) (node (lf 44535120453641) (lf 7969885230639977381902) (lf 44535120453641) (lf 44535120453641)) (lf 16577781943) (lf 17046986878)) (node (node (lf 1351112876781576234) (lf 1080959575597416494) (lf 1351112876781576234) (lf 1351112876781576234)) (node (lf 5839167571) (lf 118760409858116) (lf 5839167571) (lf 5839167571)) (lf 3326247) (lf 9371765723749927010320))) (node (node (node (lf 110511187370119) (lf 1080947480969445400) (lf 110511187370119) (lf 110511187370119)) (node (lf 135801968418983) (lf 117660629778496) (lf 135801968418983) (lf 135801968418983)) (lf 70925010329681) (lf 3457393)) (node (node (lf 47832447000599) (lf 963857187447865374) (lf 47832447000599) (lf 47832447000599)) (node (lf 1581121) (lf 16509747227) (lf 1581121) (lf 1581121)) (lf 1974507) (lf 11678277678)) (node (node (lf 10773348923200854310916) (lf 117659287601196) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 128106595147973) (lf 7305649325995941199894) (lf 128106595147973) (lf 128106595147973)) (lf 1007723) (lf 684626311687372816)) (node (node (lf 91277957943850287122169870) (lf 963875879145439284) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 103367511432038939215151174) (lf 130857453863016) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3506485) (lf 1143993478645645328)))) (node (node (node (node (lf 1138823) (lf 7084324427007554584600) (lf 1138823) (lf 1138823)) (node (lf 35737416605713) (lf 1144031961552699444) (lf 35737416605713) (lf 35737416605713)) (node (lf 53332287332425) (lf 8560262124484747264048) (lf 53332287332425) (lf 53332287332425)) (lf 3162439)) (node (node (lf 25840603750411) (lf 8855211861385427648542) (lf 25840603750411) (lf 25840603750411)) (node (lf 1581241) (lf 123158724870216) (lf 1581241) (lf 1581241)) (lf 1892515) (lf 9664225296)) (node (node (lf 7895918115861830975622) (lf 783720898263105580) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1728707) (lf 7674674271766769500168) (lf 1728707) (lf 1728707)) (lf 1144046262788341934) (lf 1080969474624847936)) (node (node (lf 15637733513) (lf 819750794793762862) (lf 15637733513) (lf 15637733513)) (node (lf 44535388921925) (lf 8560262110191096102934) (lf 44535388921925) (lf 44535388921925)) (lf 3178761) (lf 7379472327789397770256))) (node (node (node (lf 2617319431) (lf 819738698689445912) (lf 2617319431) (lf 2617319431)) (node (lf 106114751766673) (lf 1008906378532192310) (lf 106114751766673) (lf 106114751766673)) (node (lf 778323) (lf 9076770969544670511172) (lf 778323) (lf 778323)) (lf 3359063)) (node (node (lf 44531361898505) (lf 963857187447668766) (lf 44531361898505) (lf 44531361898505)) (node (lf 1564843) (lf 139646433132620) (lf 1564843) (lf 1564843)) (lf 6912794663) (lf 1080947480969371672)) (node (node (lf 119307280507017) (lf 1144008871808237612) (lf 119307280507017) (lf 119307280507017)) (node (lf 1035945575462789314) (lf 91268994875406) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16174948529) (lf 139646433067075)) (node (node (lf 3154485291) (lf 8855337970971087274030) (lf 3154485291) (lf 3154485291)) (node (lf 62127843385361) (lf 118759067680816) (lf 62127843385361) (lf 62127843385361)) (lf 3359007) (lf 819734300642934800))) (node (node (node (lf 13355901063) (lf 105563317338136) (lf 13355901063) (lf 13355901063)) (node (lf 31339772796967) (lf 109964048269376) (lf 31339772796967) (lf 31339772796967)) (lf 6510338079) (lf 3514795)) (node (node (lf 1237139) (lf 864777995511398430) (lf 1237139) (lf 1237139)) (node (lf 8523341855) (lf 1144031961552699476) (lf 8523341855) (lf 8523341855)) (lf 132506789404873) (lf 1080950779504255006)) (node (node (lf 999903581552427150) (lf 900814488574951468) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 48933703852101) (lf 8560226076996030562318) (lf 48933703852101) (lf 48933703852101)) (lf 2023657) (lf 123151745450051)) (node (node (lf 11879686309) (lf 9371909855430677545006) (lf 11879686309) (lf 11879686309)) (node (lf 12544200349672429731908) (lf 114362497499206) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3440941) (lf 864770298930003984))) (node (node (node (lf 13490069641) (lf 123155503644696) (lf 13490069641) (lf 13490069641)) (node (lf 9076653869361651925142) (lf 963875879145603136) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 12986944728738600517712) (lf 3449251)) (node (node (lf 47832447049751) (lf 10603888670) (lf 47832447049751) (lf 47832447049751)) (node (lf 11806492703664705601592) (lf 78074452492296) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1957999) (lf 109964249595956)) (node (node (lf 10847144912192639614982) (lf 963864884029325356) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912455614601) (lf 7969741119849947774998) (lf 114912455614601) (lf 114912455614601)) (lf 115457138711704186097745982) (lf 684626313834856464)) (node (node (lf 131403519221903) (lf 13422362676) (lf 131403519221903) (lf 131403519221903)) (node (lf 122610110881991) (lf 15972958318) (lf 122610110881991) (lf 122610110881991)) (lf 3424567) (lf 139647641436176)))) (node (node (node (node (lf 1204363) (lf 7895981166252251250712) (lf 1204363) (lf 1204363)) (node (lf 11216124835161333678096) (lf 7379562420672666271798) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 15101272279) (lf 7674728341350577111096) (lf 15101272279) (lf 15101272279)) (lf 3375437)) (node (node (lf 87420906365063) (lf 7084333437505344225310) (lf 87420906365063) (lf 87420906365063)) (node (lf 499763) (lf 1080973869248577608) (lf 499763) (lf 499763)) (lf 7047258181) (lf 1008895936393117712)) (node (node (lf 7896026205551422750854) (lf 8264925065921484406828) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 55530505150469) (lf 7969876220142187741192) (lf 55530505150469) (lf 55530505150469)) (lf 62129856716849) (lf 13423370312)) (node (node (lf 15637717129) (lf 8264961095818015064110) (lf 15637717129) (lf 15637717129)) (node (lf 1495245659191222346) (lf 118758262374436) (lf 1495245659191222346) (lf 1495245659191222346)) (lf 3326217) (lf 8264916043329066860560))) (node (node (node (lf 4764852231) (lf 1080947480969248792) (lf 4764852231) (lf 4764852231)) (node (lf 16174686353) (lf 117659958689846) (lf 16174686353) (lf 16174686353)) (node (lf 680011) (lf 8560262136579375169606) (lf 680011) (lf 680011)) (lf 3539287)) (node (node (lf 1225023082331250702) (lf 7084369466302363254814) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 4362575917) (lf 1080987063388209228) (lf 4362575917) (lf 4362575917)) (lf 16577847527) (lf 864780749256523806)) (node (node (lf 253979) (lf 819749695819005996) (lf 253979) (lf 253979)) (node (lf 1035945575395639430) (lf 130851414065166) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 69826975260759) (lf 14362001475)) (node (node (lf 15772000427) (lf 963865983540887598) (lf 15772000427) (lf 15772000427)) (node (lf 132505178546321) (lf 11812208688) (lf 132505178546321) (lf 132505178546321)) (lf 3490079) (lf 9664102416))) (node (node (node (lf 9739988966106397196292) (lf 8855301930079440338968) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 30239992635415) (lf 9371846814931498893376) (lf 30239992635415) (lf 30239992635415)) (lf 15101321431) (lf 3457381)) (node (node (lf 14161207443) (lf 9371810767442782191646) (lf 14161207443) (lf 14161207443)) (node (lf 17114341567) (lf 9372026971011221946454) (lf 17114341567) (lf 17114341567)) (lf 1974505) (lf 864785697394393132)) (node (node (lf 1351843) (lf 9371846803936382615596) (lf 1351843) (lf 1351843)) (node (lf 48933166948361) (lf 1044913187466313742) (lf 48933166948361) (lf 48933166948361)) (lf 16577798329) (lf 1008923977362178134)) (node (node (lf 26941189316623) (lf 100060658843700) (lf 26941189316623) (lf 26941189316623)) (node (lf 1531274456545771588) (lf 13288603718) (lf 1531274456545771588) (lf 1531274456545771588)) (lf 3359023) (lf 109960827043856))) (node (node (node (lf 2885804043) (lf 1143997876692221976) (lf 2885804043) (lf 2885804043)) (node (lf 1515577) (lf 8265105220901695832128) (lf 1515577) (lf 1515577)) (lf 12987084341976316444752) (lf 3359103)) (node (node (lf 118207768879251) (lf 139648580960286) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115691389105) (lf 7969669054559328321544) (lf 106115691389105) (lf 106115691389105)) (lf 69826438324271) (lf 13087719478)) (node (node (lf 12282290311) (lf 9371909854331165917228) (lf 12282290311) (lf 12282290311)) (node (lf 128107132035269) (lf 7305739397988488773654) (lf 128107132035269) (lf 128107132035269)) (lf 140203706269886) (lf 6420178585559972954128)) (node (node (lf 8781505959783715651750) (lf 123151745384500) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9076798002144061571270) (lf 9076770951952484466724) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3391803) (lf 9371954874934276915216)))) (node (node (node (node (lf 1597587) (lf 6715398552731947221016) (lf 1597587) (lf 1597587)) (node (lf 12953460911) (lf 7896071254737473241142) (lf 12953460911) (lf 12953460911)) (node (lf 14564384921) (lf 7674737355146901635140) (lf 14564384921) (lf 14564384921)) (lf 3490125)) (node (node (lf 96217938911367) (lf 8264925058224903012382) (lf 96217938911367) (lf 96217938911367)) (node (lf 516147) (lf 9372026963314640552008) (lf 516147) (lf 516147)) (lf 1892455) (lf 711652308504789016)) (node (node (lf 48932092846103) (lf 864785690750517292) (lf 48932092846103) (lf 48932092846103)) (node (lf 13423386818) (lf 8560181037701221892104) (lf 13423386818) (lf 13423386818)) (lf 13577380161132323012656) (lf 1144024264971190339)) (node (node (lf 15637880969) (lf 105564793733166) (lf 15637880969) (lf 15637880969)) (node (lf 53331750395977) (lf 114360350015526) (lf 53331750395977) (lf 53331750395977)) (lf 3293455) (lf 7084333429808762830864))) (node (node (node (lf 9597689991) (lf 100065759117336) (lf 9597689991) (lf 9597689991)) (node (lf 3691421747) (lf 1008906378532257846) (lf 3691421747) (lf 3691421747)) (node (lf 1827027) (lf 9076843038133824847960) (lf 1827027) (lf 1827027)) (lf 3473755)) (node (node (lf 14026940559) (lf 819741999237611550) (lf 14026940559) (lf 14026940559)) (node (lf 4362592303) (lf 17046683732) (lf 4362592303) (lf 4362592303)) (lf 16577781927) (lf 10940039198)) (node (node (lf 10551960965571011592206) (lf 9371765739143089799212) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57729259987013) (lf 8781442890692871716878) (lf 57729259987013) (lf 57729259987013)) (lf 17114783975) (lf 15033983072)) (node (node (lf 1417261) (lf 123156980039726) (lf 1417261) (lf 1417261)) (node (lf 131955422724240) (lf 135252279214136) (lf 131955422724240) (lf 131955422724240)) (lf 3309861) (lf 7379517363785671557136))) (node (node (node (lf 9740205143287027277828) (lf 9371846792941266337816) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 93696104730989123407855654) (lf 1008911876090331200) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 14967038111) (lf 3342697)) (node (node (lf 17044108140563) (lf 8855337962174994251806) (lf 17044108140563) (lf 17044108140563)) (node (lf 12819226783) (lf 13288128539) (lf 12819226783) (lf 12819226783)) (lf 1958123) (lf 1080958479508570156)) (node (node (lf 1351717) (lf 1008900880974053420) (lf 1351717) (lf 1351717)) (node (lf 57730333745161) (lf 118757322850326) (lf 57730333745161) (lf 57730333745161)) (lf 1777849) (lf 1080987068958376032)) (node (node (lf 61026049810447) (lf 1080963973643681844) (lf 61026049810447) (lf 61026049810447)) (node (lf 48934106488855) (lf 13959692368) (lf 48934106488855) (lf 48934106488855)) (lf 3375413) (lf 9664299024))) (node (node (node (lf 1663115) (lf 9372026936926361485336) (lf 1663115) (lf 1663115)) (node (lf 35737953542169) (lf 9371954901322555981888) (lf 35737953542169) (lf 35737953542169)) (lf 15101313232) (lf 3506559)) (node (node (lf 100615582834823) (lf 1144001175227105310) (lf 100615582834823) (lf 100615582834823)) (node (lf 12953518256) (lf 108860778528776) (lf 12953518256) (lf 12953518256)) (lf 132507192058031) (lf 12885426211)) (node (node (lf 8486322024707295297670) (lf 864786790262145070) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8560262142083443769540) (lf 7969876227838769135638) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 70927023611969) (lf 86871082516496)) (node (node (lf 8781505959233624260750) (lf 14362001460) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798001593970114710) (lf 9076770953051996094502) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3375425) (lf 711652307498156056))))) (node (node (node (node (node (lf 548871) (lf 9371657641756916432920) (lf 548871) (lf 548871)) (node (lf 35737416622097) (lf 131948912214068) (lf 35737416622097) (lf 35737416622097)) (node (lf 53332287348809) (lf 8560181059691454447664) (lf 53332287348809) (lf 53332287348809)) (lf 3522881)) (node (node (lf 11543904394) (lf 94568603549726) (lf 11543904394) (lf 11543904394)) (node (lf 1515703) (lf 1144024264971223112) (lf 1515703) (lf 1515703)) (lf 106994141370981130044981282) (lf 864770297789153296)) (node (node (lf 100615985488007) (lf 9371954882630858309662) (lf 100615985488007) (lf 100615985488007)) (node (lf 1614019) (lf 9127854088) (lf 1614019) (lf 1614019)) (lf 9372026984762366017710) (lf 963875879145463872)) (node (node (lf 15637815463) (lf 1080959575597154350) (lf 15637815463) (lf 15637815463)) (node (lf 7181279307) (lf 7969930271034297679894) (lf 7181279307) (lf 7181279307)) (lf 3449251) (lf 774698304234946576))) (node (node (node (lf 1105927) (lf 7895990173451506008088) (lf 1105927) (lf 1105927)) (node (lf 132503030849681) (lf 12214435894) (lf 132503030849681) (lf 132503030849681)) (node (lf 778333) (lf 8560226106682844512324) (lf 778333) (lf 778333)) (lf 3473749)) (node (node (lf 783713206245908614) (lf 86866519293982) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 417819) (lf 17046683724) (lf 417819) (lf 417819)) (lf 7449927751) (lf 13087473688)) (node (node (lf 10268893321) (lf 963864884029063212) (lf 10268893321) (lf 10268893321)) (node (lf 127008023060679) (lf 7305586271203111387150) (lf 127008023060679) (lf 127008023060679)) (lf 132507191877809) (lf 117653516156995)) (node (node (lf 1044936280432230536) (lf 9371810776238875213870) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 62127843418129) (lf 107763951239216) (lf 62127843418129) (lf 62127843418129)) (lf 3408153) (lf 8264925050528321617936))) (node (node (node (lf 11208351879) (lf 9371765728147973521432) (lf 11208351879) (lf 11208351879)) (node (lf 31339638579237) (lf 9371954895824997842998) (lf 31339638579237) (lf 31339638579237)) (lf 1826911) (lf 3440993)) (node (node (lf 114910844559497) (lf 7379562407478526738462) (lf 114910844559497) (lf 114910844559497)) (node (lf 8523341879) (lf 139653010145376) (lf 8523341879) (lf 8523341879)) (lf 1621357445551800392) (lf 1008893184392585246)) (node (node (lf 122056462221454) (lf 8265006130714777223212) (lf 122056462221454) (lf 122056462221454)) (node (lf 57730333745223) (lf 8560181040999756775438) (lf 57730333745223) (lf 57730333745223)) (lf 16577650871) (lf 17046683715)) (node (node (lf 1351112876781576228) (lf 1144009971320127534) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 14430134419) (lf 127556503011396) (lf 14430134419) (lf 14430134419)) (lf 3309867) (lf 7379562399781945344016))) (node (node (node (lf 13490004103) (lf 1143997876692156440) (lf 13490004103) (lf 13490004103)) (node (lf 135801968418967) (lf 123158187999296) (lf 135801968418967) (lf 135801968418967)) (lf 70925010313305) (lf 3482023)) (node (node (lf 47830836371475) (lf 1008893184392658974) (lf 47830836371475) (lf 47830836371475)) (node (lf 70922862534705) (lf 16509788278) (lf 70922862534705) (lf 70922862534705)) (lf 1925293) (lf 13087653934)) (node (node (lf 11544076450) (lf 123156845821996) (lf 11544076450) (lf 11544076450)) (node (lf 110514274869385) (lf 7969732112650693017622) (lf 110514274869385) (lf 110514274869385)) (lf 2089087) (lf 7084234350616960499728)) (node (node (lf 131403519221931) (lf 1008911876090232884) (lf 131403519221931) (lf 131403519221931)) (node (lf 103366625961301253300994070) (lf 135255500439656) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3522869) (lf 117657408552976)))) (node (node (node (node (lf 1204359) (lf 774702703892070424) (lf 1204359) (lf 1204359)) (node (lf 62126769446957) (lf 1080987063388209204) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332287332377) (lf 9076770958549554233392) (lf 53332287332377) (lf 53332287332377)) (lf 3293511)) (node (node (lf 25840603750407) (lf 9371720695450234617886) (lf 25840603750407) (lf 25840603750407)) (node (lf 12953526425) (lf 131954818023496) (lf 12953526425) (lf 12953526425)) (lf 1925315) (lf 13087408144)) (node (node (lf 7896026205551489900690) (lf 95669054717996) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 46734412161093) (lf 8560117987306438590472) (lf 46734412161093) (lf 46734412161093)) (lf 1974385) (lf 1144019869408149568)) (node (node (lf 11879620745) (lf 100067235512366) (lf 11879620745) (lf 11879620745)) (node (lf 12249052440094493458500) (lf 972859991474765846) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 3211529) (lf 774698305845559312))) (node (node (node (lf 4764803079) (lf 83567984410648) (lf 4764803079) (lf 4764803079)) (node (lf 132504104607917) (lf 1080963973643862070) (lf 132504104607917) (lf 132504104607917)) (node (lf 778315) (lf 7969930297422576746566) (lf 778315) (lf 778315)) (lf 3408215)) (node (node (lf 44533509398543) (lf 1008893184392462366) (lf 44533509398543) (lf 44533509398543)) (node (lf 1466539) (lf 1008923970718318668) (lf 1466539) (lf 1466539)) (lf 16040927463) (lf 1143997876692082712)) (node (node (lf 14563877001) (lf 7084369473998944649260) (lf 14563877001) (lf 14563877001)) (node (lf 963880284776317062) (lf 96766553096206) (lf 963880284776317062) (lf 963880284776317062)) (lf 1085498367650955440) (lf 1335380)) (node (node (lf 3020251147) (lf 9371846805035894243374) (lf 3020251147) (lf 3020251147)) (node (lf 62128917192721) (lf 127555160834096) (lf 62128917192721) (lf 62128917192721)) (lf 3408159) (lf 864770297587728400))) (node (node (node (lf 13356032135) (lf 864774696976515096) (lf 13356032135) (lf 13356032135)) (node (lf 31339772698647) (lf 900825484228100160) (lf 31339772698647) (lf 31339772698647)) (lf 8523604055) (lf 3539297)) (node (node (lf 1466515) (lf 7896071241543333707806) (lf 1466515) (lf 1466515)) (node (lf 12953575607) (lf 1080987063388209236) (lf 12953575607) (lf 12953575607)) (lf 15638257865) (lf 1144003926154002462)) (node (node (lf 303139) (lf 109962706092076) (lf 303139) (lf 303139)) (node (lf 57729796874309) (lf 936826796409225230) (lf 57729796874309) (lf 57729796874309)) (lf 2023641) (lf 131948912214083)) (node (node (lf 1450157) (lf 8855446057362144362542) (lf 1450157) (lf 1450157)) (node (lf 12544200349672429731908) (lf 118760544075846) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3457325) (lf 8265006115321614434320))) (node (node (node (lf 13490135177) (lf 131951596797976) (lf 13490135177) (lf 13490135177)) (node (lf 9076626847213796245654) (lf 1008911876090396736) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 12987084341976450695256) (lf 3187075)) (node (node (lf 84023517546408279781031942) (lf 117658348077086) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11806492703664705601584) (lf 7231799291609604079624) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 69826572574827) (lf 123158389325876)) (node (node (lf 12282355879) (lf 1008900880974118956) (lf 12282355879) (lf 12282355879)) (node (lf 128107668906183) (lf 7305703369191469744150) (lf 128107668906183) (lf 128107668906183)) (lf 140204243271902) (lf 8855121781696298680336)) (node (node (lf 131404458746023) (lf 622644) (lf 131404458746023) (lf 131404458746023)) (node (lf 119311441649815) (lf 16509829238) (lf 119311441649815) (lf 119311441649815)) (lf 3506487) (lf 1080943082922999824)))) (node (node (node (node (lf 1335435) (lf 8855211858086892765208) (lf 1335435) (lf 1335435)) (node (lf 11879702701) (lf 864791189114060854) (lf 11879702701) (lf 11879702701)) (node (lf 123709622509721) (lf 8560172056890246201400) (lf 123709622509721) (lf 123709622509721)) (lf 3391821)) (node (node (lf 96216999387271) (lf 783713201681711134) (lf 96216999387271) (lf 96216999387271)) (node (lf 499755) (lf 1144024264971288648) (lf 499755) (lf 499755)) (lf 7047258149) (lf 1080953530431176720)) (node (node (lf 1253401) (lf 8855220876281263800364) (lf 1253401) (lf 1253401)) (node (lf 97926681079912863791333380) (lf 8560172030501967134728) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 70926084153425) (lf 109956800512067)) (node (node (lf 12416589961) (lf 9371765740242601426990) (lf 12416589961) (lf 12416589961)) (node (lf 1495245658989871172) (lf 135250937036836) (lf 1495245658989871172) (lf 1495245658989871172)) (lf 3522827) (lf 8855211853688846254096))) (node (node (node (lf 2617434119) (lf 1143997876691959832) (lf 2617434119) (lf 2617434119)) (node (lf 132504104607889) (lf 123157516910646) (lf 132504104607889) (lf 132504104607889)) (node (lf 679963) (lf 9076843028238220197958) (lf 679963) (lf 679963)) (lf 3359067)) (node (node (lf 1225023082331250696) (lf 7379517371482252951582) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 4094074925) (lf 1144046255204073548) (lf 4094074925) (lf 4094074925)) (lf 16040911047) (lf 900806791725080606)) (node (node (lf 221195) (lf 7896026213243641315372) (lf 221195) (lf 221195)) (node (lf 1646665) (lf 135249460641806) (lf 1646665) (lf 1646665)) (lf 69826975031351) (lf 14362894422)) (node (node (lf 11745452171) (lf 1144009971320061998) (lf 11745452171) (lf 11745452171)) (node (lf 132506252353681) (lf 107764488110136) (lf 132506252353681) (lf 132506252353681)) (lf 3522847) (lf 1080943082922737680))) (node (node (node (lf 9740205138888510980100) (lf 9371810764144247308312) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 65424633258023) (lf 12885524544) (lf 65424633258023) (lf 65424633258023)) (lf 17114603743) (lf 3178857)) (node (node (lf 1253523) (lf 900806791993557022) (lf 1253523) (lf 1253523)) (node (lf 12819292335) (lf 9372026976508780085344) (lf 12819292335) (lf 12819292335)) (lf 16175145161) (lf 900827139401121836)) (node (node (lf 1368227) (lf 11543347244) (lf 1368227) (lf 1368227)) (node (lf 57729259970569) (lf 101165136543766) (lf 57729259970569) (lf 57729259970569)) (lf 16577667257) (lf 1080981565829988419)) (node (node (lf 61026184060967) (lf 12214255668) (lf 61026184060967) (lf 61026184060967)) (node (lf 1531274456747122756) (lf 118761215164496) (lf 1531274456747122756) (lf 1531274456747122756)) (lf 3457327) (lf 8265042144118633463824))) (node (node (node (lf 9814001136677396004875) (lf 8855401009271242670104) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 35737953558581) (lf 8855401031261475225664) (lf 35737953558581) (lf 35737953558581)) (lf 123710025179345) (lf 3383707)) (node (node (lf 87421443301511) (lf 963857187447930910) (lf 87421443301511) (lf 87421443301511)) (node (lf 106115624272048) (lf 8559964864919107715080) (lf 106115624272048) (lf 106115624272048)) (lf 69826438291503) (lf 100061195821110)) (node (node (lf 15503646887) (lf 8855446056262632734764) (lf 15503646887) (lf 15503646887)) (node (lf 114912455598217) (lf 7674674279463350894614) (lf 114912455598217) (lf 114912455598217)) (lf 1148553160883421374) (lf 6715326490739862650896)) (node (node (lf 8781442908838841073806) (lf 131948912148532) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9076798002144061571222) (lf 7305793449980110340134) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3506491) (lf 9372026932528314974224)))) (node (node (node (node (lf 873787397950750854) (lf 7084333434206809341976) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 11879702673) (lf 8265006136212335362102) (lf 11879702673) (lf 11879702673)) (node (lf 15101272265) (lf 7969885260326791331908) (lf 15101272265) (lf 15101272265)) (lf 3539277)) (node (node (lf 6420178585566483398790) (lf 8855220868584682405918) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 516139) (lf 688204) (lf 516139) (lf 516139)) (lf 7449944167) (lf 774702703288090648)) (node (node (lf 48932092846089) (lf 900814488306352172) (lf 48932092846089) (lf 48932092846089)) (node (lf 1614018) (lf 8560226073697495678984) (lf 1614018) (lf 1614018)) (lf 16175194345) (lf 1144024269602144328)) (node (node (lf 828759099600830600) (lf 864786791604420654) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 62127843418185) (lf 118758396592166) (lf 62127843418185) (lf 62127843418185)) (lf 3326223) (lf 7379481334988652527632))) (node (node (node (lf 10134560903) (lf 819738700702728216) (lf 10134560903) (lf 10134560903)) (node (lf 3557187603) (lf 8265105215404137693238) (lf 3557187603) (lf 3557187603)) (lf 14899888330) (lf 3539291)) (node (node (lf 114908697059465) (lf 7896026205547059920926) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362592287) (lf 123159664394326) (lf 4362592287) (lf 4362592287)) (lf 15503777959) (lf 10603749406)) (node (node (lf 10551960982613777399830) (lf 864785691555921964) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 40136939708425) (lf 792711608333107214) (lf 40136939708425) (lf 40136939708425)) (lf 17114783959) (lf 16107462768)) (node (node (lf 26941055131685) (lf 131953073193006) (lf 26941055131685) (lf 26941055131685)) (node (lf 131956429430928) (lf 12349079608) (lf 131956429430928) (lf 131956429430928)) (lf 3162407) (lf 819734302119346192))) (node (node (node (lf 84122371432583) (lf 10201169944) (lf 84122371432583) (lf 84122371432583)) (node (lf 93696104730989123407855638) (lf 1080969471202000960) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 17114587295) (lf 3391851)) (node (node (lf 17044108140551) (lf 9371846796239801221150) (lf 17044108140551) (lf 17044108140551)) (node (lf 17114325167) (lf 13288562758) (lf 17114325167) (lf 17114325167)) (lf 1925323) (lf 1080958476085649452)) (node (node (lf 29140078338053) (lf 1080958476085723180) (lf 29140078338053) (lf 29140078338053)) (node (lf 99135164195684672269221896) (lf 130851950936086) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15638143161) (lf 1144037459110920259)) (node (node (lf 61026049777679) (lf 1144014369366392884) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426915254295) (lf 127557845188696) (lf 65426915254295) (lf 65426915254295)) (lf 3391797) (lf 79170474967056))) (node (node (node (lf 1187979) (lf 6420241643651337650206) (lf 1187979) (lf 1187979)) (node (lf 12953526455) (lf 9372026958916594040896) (lf 12953526455) (lf 12953526455)) (lf 15101264080) (lf 3539327)) (node (node (lf 118207768879239) (lf 8265105202209998159902) (lf 118207768879239) (lf 118207768879239)) (node (lf 565315) (lf 114358336749576) (lf 565315) (lf 565315)) (lf 140203907735727) (lf 12886237248)) (node (node (lf 11208532105) (lf 95662612316206) (lf 11208532105) (lf 11208532105)) (node (lf 7969930299079227113608) (lf 8560172038198548529174) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 70926084087873) (lf 8264852992934283558928)) (node (node (lf 1450033) (lf 15033172020) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 7305793455477668479024) (lf 1777753) (lf 1777753)) (lf 3408193) (lf 6715326495137909162008))))) (node (node (node (node (node (lf 548883) (lf 774702702281457688) (lf 548883) (lf 548883)) (node (lf 62126769446959) (lf 139646433132596) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332287348761) (lf 9076689893756261417008) (lf 53332287348761) (lf 53332287348761)) (lf 3547567)) (node (node (lf 1171471) (lf 7895981169550786134046) (lf 1171471) (lf 1171471)) (node (lf 12416639129) (lf 13422461000) (lf 12416639129) (lf 12416639129)) (lf 1925351) (lf 900799095143686160)) (node (node (lf 118208171532423) (lf 9372026940224896368670) (lf 118208171532423) (lf 118208171532423)) (node (lf 1630403) (lf 7231952413996934955016) (lf 1630403) (lf 1630403)) (lf 1080995317913796782) (lf 1008911876090232867)) (node (node (lf 12416508041) (lf 1144009971319865390) (lf 12416508041) (lf 12416508041)) (node (lf 5167996939) (lf 8560226081394077073430) (lf 5167996939) (lf 5167996939)) (lf 3482023) (lf 6715389541134645952528))) (node (node (node (lf 1006706695) (lf 8855220865286147522584) (lf 1006706695) (lf 1006706695)) (node (lf 12953460909) (lf 100061195894838) (lf 12953460909) (lf 12953460909)) (node (lf 761939) (lf 936856483223175236) (lf 761939) (lf 761939)) (lf 3490133)) (node (node (lf 1187857) (lf 10603626526) (lf 1187857) (lf 1187857)) (node (lf 94905178124558540946620442) (lf 117653516222540) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 7449927719) (lf 83568521404440)) (node (node (lf 12416393367) (lf 1008900880973856812) (lf 12416393367) (lf 12416393367)) (node (lf 118210990497927) (lf 7969669057857863204878) (lf 118210990497927) (lf 118210990497927)) (lf 16175145169) (lf 123151745384515)) (node (node (lf 1044936280432214152) (lf 109962840309806) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 62128917192777) (lf 108863462883376) (lf 62128917192777) (lf 62128917192777)) (lf 3424537) (lf 8855220860888101011472))) (node (node (node (lf 13355835527) (lf 7379562404179991855128) (lf 13355835527) (lf 13355835527)) (node (lf 1387141674337476658) (lf 9372026953419035902006) (lf 1387141674337476658) (lf 1387141674337476658)) (lf 6510338135) (lf 3473761)) (node (node (lf 936845489248256136) (lf 864777994974527518) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 4228243487) (lf 139654083887216) (lf 4228243487) (lf 4228243487)) (lf 1621357445551784008) (lf 1008913529518686238)) (node (node (lf 122058542669974) (lf 8855301941074556616748) (lf 122058542669974) (lf 122058542669974)) (node (lf 48933166964745) (lf 9076689875064563744782) (lf 48933166964745) (lf 48933166964745)) (lf 140204310192311) (lf 17047249022)) (node (node (lf 1417387) (lf 8265105211006091182126) (lf 1417387) (lf 1417387)) (node (lf 117661905731730) (lf 135253084520516) (lf 117661905731730) (lf 117661905731730)) (lf 3375405) (lf 864770298393133072))) (node (node (node (lf 10268844169) (lf 10201235480) (lf 10268844169) (lf 10268844169)) (node (lf 7010591510958326464662) (lf 131954281152576) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 70925010280529) (lf 3252619)) (node (node (lf 30238650327047) (lf 1080950779504328734) (lf 30238650327047) (lf 30238650327047)) (node (lf 11806208975238779568176) (lf 972885277557686299) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1974445) (lf 1080959579020197934)) (node (node (lf 1368103) (lf 131952938975276) (lf 1368103) (lf 1368103)) (node (lf 119311039013063) (lf 9076536757075279380502) (lf 119311039013063) (lf 119311039013063)) (lf 115457138711704186634747966) (lf 7379382255796850196496)) (node (node (lf 97318524477583) (lf 1080969471201902644) (lf 97318524477583) (lf 97318524477583)) (node (lf 103367511432038939215151126) (lf 15570305128) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3359031) (lf 123154966773776)))) (node (node (node (node (lf 1335431) (lf 94568200896536) (lf 1335431) (lf 1335431)) (node (lf 62125695672337) (lf 1144037459110920244) (lf 62125695672337) (lf 62125695672337)) (node (lf 48933972287513) (lf 1071953476928258096) (lf 48933972287513) (lf 48933972287513)) (lf 3342663)) (node (node (lf 9961448974183116652550) (lf 783713200071098398) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1515673) (lf 139651399532616) (lf 1515673) (lf 1515673)) (lf 1925283) (lf 79170474893328)) (node (node (lf 7896026202252887867526) (lf 783720898799976492) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 55531042086981) (lf 7305793433487435923464) (lf 55531042086981) (lf 55531042086981)) (lf 62129856913457) (lf 109956263641155)) (node (node (lf 12416491657) (lf 819750795330633774) (lf 12416491657) (lf 12416491657)) (node (lf 12249052440094493458500) (lf 9076843001849941131286) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 3227913) (lf 94567664025616))) (node (node (node (lf 1543626759) (lf 10200973336) (lf 1543626759) (lf 1543626759)) (node (lf 12953460881) (lf 1144014369366573110) (lf 12953460881) (lf 12953460881)) (node (lf 1007711) (lf 8560226107782356140102) (lf 1007711) (lf 1007711)) (lf 3424599)) (node (node (lf 44533509398537) (lf 1080950779504132126) (lf 44533509398537) (lf 44533509398537)) (node (lf 12752142506) (lf 1080981565829988428) (lf 12752142506) (lf 12752142506)) (lf 16577798375) (lf 86865915314206)) (node (node (lf 119309428007049) (lf 819749695282135084) (lf 119309428007049) (lf 119309428007049)) (node (lf 1035937878814244998) (lf 114358739402766) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 7718199347) (lf 688195)) (node (node (lf 90068884478223274941366282) (lf 11677564974) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 132506252353737) (lf 130853695766576) (lf 132506252353737) (lf 132506252353737)) (lf 3440927) (lf 900799095143563280))) (node (node (node (lf 1122313) (lf 7896071238244798824472) (lf 1122313) (lf 1122313)) (node (lf 65424767508519) (lf 7896107289032050409536) (lf 65424767508519) (lf 65424767508519)) (lf 6376054815) (lf 3195235)) (node (node (lf 1728659) (lf 8265006123018195828766) (lf 1728659) (lf 1728659)) (node (lf 12953575599) (lf 1144046255204073556) (lf 12953575599) (lf 12953575599)) (lf 1908967) (lf 1144001175226966046)) (node (node (lf 319523) (lf 7896107278036934131756) (lf 319523) (lf 319523)) (node (lf 44535120437257) (lf 8560262105793049591822) (lf 44535120437257) (lf 44535120437257)) (lf 2023609) (lf 139646433132611)) (node (node (lf 1417381) (lf 9371954891426951331886) (lf 1417381) (lf 1417381)) (node (lf 1531274456747122770) (lf 127556637229126) (lf 1531274456747122770) (lf 1531274456747122770)) (lf 3506477) (lf 8855301925681393827856))) (node (node (node (lf 900803498022609030) (lf 139648178307096) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 9076653869361651826838) (lf 1080969471202066496) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 12987084341976450695248) (lf 3219847)) (node (node (lf 87421443301523) (lf 123155906297886) (lf 87421443301523) (lf 87421443301523)) (node (lf 11806492703664705568816) (lf 7305586267904576503816) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 69826572574823) (lf 900827140072210486)) (node (node (lf 11745419399) (lf 8265105209906579554348) (lf 11745419399) (lf 11745419399)) (node (lf 119310502125705) (lf 7969786155846221561878) (lf 119310502125705) (lf 119310502125705)) (lf 140204243271870) (lf 9371630615761105649680)) (node (node (lf 131403384938639) (lf 5637767220) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609976533143) (lf 7969885242734605287460) (lf 122609976533143) (lf 122609976533143)) (lf 3522871) (lf 1143993478645710864)))) (node (node (node (node (lf 1597579) (lf 9371720692151699734552) (lf 1597579) (lf 1597579)) (node (lf 106114751783085) (lf 105565330604086) (lf 106114751783085) (lf 106114751783085)) (node (lf 14564384969) (lf 7969885253729721565240) (lf 14564384969) (lf 14564384969)) (lf 3440973)) (node (node (lf 96217938927759) (lf 95668115193886) (lf 96217938927759) (lf 96217938927759)) (node (lf 499739) (lf 8855401035659521736776) (lf 499739) (lf 499739)) (lf 6778560549) (lf 1080943082922860560)) (node (node (lf 31337759301641) (lf 9371729710346070769708) (lf 31337759301641) (lf 31337759301641)) (node (lf 97926681115941660810297348) (lf 7674737322161552801800) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 70926084153393) (lf 963880277192015939)) (node (node (lf 15637881009) (lf 7379562416274619760686) (lf 15637881009) (lf 15637881009)) (node (lf 1495245659191222340) (lf 11006902308) (lf 1495245659191222340) (lf 1495245659191222340)) (lf 3211535) (lf 9371720687753653223440))) (node (node (node (lf 4764917767) (lf 7084369463003828371480) (lf 4764917767) (lf 4764917767)) (node (lf 8855301943827497320592) (lf 131953610063926) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 614427) (lf 9076770976141740277840) (lf 614427) (lf 614427)) (lf 3391835)) (node (node (lf 9731956873) (lf 819741998700740638) (lf 9731956873) (lf 9731956873)) (node (lf 1564735) (lf 14362001492) (lf 1564735) (lf 1564735)) (lf 16040911015) (lf 900827138461597726)) (node (node (lf 1302559) (lf 8264961094718503436332) (lf 1302559) (lf 1302559)) (node (lf 44535120453701) (lf 9530507278) (lf 44535120453701) (lf 44535120453701)) (lf 13798732086116386390102) (lf 15033720928)) (node (node (lf 15772016811) (lf 11677630510) (lf 15772016811) (lf 15772016811)) (node (lf 131956429430984) (lf 108863999754296) (lf 131956429430984) (lf 131956429430984)) (lf 3178789) (lf 1143993478645448720))) (node (node (node (lf 9740205143286557491204) (lf 109961363914776) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 65424633159703) (lf 105558754033728) (lf 65424633159703) (lf 65424633159703)) (lf 15101321375) (lf 3211625)) (node (node (lf 1245330) (lf 109961766567966) (lf 1245330) (lf 1245330)) (node (lf 12819292319) (lf 13153894427) (lf 12819292319) (lf 12819292319)) (lf 1908937) (lf 11544059948)) (node (node (lf 1400995) (lf 94563637755948) (lf 1400995) (lf 1400995)) (node (lf 57730333810761) (lf 108861718052886) (lf 57730333810761) (lf 57730333810761)) (lf 1908953) (lf 1144031961552699459)) (node (node (lf 61026184060943) (lf 963870381587218484) (lf 61026184060943) (lf 61026184060943)) (node (lf 1761367) (lf 127557308317776) (lf 1761367) (lf 1761367)) (lf 3506479) (lf 8855337954478412857360))) (node (node (node (lf 1171595) (lf 9371909843336049639448) (lf 1171595) (lf 1171595)) (node (lf 31339772813337) (lf 9371909865326282195008) (lf 31339772813337) (lf 31339772813337)) (lf 123709958062288) (lf 3408255)) (node (node (lf 100615985504407) (lf 1008893184392724510) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953567416) (lf 96766150443016) (lf 12953567416) (lf 12953567416)) (lf 13503521126143666995246) (lf 1008906378532118582)) (node (node (lf 100617059360903) (lf 9371954890327439704108) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595131529) (lf 828744803398647830) (lf 128106595131529) (lf 128106595131529)) (lf 70927023743073) (lf 7084261372214724771856)) (node (node (lf 8781505959783715651726) (lf 139646433067060) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9076770979996205891734) (lf 9076680881059448520742) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3522875) (lf 6346391613663047041048)))) (node (node (node (node (lf 2483101701) (lf 783709903146827800) (lf 2483101701) (lf 2483101701)) (node (lf 16174686383) (lf 9371810780636921724982) (lf 16174686383) (lf 16174686383)) (node (lf 15101272217) (lf 8560181070686570725444) (lf 15101272217) (lf 15101272217)) (lf 3375445)) (node (node (lf 711647915559436422) (lf 9371729702649489375262) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 516123) (lf 14362001484) (lf 516123) (lf 516123)) (lf 7047274567) (lf 783709901133471768)) (node (node (lf 1261056275853262856) (lf 94563100688428) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1630279) (lf 8560262102494514708488) (lf 1630279) (lf 1630279)) (lf 16175194321) (lf 622659)) (node (node (lf 1044936280432230564) (lf 7896071250339426730030) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 44535388905489) (lf 135251071254566) (lf 44535388905489) (lf 44535388905489)) (lf 3440913) (lf 783705505100316688))) (node (node (node (lf 11208302727) (lf 7896026202248525037592) (lf 11208302727) (lf 11208302727)) (node (lf 7717953587) (lf 8855401025763917086774) (lf 7717953587) (lf 7717953587)) (lf 6510321749) (lf 3318163)) (node (node (lf 11879456905) (lf 8264961087021922041886) (lf 11879456905) (lf 11879456905)) (node (lf 8523358271) (lf 131955757547606) (lf 8523358271) (lf 8523358271)) (lf 9076870068535266164902) (lf 13087522846)) (node (node (lf 10551960982613777399822) (lf 105564659515436) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 48933703852103) (lf 882783600880680974) (lf 48933703852103) (lf 48933703852103)) (lf 17114783927) (lf 16107044931)) (node (node (lf 11068316686594672508964) (lf 139649654702126) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 1080987069898621072) (lf 108864805060676) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 3227943) (lf 100065222246416))) (node (node (node (lf 9731907719) (lf 83568521478168) (lf 9731907719) (lf 9731907719)) (node (lf 135802102669491) (lf 1144019866924712000) (lf 135802102669491) (lf 135802102669491)) (lf 1144037465621446814) (lf 3342703)) (node (node (lf 30238650343447) (lf 10603823134) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114325151) (lf 14496235547) (lf 17114325151) (lf 17114325151)) (lf 1925291) (lf 864786796906020910)) (node (node (lf 55528894341157) (lf 1144008871808434220) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912455614661) (lf 135249997512726) (lf 114912455614661) (lf 114912455614661)) (lf 135255501242552) (lf 1144046257687216240)) (node (node (lf 91276186993368266130636814) (lf 105558217064500) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 65426781003799) (lf 135254426697816) (lf 65426781003799) (lf 65426781003799)) (lf 3424565) (lf 1008885487811264528))) (node (node (node (lf 11611021451) (lf 774706000816341022) (lf 11611021451) (lf 11611021451)) (node (lf 106115288719513) (lf 13422395464) (lf 106115288719513) (lf 106115288719513)) (lf 843877) (lf 774708755769425936)) (node (node (lf 118209782161559) (lf 8855401012569777553438) (lf 118209782161559) (lf 118209782161559)) (node (lf 581699) (lf 118756383326216) (lf 581699) (lf 581699)) (lf 140203773485231) (lf 12885450816)) (node (node (lf 15637733541) (lf 11677368366) (lf 15637733541) (lf 15637733541)) (node (lf 8560226109437932765320) (lf 7674737329858134196246) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 3195139) (lf 8855148803294062952464)) (node (node (lf 35737416622125) (lf 16107044916) (lf 35737416622125) (lf 35737416622125)) (node (lf 53332287348821) (lf 7969876242132420296752) (lf 53332287348821) (lf 53332287348821)) (lf 3440961) (lf 7084261376612771282968))))))
set_option maxRecDepth 524288 in
private def p20458 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x128432545e98bd20972307c4ab00720754307460d895600e4284860d029d17062e083db0cc931ee01b8ce297e70abc5f8c1c71447137c5114b6788da16543214b65836e12425b1c3ad157d288e03c8156898b13145b148d985a20be2325c6530a32192a45ac493098519d632a8cb68ce319c446c80df144519c607180e1116905a607181688cd70b440a1466587c22fca2e0cb6507b22d9a263c24d0b8113161ed83dd17e111fe263847f09891976020832c8c6f010431b427185aa09c2325cc9b0c95194e0188ce08ca312840a7464b89261302324c4b50661170627085c1194518ee13c89d8806700cc31d460f8c1e138231fc07d003918f622b81488c77138425581d30c1f183c2e1814e8c7312f4198463789620cc231ac4a11939181e0158cc68b7b053463d4139826604e209fc133027d0c6617e8318864709d42de41418266050209ec133027904ee099813a82d30bfc191414f829e05a22b3c5610acd15a62b085688ad715842b540758c0e01d22f7c6070bdd16d630385b48c4f192c324461b8c96189a2fcc64b0c3516a632585a88b3b17e42ce45938bf2164a004c63f0011166e31f859a8933199424c46198cca18622d0c6650b41184633586108bbf19ac2ef44d98ce213622cac6710b29160e33885828c2b19c430a45c58cea17122f3c6750bcd136632e84d88933194c24c44858ca2121221cc63d087117d631c84388be718ec21c45c58c6a10e22cac63708710a9e2fa82a68b0717cc15341af8b8a06ba03ac59500e900262c18008994700e466445a7860e32fa0bdc15502f5138601c8ca286130c2427041b9859e169a0abc15703710e26184838882cb054c0b24331860e0cc2121c15904850f1e18583c68a8f0b642a34c63809a318a67cc2ad055609a267bc0ef003905ae250814f19da05aa67ac04119e712d46354cf18c8611aa2e1c5f90b8532760a781d50a1e3272677c10f002602822bac4590ae931fe2248c7e99db326c261460b8926127c3054ceb87c221a2674c6430c4319c43104ce385fe338a673c14f02d5339624f832099c70f6c19143f9829e0fe2670c4a1198d337e0238c6499bb124c24e850f0981196e2c9865b0981336e32d8592865f12c41838041065d336622a847a8be319d42f882a699af0b4c17c4cc7829e331a2d1c5f90b45335626d851d09d1334e096806e99a3135c0374ccf860e12c41b8832e8b3316640474ccd8a8a0fda306c1d1014117062e0860c8cdf147463b464f8cde193c242405b80ee02e4050405989b613a2000c0590002016a18bc2fd00420c5a63bc4db0a0d049e0938c76999706dc1574cc9829e12ac0b54cc783a605a2662c2df08ba051a661c6590985170631f85c0998307340424c678b2617e430783208877324432a43f983aa05a21fbc3f708760fe22dfc04d18cd0c6e182831a8b23095c2df426f8c7e1642136c26d055209ba333c0b7195d16fe0a78cc08b3316fc33385989983128401a816a86570c1c1954cbf808e0cba088c2d90ae10436088800d021932f629f8c7899770af4225842899730ebc20e847c8b9b19942e645d18c0e174265bc49f098509860d581e284bf098412f82ae82f70b5c16d817a84cf0b541334cb58196042a659c577100919b61d683a51541196e2fc865a8c17130c32a866d0c160c82658c0cb01ad32be03b808481a7034c21e4cad844e32ae14582fa8bef0a9c30385f69953097433c85eb8cd617aa18ec3050639329e03b809e993300b464c4ca5801e1242651c4ab06430bfc1904ca182aa12dc2484c9f8a12162a2dcc0550b7219bc2c645d98cce176264ec4c102d2326e284865499330bfc19080550c1619b42c54c97801a004c04f46238cd6188a64ac2bb05d1324e321846c862b0bf418a4c918cda182a0b1c14d02c5323e01e806e991b06c41574c8b89260d442614c8988ba0b7c2b94c87874602ca214c42908d9151e22c85470ae1321609982c301be04f2641c46f08530bb41cbc6490c96180a1c8c39108520e5a640c3e70b0316142d7457f801216042bf44e189c20e22199c04b066531fe237856b18fb0bc432045a7842e0bd21f8c66b0b4d0cce18383f109720cca2bac2dd0ae931ee24a816298f30b642b74c778196043a63ac4c30cae31ce33785b898e30da4637c4b118d531b606682ae865b0c1c1964c6b860e0cba633c30718d516262da846f0b1219322d5cc670b5507de27581f698d712f41974c6982aa05ea633c6750c813196183833298c7055425e817a8bcb16242f246098cde1822315c6750c5518c632185c98ce21722317c64b0c6116162c2862e98c318c432585ec98bf135c1c14c5d8516135c2af4c5b8422081c3ce467384363162330c6610a35198e0d881f28cc319cc33a86608b0f161c3314c5985120bd2138c27118af0ab40fd4c5582ae05641574c53810e07ea2dec2b90b7931462c385a10165034e06981468bbb19c42ee4c4f86120c2c21e4c4d87860f9a2dec23b04b9142e2db85098cda16f2052c509090e142a051c0a300160292625c67d05d218162c48604989303ec09845d58cca17522e9c6750ba5311e065801c988b04cc10882bd05da04fc621c5fb188319d42d54c3f8cf616ce32585b285e319d433942ef85da19cc33a85fa85230bc414882ee88e704cc22582bd027911c6239842508e130f613c82b905dd) (ReplayFast.packedGroup 6 0x384619a84c2987f13c412a8c3f1ad1383e29f8dbc9c1b103c0914c4d88063132705c4511909382615c827905d5175e27885d69c0f15e45614e0589e202945d74295852a0b9a556c3a51559380e3008d7a83bf310404481df085e04fa627cc4f09212e8e11b8ba29baf375c33e4e0181fa0c9c1fb4dff89a614b26fec5691bf730fc09e4d178ad2345c09e41f79ad207dc6d04ded83660aba0efc1331882174c0ef85f084ab11446f641e184aa078267bc0f519ed37d66fa89cc98a331442d84df981462cb26fbc2c7027d210604d88409bab02241638dd49bb3310c17644d589aa087c6ec4df58112240a6f9c20504222732677cdbd0a7e33ba6f8c2ad16c9210604c801c81a7051c069810e8eb3210451e80e1117d16a62d486028aeb1d643ad849084a714f42ba41df83be094c09c4b6598aa2d941574def857a0ae445f4ded811204fa6f5c9bb011223ba6f4c7cf1909379e0a38149008602826f2cc4305cd33be22e82df1b7a051c0a4853d008633ba6f1c013021d37861de8c089bbf0ef45ed4ddd8422082c4ba4da79b7a369c6444ddb8a0212426ecc16d00da06926ebc60505d53756227813e9ba7037c09c4dd182ea067a6e0c0eb089e04f26dfc17904d1367e2a18490990f0b1c6434c7f8ac231fa6a0c5791b7d328e24f8ca28c970d34325460b8676182a663c2c91a81158e2238dc082f701340bd44d9840a367a190c02d0641017e04a805e8277113c09d41af8062331a09ac56309b101d609a807482a305440d7456988a215a2691c2c51a45079e02281e699c7008c67143ef896a0fba65ac03d19690dde1bb831a8c73013431c4dcf88820e842374569859615a2133c16d04cd348e2268d22822311540884dcd8566082c173425188a23104178813d04a215a26e5c57b089211b2640c0df08e5159e27e8c888863320409e425585e215ac2b3843104aa17c26e4c44f01c204f26e3c40708e137162368dc398fa15a26e0c3ff1899345616a8d149b7f0afc27882070cc136f622e82df0ae136ee1688d6a964f0f645934db985ba13f42b74db78a761242125c2a305720b9c12581de9b6b073c0b2417b897a319422d817b028d19460158650849b136c25a850282d709340b54db389260d4431a4db1851e067a097c06f025e067a63acc751b5f008c24b8162994b004465244a5894a340a6d6c0a900a9181e25586069b57136c25a851f0a0d36a629084b703d231da6d3c4b30a0d3696285816286430cf419045b9892e008c2dc816283d707ac0514da3805601526d0c451027d1f3e62182ea8c03173430043f38a7a0fca1bac37506351e9e3d38d9f0f12080c3e74d9f83fe081c3ca47a78f061e9c106879a9933129464c4d9d807218d26cdc4db194136660a98155033d365e01583f89b2b0af4175413b81c204ea6c9c5eb0bfd041e08181070039364627184909b1f111c2248a7681ef0b5c07b81429b1b116c07c81449b17116c07c81469b130b5c08281428997132c6c3c32506f530be09f81c58b5611b20e0c1c5052a0702612c4490896234a58ecc25163a0cf46174d858a3e016202fc05f043a031a23bc453082611da6c1c3c308060f3a6a9c0670466354a6c0c28f043a36026bdc2b303fe35ea6c0c16f033935fe16e8d7d8a7a07e622c857083eb07e415581f49af706ac0e14d7982da09b26bbc2d5043a35d60b68cf903e535ce07e81309ae319e42b44d6f883e34d26b6c2590bce176a144c2891ab519ce16786729ad70a3417b4d59859e35626b4c2cb08a215aa6b3c2d305ed0bd6167822105e935961d086609ac715242af41f7810e07da2ebc5d703c5358629f85708baf16cc2eb4d5f872610b42344d5d8b9a355a6adc23105f5356610d82f884470b3c11182f8886b091c2ed85e30be2186c21a83ce9aaf06ac10181c285370acc6a685fd05d20a7414d81c3048e35562ef85ca9a9b17242ee8d4c9aa70a3c26981a69aa3107c23c4d4f883e11f26a6c1c30546091a6a5c42b079d352600484849a8f0afc2b44d1d9a3a0f9a6a2c1cd1a59350e02581309a8313c42b5407f80fe00721c5c38b079534fe2f286289a7b14c406c826c9a77115423c4d398102035400e4d3785e215aa69ac3b508f934ce169845505ee153c2b84d31842e349220ac453082a11e2697c4f10cc134b614682fa9a570eec23e46618cc215aa140c2cd05020bda25cc4b9065534a6229841308f1349e1108d25859e0be2691c5350ad117ce2f9838c9a430a2411782fa9a3f08bc6554d1d8c5e19ea68dc3890879346614082fa9a2f0364298826a9a2b05b40f84d1380960cb213fc2cd04fe0bda643c089040204fc64385a10b6132d60928cb48c6f0dc431b4c478086311a688c0cd048533ce0238cf29a1f17c42ed82469a1b12842614c8b8942322a685c5f10b8e070a684c45b0291341e12182ae8c5b18b41f14d0586c20c6a681c0a919310fbe1f78c6482af055c1574d018042015a32dc43d019e0f1a1f5c65b00a90fa61f583e90879079e0f3805a998709bc6614cff892e058c67ec1bb195d0dce1b9831a99f70e4c2f9c6190be50fe625383f899c7125c18a4cbf896232fa670c4a7029d3326253802b0156077402a8c9f029d32fe1b485a686c70d8c18d4ca38a320d042604c9d807602dc03b860c99370fb432e466580461254260865718e6058c0dd86668c97)) (q (ReplayFast.packedGroup 6 0x10345404b2d8fc60e6c3ec4af7805a182a3eec441087e1f72376c6ed0f8d2b5656a884d080e29aa56ac40d07fe213a3b9c40d14e11dc62248dc48ea7054c3a947598e1202a40568afc8ea705540ce47198b5604f2384cb2d15ee2ea20e2c44b038a04f20b5c03502d51be60708b5a8ddb1e7c0ff878c8db308044cf46c79882321233ec62708dd19b6336887d040a1dc2336c1ff04161dca27fc44b057a0fbe23785ab027d0eae22582bd185d0c8e22383e2848b002c6f141f785e231040d8821905aa07da0f5c2bb08a215e42b0820d056206ac66386770cfa172421b86051c920914174414b83d6052a0f4c0fb02ee09b2068c0d1189e29941088ac283cb38f43ac409d9cea027424840d181a23a020dbc28502da33e468a40d1836e07a416e80d1064615bc0f282dd18aa0abc7358dda864707a40db82dd1afa2b5462780d1042a14c429d83231a222d92191c6c70db21c2437c87530dda0af407582b506450b6606b8265802602120f5c265055d07a656a80a7014637ac33640d1836e14fc14281eb1af232f46b080a715aa151c16c81e91cbe03440ac84ff01f60fbc65a81290abe135c18d83bf0756376c5e08bcb15fa0cf438c44ff8a0213fc652810a83d7029c56a81b71bd632f40f5866d814e19b2627c1b718970b4c7414bb98aae068a56ac1b7159b0b7c62a8c4e95330b7c7078d7d021d09961328a9895670ae4191466d877a19b4597409d994a005c04e4a9981a2090a511c28f0261240e06a884101ed23966258d228aeb03f401d813084cf073446c4255859209520fdc2d51a2d077e1588246836f2b140ef81b703f606dc56a81df04ce15d43adc5791cf515d613382e3014e28345218acd05621d6c6ee84e5063a2acc2ba84cf02e2288c4818bb9051e06940368a99078223925dcc23b1d0a392a511c1b105b621e668882ae8eb7283411d82b1057e37d2133c9fd056207f410a82670af20a442fe85dd048e0a6c11d893684cf085415f8a0d148625d4158823b1be637320fdce6d13f906de56a81df036e2ee20e0c24104cd06de17181b70af2029c73f41b785aa31540b682850eb621e40db81c109ca15d46cf84cf1af20694095855e83830b540b68285144639746f88cd503e506de559875b05aa31540b6828503fa08544ba84e909b606dc66581fb0482021c42089031b4216b42d885c90b42070405980b102b60e7c0278e2e97730a145dc4df585ce37ce71485fc95ab077c6f982e3014e0a8c7038bb291cb0e7c1868c1283bf077c7288a64886f06ac15a8582854f0de466941df9bfa077c5324267850a099a151c1cd046d077e6568d5905160a0471682fb03fa0a8c4bb8a0f15aa273c48282b50356355c0ef85c6854738b41538df5054626ec6fa8561014e13c427488e5195e136c1d28b33011210da742c5ad1c53177412345b38026035a151c2a3047622fc2d98992854f2834521823b054d389622f843c9beb249c4568e85130510de444843711ed23964ad8e8511c910de15a81ab088610da153c56112ea27346fa8a0d12060ad40d58e291b4204cc1534dfd84362992511c285099e09f60ba8e5c84370b4471282f904fa344410d8227144509a616a816d059611441338dfd04d13a160d585b29d070a2c17b4e81814e0ef43368ba89c7b38f44354e7f877a19b45ed4e7d84ea379273dc21117650c8e13a83229cf30a3c26981a49cef0ef45974e75802a003c04e4e73802600340504e7184ee0972737c22719ad39b613a8a349c830b2c7204663842a05b416a86629baf0afc6eb4cd199a20672281c48b091e140a735c01b048516ce10485b29cd3106c2a2855e90f321e45064e678142052a62cc2d118b139960718ca89cc709041354e6185720afc5224e5f850a09a272ec165033d29e627581fa90f329e413d88789cb717240e14e598462335a2d9c2c70b65395e2bc8bb29c5b38b44c982c5139d39560b682709ca7135c0d24e4f9c9e3452728c2311955393e156826699530b1429a8ca91a45364e12082ae9a2f31041788d17055a07da191c3231b260b9a726c2b905d507de16581f69b830b0c6e045df8bbe16ba5dcc0a717712bde0558af69c9721e47058ad497730ef43368bb89c930acc0df4ddb89fe376a723c2b30385391600580849c871144165813c84a30b2c1284da1859636821d5cac307562a2a720c2eb1886382a336c66d158538fe15c82e69bbb37744a2820f14f138f607180df11f938ee275808703e9375e6eb856a9c7305c40fa4105820a040400e4e039c0638da627cc4f09b6322271bc2b305d938d62d783f10241345e22882cb18820bc468b4d6185b23582719c2d704d138862268abc8baf113c2018e208b6702242eb8254854f16cc153440f881e0c34718c3cb08660e32511ca23055d10de0e18d0b0b9e10dc2fc839283c30b242e981e09c5f068c26b8a989c5b0b041648a4483bf31040ef8255148938ae0b3819c9c530b1c16489049c4f07345d944318786113c2184c4f9b7a322422e84b3189d389616882f69bfb14c406c8dfc9c4713242af4e21878610c270fc4bb0abd37ee16584511bf635a25decba1049e2ef270ec41b07ed2c5e19d8b1698470c346114e1b828e010c0a44baf85e2348a5cccb99165a07745d74e19878e10f270bc44f0596348c0758dfa987f0b1c61f4e1589ae068a709c6210b49) (q (ReplayFast.packedGroup 6 0x11542b6409d8e021f44041809d0d1903162bb8e7a813b0bdc39d8d2f018a123424483f316aa02741de8307165d34be13387d096df08241648d2e8d7f15dc5b74307860e1afa606c449198d2dbe1648e7a83bb2e7c5f481dd16692d6e1d9873096ab34c43e84b2388922d6a54cc2311a311f5e11a88d88fa3123406284e88e830b2c6e4473585a615ba398c4d10a591c861a08359161d0bde17b855b05f612346ad822709d11be620f82f68de7019c73c46eb8af63292372cde51b891b861628c7e8dab025c74e46b7857a3882352cc51027d15566e28c431b2910161428d7887e71d041d6868c80232dbc21081090022118439083b717b61c042be8740860b0c146068bc882130b4c6b5401b8fae0e843e8401786922c42008c01107e6006c00b873480373a8436a4017888e004475086eb0d7e0af400b84050d1a1cc41d4843f08d6190462086b71b8213f465e86f2802f2dbc210871280233a8437586e10df21afc37080170022027c084801b02161a943468a991646022437284fd1b7232f42aa86f304f22d5237cc1091d421b8400d801102161afc3528735080e1be2750ce9f1a110fce20d83f29d3f139c733c1651aa5343e30c86469a13006c06b4cd7880e16ac6e24a998e6a03843524397872e0baa38ec2df1af91bbe11a82f88dd71bac11887008dd732ac38046e18036004400b845d0ace0b7c54c8e668dab005c68445ab8b5611aa35bc13f060f022437240c589ce005c1118085046a0be417d88d919ae0adc16682730ab6031418386d50dc21c7437786eb0d6e0ad40d58561047604cc6874307860e0c141d98e9e9d37020c2744d0988ba34220cfc285033d0c2e2738084821335f416f830700360044185854708b214f408483fa9c7b0c345e04de788423a6a6c5c4d70701358e19e8b008aa315440d14d098ace0b7c6f34c0d860e2f4c606833b17cd2ede06c853107ed2dbe0628e9b0e252d6e1d1846e8697013c1c042f78696135c5ad874116b634ec17b8ea316b62dbc17b87010d1a08442468b9d976607342744b6f860e0c141a583b106f52d6e062847d075e1c4a17bc47905161154229848905ee0b346b1465f96ae2d6a285cb6f18050d2e38980c5860a142c32f8339068a2f141a5833500223a845ce806f018a362c5db82fa973b362c7508b9d033234b25cec3050a162e7432f4b9385a2342232fcb930e02197c750834b176e066419a80111c7a34b40374d8b97261c0232fceab0a160d441838bce8697142c183865f06720d2c5e5465f860e3aa42858305067e2f022cec65f0b3a023a5dbc19b1d412eae5da82e517492e4e2858ea1060e2e4c0cd8bab0672362a5d5c307060a2f141a28bbe97272e4c285830717a60c1419c8bc89727142c750830717262edc182833917692e4e1728b9317560c1c7558d8b86a22f3a5d5c305173b0ce41a28bc497270c140cc8b9306722e925c9c307174d142e1828bc31d5a142c19b8bd496630b6c6c5450b9d5a0c145c9850b0a4e2cc45ee4b93866a2e4c5ee830516623ab25c9c5271d5d142e7568ea1060a142c5e18b930676064c5ee450b9d4203145d58ead060a142c598c33b1785142e750848d09d202f40dd8ead060a2f745e18b310316142c5ce4eaf9a560f02756c30717993aae1838ea9860a2efa614cc29068e0d6c1a98c1e9d4b0ce41a28b1487e711641f94ea1860a3a847528339068e2be2753c35116353a961838afb1d420c141838353177d3a8e3a087470af21c02750c307060a2f0c5e6833d15fd1d6622582c30eb13a7e268837a9d3b0b6c0a44c0d860e2f4c60683390aae2f8258bc355162d0fce183830b07e53a6e183830509ae01b41c04e998c320e32390c72107421d02606c30517912dbe60683e116dd3a5e24384e89d2b009c055835900a93a4e0148e9282d31424648816919cd3a4e00f811700ad3a4622b84789d1f2cc45978467166d2d5e7478b5707ba2f42747c3db07b22d7a746c3a114fd0e9e1cd83a71545336e25080af0a32336a745c1d10ca13a260ea86509d0f1954648849f06413a1654784f11519368e01481171a01336e2608cdb1b453a0e05c8cae9a030d54680443b88763a0a689c3ed1a25326e1b78c9a8a1712ac0d7850b1b5d351e2bd8d469d07124c19d8cb69d0315ec6e583971c9939fe11682f89cf713c463f4e6d857a112c6414e6b88ae0b440a34e6581be321413b8e349cbf02f41dd4e4b866a0c6a01dc03b00dd392600f80548cfb19f46a34c7d8af628423f0c44b0aee11bc63e85688faf39243eb839b0fc139261d483a3150534de2248d368fa30e9c1d687d09c7b031417d4e2f887e111c6c18ce908d538b606f82c3038938a611d8e649c43083471b4dfd841a0ba26fbc2dd0add1356258832a85070a0c26a4df588923882633c03918cd33fe0118cfe9a9b0ad46a64df39be6293420688469be71044205884c9a2f112468b846c9bd70afc15d82b91329378e224844b088e24026eec44908961e026e2c2bd1b91370e0448df699970b841574aeb8c8611ba198c04b06611d6638c846e8e131c243ac8aeb015e2cba589cc2916252c7e2248c8296272c4c6658b1e8cfb19f433d4d379b8611ba68bcd370c8133e623883970521329615f8c7e98533294614833d1865332e19d8b18994b0d241aa8c1c989f110421f8a56985f110421f89b09503) (ReplayFast.packedGroup 6 0xcbc01981bc865f2f941a081bd97b22f940b4833506760c6c5e34169895600e40de8b03003e0c5c28486070ca22cd40e880bb00ee02840218b5f02d2319c02b4317803e12542c585b70caa01540b1820f098106f624a86750337142464e8653166900ce0198b3503362f9424a8ca3193a19520cdc033166a327405b85b719fe0ddc5e3403d865e00f40a6cbd103362d7c2638bba819302bc0ca4075803e053459a807715c62b940aa8045003a3a0c06480cf063a2d7c5e3802905fa0d3c24b80550b7232642c681bd17a218242bf831719c60e1c03a8c6f19be110c1b683f517be11141e48438832b2a0c64f8d968307143c24e8155015e0d641f580290dc505f60c6817d039e2ec45cf86671cf62cd20b5c493032a060c5dd8b9f02d61ba60658b5e8dcf0464371ce8316bd1b5e5dd8bb117da0bec1728a508cff01ec18441f185aa06c40f881771b2601fa2aac1ff0cfd100e1588554874f100c1d346cd868e3a92364c34d162d1aee13b8e288d67112c64346958aee3032349c45b1d511a2662a8e8485570aac6f3429386d633d2069ce1b01a507862b081e084970a4c12541eb826607aa33fc2bb1c0516461588ab2846308c417c4505850e39a2247c2bd16a90e5e1cb846c83ab2ef46ca410f9b42075c6b44035806a0fe45f4859117c502ce15e8e7d1b8102c600a848f1d35027e1ce8e3c802b1a2400a80a7013e02c462a80b30616043c16f8694821f029c059809f002a0c2c3498c550162043c16e8d990d65043e05980b1013e075434a40b3821e02ca179c2750476077a087c09f0e6e315415b8155021e07f4102821105e61b9c16e82db1b321ca43af86c9088213fc71d8c7e85e707f4273867e821f043c0eac0a717dd043e62a809f021e0acc71386d6821f0adc176810f0e7a1aec1d68e6d087e1cb2087c5fb05e20b6c16f86e30e8502ce37e80b1814e005418580a7016207f469687308163027c62a8b6f059e02c437382d30dd215dc2478b9c8163027c0878c5516de029c1678e75091e122c169850502aa054c36686e1011216c45958b330b4207540588b990166013c179839917723a3a366c48f09160b3c16985050d9a1b24278857717d52dbe05386928e1b11245b7470b88821b7e15886f88d671acc2be86c90dce081462846b38dbe1acc385820918a11a56068870d0d2a1c2a386c57d0aee1c3258fc2bf0af62c7a719c3c71a3537c628f852b03e903161d680c49b330e8c1d6872898a31b840448c509adf0ffc0e246e38dc61cf4606873699530ed466c4bbd8bf6310417886da8ea72ef45f6467f99523b0c14787531b32134c33f8bb299a307fc17346db9b4238ec6b446d3889215aa34ac57b0ebd1a0e2068df08cff1a0c36d867f041a1a52341c6830e16083c369473185161cc2654c0191a5a035a370c44b1b85056627586e0821f0b4462a410b8af232a2007c155001e00640ac810b1c66043a36dc20b04221b6a3a9c0670ea51cc60aa800f02a633446cc4699875e1cc2340c5351ce1027e04f841f1d85140e22780e10ae5027e7618e911a7611e423e84450732027c24780831ade13a204fc155001e00545f7809f010a140c0e681f51a5a1bf476286950d3235043404ec582aa140c0fa86e3040a2e62706c0511c192fbe00a830a8b83134c6cc44c58b8213145f74ec38032035a760c44b08a22b1270ac06d1c2939c611d8e7099bf12c466f4ebf90da0eb43b44ebd90da0e8442e4ebb875a23c2587cea5161d06de2a281b68f9f1f3c09e4dd9857a08146ec8dc28c7b0b6c31e4eb988820e8c7364eb781c2101c0e24eb585b6025c0a145018a7614046fb401185b60042207c443081d32560ff8c949d67107c69d4eb188a611e2757c38b0b893ab6203846c9d57111c6f84ea9878a040c1fa4ea38af6123274ecd831d3a3722750c57b1d4133a61ff83c308d6167667483ce89ef167427b401188ae18f400881469c6b14fc2744573857a38d409e457188aa15c425985729d430afc3b845d781c2175a74ec6230b5d369600f802b1b4a339a746c45501491a4e068869280c7018c00e4e8588ae18f40a38e8380ee004229fc4e5092112ce25984db0921044629f81109cf700c41fc4dad804e36b2724c0470659390626d84b5092102ae5ec8b3501562c0a6f8c43f08d91c66225871908d5311e05d8cae8713137403d83888023004462341058022041267bc01119ed240e00889029bb700446ed4841802221025b2c01116c9379e0088df09b6f00446db4d9b8022366a69cc0111a71367e0088d9e820f00440834d918022364203fc01100fd32860088ca089230044248401d802200726a4c1cd1d0531ae63584870711351e22c853d0ad934be11281f48a2b145423f40cb8196049406b4d098c0a33e613a8e4c976f09e47204a8380563922428c4370bf91cee74289a68e270304037403d807a0494037455584f6155237cc211075a320a31fc0110c7d027656a809c874f0e9c7468a8288070e6c7468a8c813b29b4539840310a1004637c873b1a1200446848de7013a1c4a3a3c3e117990c160a684970046352204ec6f90e7602743a3857b06092d561058e368fa3188c30b46f98df23422380c3ad042233e236ac3ad08e11236158848c8d1b31041788473176e351a246c27b05d512262a2840487e70eac65d81d71a2d0c1e22d86d485ef)))) (q (q (ReplayFast.packedGroup 6 0x33745f484b709b602a4286803903de141a01cc03317ca00e45ef8035015214645ec836717a2127c18e8bc7006e2c0c0108d03166902a6019847f17c901d602a8029805231941f68b5e807300cc5f2831d178e33745f48033063a00dc01a83fd07060e040118b9f096e0134632851f1b5609340f681f880470c745e3803317ca124c686803716060c745e3802100662f942498cdb17b200d401c8bd106ce2f7c0118b9502a600ac32a86590a1209bc3298d010dce2cd201bc03500662f9418e8bc700ea2e7c0548bd906f22f7c64580a917b200cc5f28075173e128401b40a9817a2ec403a8b9f00462e540198be5063a2f1c3258b35039e199a03ac03317ca01d424e8d9b17d101d605e8bb1063a2f1c0198be5092601d4287851917d22f641498037019101d618e8bc700662f9424984c10cae31cc01a8db5172a01b46d781bb01ae01ac13240378caa324401a837906d62f7c5e88c7b0dd100d601a80cb17a20c745e38037160600840198be509261964137807517b23a5459a8cf317d235245d88cdb03062e7a03ac14d1762030c1dd80371606032c5e8803317ca0c745e3814d1762196413780a9007a340403a86550a1214942df816280eb011c2d3807709160cb463586e700e9053632c826f0caa14240658bd1063a2f1c01b8b03004200cc5f28dad166a33cc2d38be9097a3a245cf40cb863a2f1c01b8b0300662bdc5f240a997760c745e38037160600cc5f280350cb23a1c5e8826f1b462d7c689855e806b0c745e3803317ca124c65b84c317a200cc5f284a1006900f6015803c808700cc0218be4806f02a45e880cb16be00dc097c03317ca0c743058bc6815300d40978b95063a2f1c0198be5031a2ec40548b350926194c28486551a1902a60198be5063a2f1c249812f172a06345d880a917a236745f4814d17b2147c72f414d80662f9418e8bc70926328c0cd8654815304bc5ca818d176202a40a68b3481530c745e3803317ca124c325803117b218d4054414d825e2e540c68bb100662f9418e8bc719e62fa466e86550a1205f2097c023176202f618e8bc7006605ac5f2407587d22f7a01cc31d178e00cc5f2843b00662f9401c8ce4806700cc5818075025e2e7a019c033177602f40c88b94817b01d45cf80331776008c0cb8bb0806700cc6da8b94806701d45cf802b063a2f1c05e814d0b1a162c6398c911b5e06ec0ad8bd902d232fc01941698376142403a8d8502c72e7c5f481dd19c1056e18e8bc700ea2e7c0118bb1004233546a48be919922cd20a6c075173e00ac18e8bc7017a0084749805716be045465840bd863a02f45e34075863a2f1c0c58b0300ea02f61a9816880eb0c745e3817f172a062c581802103122eec0c28bb102aa01d45e880bd0b1a31cc6d7815b0376053466a8c9917d102f618e8bc7004202f20adc31d178e05fc5ca81851762062c581807517a200846d781bb19aa311c5f484a5166901d618e8bc703122eec0c28bb102fe2e540ad858d0b1e31cc2ec8daf037633545f68be90a220b9403a83690a4e1b5a03ac185176205fc5ca818b16062f640a6807503ae084a0adc31d178e062c581802103122eec0c28bb102fe2e540aa80bd9b5a3a4c05e414d97b22c0c0578185176101d618e8bc70042125c0b181bb19aa2fa459a818519fe2ec40538074825f06640c98bb100462e52064ccb717a102f65af8e83166902de6d48be8815b09bc32c851517d9010e250803d83022e7a01ac5bf173d00ce2708bd08047010c581803317a2008c5e383650635008e0218b03015a2cd401a8bd9017a008a01ac0ad166a010c581803317a200d45f48cf3066a0dc45f284a10a32199201ac0ad166a010c581803317a2129c2898035016e19945f28371007900d60198bd100862c0c0208335069a31bc5f24023815a2cd40118043160600cc5e88cbf05262f945f48cfd0b7a16dc63985090cae00d466e8b5f06a2326c5ef40ad80662f440218b03008207f40ad81670062032405380ad17b20dac1498be918e22f940978db317bd03260218b0300662f4402080c917b2192c6678be48193010c58181d3010e00cc5e881fd02ce0dac14980c103ea1e743cf830d0f4502a61498be8808700cc5e8801f029a2f1c0ca8be501520d3c5ec8cbf00862cd2054c19517ca05345e3801f005600cc5e88043166a32fc5ec80af019216e45f481bb19a9010e0548042832b05345e38497003e00ac0198bd106aa065431a8cdb03a22fa46d58bd8829b007c015803317a205345f28495094206741fc865317d22cd4679833506be336c5ec419d8a12392c18b414d80660d8c5e8404383a600cc5e880431b5e06ec0ca814d17c9065601584a106aa19442848316829b013c0fe815b02ce33545f48195033a0d4c2ae8bde8087074c01585b70b76142413783f9029e36b45f4849b066a0d4c5ef867f07d20caa019c15b0066010c0a68b03068e2f7c2ae81fd1c5505360218033029a2f1c19c81698aae2f7a0a6c3770065010e019804316060c7c065814c808705a40218bd882d300cc25580390c1e02bc5f48a83095a162c284814f03a219ba021c01f00660dcc5e384970086162c2db8dad02c62cd40dd8c46808712ac01c850907f2053c0d78be903a22cd429180a5017601dc051860d00863312019cbe5092a0cbc0198b03003e336c0b48bd88067) (ReplayFast.packedGroup 6 0x1712048c0930121086607b81ed0123024400e421385b6016c0a141f9841600a20dec2fd06060c0421f81bc83e710fc1e68621192507c614381ef82da008a09ec13d0d4507b60498d8883cf0c0c180813316cd073e223830305fe0c8c0e78585053e35c20e9c303060211b40e9864105320a5c2e2413d827a1cba0e9c30306020e5c14f82a116cd0676125825c832b0eb439f413d831204f40ce83d700a20bf417f8adf15b6065456b419d887e0bf418181d3033907561c7861519e106162bd82ea827b04f40c241c185a208c20cac361084506260288738830b1d1456686bc827b014418183010266113c07081850c6616142da813d054217d421f84430e4d01460c487451a6601420c4c1dd032a11342b081d50e5e062417e830306020c6c0f3840103821c3a0f3c051089a1cbc17e830305fe0c041e5861f0c4a18ac0e9861907ca04cc1c680d91cd61ae20eec72f08861c7a0eac39903ba11ec22b847d07fa1cbc22184251a520bf40c0861f0c561c9435c818503a907761cc8cd90e8a0e640ca847b08ae111423e83fd00a21cbc17e830305fe0a041e6861f0c56074c1f181330a6a1ac20eacd4f0d41074e18183010ac211342e241cf86060bfc0e741959a521cca0c9c38f0fa20f32028c6ff00a21c7a0c8c3dd0ad101460c880511a75004604080108323064422b805108f106463a281910e5e15841808303032604cc22184510b8a184c02882fd08fa0e641c6419383121ad42008d290d85064639786bd08861d142b082fd06060c040998451037901461fe8051082606443ab81970d9e06540c941cf82d618b20c8c191007a153427c82f68323115420983fd03221d546b0841f0d5606543658c8901a70b7c66280d3048a0c220cdc4f90079065e22b841f01ae0e240a6405180a2062417e831b179101460cb805103a606ec20f819103361a5c36580cb08ae035c00a814c8337107c16c841f03120bf4016869b0d5e09ec18d81ce80a3065c209841f07fa066c02881d38322062417e81d30dba073418d855b1755074e20f82fd09ce1a74368827b063a073e2ad8bb4833706241cc839f03161ad2028c20b0ac2062417e83030602074c0288715039e1c5a028c0510335074e2b082fd06060c0435386a9039f110c226831d03832b5c67d419b85fa0bfc05a835d0c22167a0cbc56108a207041fe81970335070609983fd05fa0c0c1808443037b17140cec61f0795066e20f86a6832f065420987488323064417e830306021cbc221838d0c2e188c1e94195889e06142c08dc48327107c356419183120e7438840ab85ba02aa0c4c189083a3a420c6c41d1a7506260c486bc8317115c23d40bd843202f20c4c189083a34ec3a241898e3e107423e818907621a2a0c4c41d03120ebc23e4189814e0624228856102660bf418183010e5e110c2f941898e3e1cfc1d2868a830b0c0c17f80e107c9060e1cc847c83030f4421383d482ff26f404488f082fb095c6d2417b85aa05b40f981d5055a09cc134410f98820bc4087416b86020c0c2ca416985aa35d20b1c0d50151056e10a8d1482ab0acc6fe41538892112c47d414d819e10f2097c441164504b62068bd4820f0acc58f41058552315a065c0831d2d032604b81f4818b107c748401589ba00d2007c015001d02f600a81f0816f00547414063802a018a059c0151c8102c600a84b2815f005429f40ad802a38d2008c015002102ae00a85708153005431f409b802a041204cc01519ed01fe00a890280eb00546ed405b802a210202bc0151b6d011600a8d9e80870054083403d802a364201cc01500fd00de00a8d38806b0054248401d802a0072019c837101207fc40d401988820ac458f40158162005400c85c1051e035a016c457076a11ea00ac015046602c2015cc85188630f2014c2b10165009e16480c480470bc46208451027a34f42b4402189b614b2007c09b0132007408281c08003000418e8bc700662f941a88bdf06aa2c0c0968001066a0c745e3803317ca0d345ec833b17a20d5458180410e2500060198be500462f640568033063a00dc01a802307060dfc5ec8bc7160600845f28e95166a011c000802b173e12f40144001806600d418e803700460dfc1c18b0300022eec5e38be51b462d7c1f6802117b23a5459a8057022a003c7414001863a00dc011800117622f1c5818021007a009c32c826f00aa3524055402780660c740008bb100862f1c45a8be4804700dc581802317a200b4097402380022ec40198be50046128424e80b7173d008e18e8bc700662f942498ced00462cd40238001176200dc581803317ca079c02d8e8b173d008e01a836717be00cc5f2831d178e124c6618037160600cc5f2831d178e009c6808115023232c45af400180462e7c01b8b03063a2f1c01080390cb209bc6d68b35008a00d4019800117b20dfc1c180af097a01d2000c023173e00dc581831d178e008401c865904de36b459a804500662f9432a8c9102aa00d400083b30a3e2fa424e832117a2329c741817a8003008c5cf803716060c745e38021007219641378dad166a01140198be50caa32440aa803501522fa424e832117a20d9c5ef8001014e0ef403b8ca700220282000c039063a2f1c01b8b03004219641378dad166a008c5cf81550dce0002054c4b703de31da01cc023173e00cc5f2831d178e)) (q (ReplayFast.packedGroup 6 0x107c7138d2b1c8a3a5c0368c651b15077e1d2829304222b042bc88ed13f61144158827b091a0a543308c450f9e17ec2fe82d509d6021c06c82f10bba15a40ef8531047209c40bc8b6483972a7c3f2801901da090c051831d14c608441d281cb03ce15e456041e784223acc0cec869049a090c22a811103ce067415882e70bf617f462085dd048a0bcc45e419d83ce2604455819d13ad079e13c827b13ad072e59f8b3d169a08dc1dd81bb015e072c19a84cd09362ce45a9849718e9078e16d8688833b0aec06f819d027216c462085310baa17ec0f1856c8033006455e4107843e05c46d840b389fa138c1ae401980320c243f284e314c615ec08381e701662b020f3c1e709ce065c121824d11da112c35242978882102c186846b1a1e0e42083cacd15810066531832f062e1f9417e81e7052e041c00c432f8612139c3f2832f007a121c27d8ac106bb015c6fb432f83ce065c191cbdb0a562eca190c40d085100664ac801912490c5e273830986122af2135c2d5050e07a413542a9855229d42bb8a7684d709ac120801c832b0654480430986120bfc53143098fca2d8c6ef430586060b7474b807516ca32f468843038a0202ba180c2b3075a11041818dcf085a0e4c30e86050ba20c02181c2b30c8619342e486050603070c14e8e2085ff15f455f42fd88822a7a177c579056237d407342e58482035a156c44901cd0aa62be857b15a50a9632682b11a1109be25d8548832f065c137406182de018473c426f922208144a1409981aa084c04080988013002413742a1889623b2121c24311d90a7e1d68aac8533067409c85310b62310417b85d50bf6078e27581e2833b0af413c80df027216c42d78c410baa17ac2fd819c852f082c4b1429591da00ac5194293857e0af4480419b857a066a0c6c18d0775000e001830484df000c24242698006193a004c00300110976001857e849b0af415d8898848b090c4dc8a33058e374a121c089137108b61138d1883c70a540f141f38416041a0f3c3a3153d052e6f6814b1ce6090a0eec40d08e1074e13c8de883370ae445e419784161b620cac899004e23fa0c4c641025d05ae29d82f682a307d434c8e48823f34b42958d4e81db065c74840e7857e081c1778cc6816f081c15d8c828167015c6dc407388a2158415e8133056208ec6eb8d950f9e13b42fd80e7188217c46d08073011e166c0a8409b845a3462049c39908d502460cd8cbc80a306d404d40079a7e0bca001c0510e72000c0038003016e077400181890892024418d82fd15ae047a048c189012602cc0768325007a0654224856106060c04192803d0e7e15dc23780910c8102ce6c680d500ee007419380ec8127000c0498007800e1a8a049c00307fa05ac0e980b30126058c146805d1a8603b20e9c16b0006074c3478685081635ac14686871b6a0b3416780ed18c638520e9c00307fa06f60b1805d01fa288a0b5c189000615ec07680b708921584345824505fa058c18e832706522b5c01e816b074e2baa0c4c745000603b405b80ad9a8e12d4056411f863a0bf4181830115b22f2423284670b8a33ec30f811f0e4502b66a3803d09b602b208fc2fd060610fc1e940ed85fa0bfc18e8bbe816f1ccc1ff872e81671a441ff868e81271c141ff87028123171409986bc80ab363406a8090800f1034397400588b6024412681448007024c39980b30312000c05b80050d8211242b082fd060610fc35783cb037a07cc3148297054a15dc2f282470d9609cc6ad4005800a04cc2248561037a1c8a002c1330892158417e8303060211042e286130729000e12e80b30312024c37f857b08920bf41808003000a110423486430c2a0e32002c1f30e45000e38f844107460e6c35184490ac215ec0f38483000e0014001848108da3a840e9864504f20fc429c86690b26168c02a80ed023d0976049826904ba02cc0c4857704de11242b082fd05261c0c0de841b063a2b9a149c09304d2097405981890aee09bc05985610312112420d857705fa0c741498ae7037a1d32149c28d049d09be38282890ea90976059825d031109a605981890af60976224872f03e70bf418181f2849f00f420d85411c4502de22d8b9305a202dc0a3424d80fa010a125c2d30ddd02ce04980b2846308b446c40b384621cac1188725063a02ca118c05105fa0c0c1808231063a077412680b30ea21d241258754849b077402882fd06060c043ae874f0ec2092e1e583a11d321892059c48305fa001424082ff0a7a351c0598d9b184230745fa85370ab619a460885c3049e339a118c05105fa0c0c180803d063a077412583cb0c4a18641c682310ea207543ae424b8e9207543a7423187320e6c39981d50e36105c26541d589f2351a0e7c57d0da9024e0c4871f01261a2c22382fd06020e8c22081d4827b03c407d80a8812704f4049807d01aa0774118824b0d822b34048821901321d3c33586f50ac21c0c29a857b039d092e17e830305fe0f3430f862b06461af406a8acd04321d1429a86f08463035402882fd06060bfc3a586c5079a2b3410c861f0eba1bdc315844d0a6a0f8a049c0930462091621f84410e4508c611886130c3e0bf41818301079a0e543914231889e04cc18183010b8a0bf417f8ad915ba34145704093889e04cc02882fd06060c043a58727063a110c1e6861f15b2) (q (ReplayFast.packedGroup 6 0xf2e49f8201041e268a1e4c4f114cd0f1610884d9041624521b9c44106e50ebe19284cd075d0ee62d283f10c4219146a5846a875f150425f43a78fea0e843f142fb82fe15dc113c8f3011226fa021c043044e0bea1bdc31d06f50bee17d828b00850e5622585ab0dc1089e113804282a7054c237864118821b8447d86bf11f1010e273804286f3075401e4151857a08141bc4043808605441c8c7c9071b15f43f44151808605441978461077a0e341c7ca670aee29a21c6c71d1afe0db20a8c0430af615f456380430afa11841de832f0e3a35fc0bf815086f33794370437788c2377a1b9c3a10d7d0dc6537840d10a50db60518257165d0d9e50c8a15061a284a12bc25711910d963dd839b0f790d8e15f82b911850d8615f82bb137d0d7e15c8a38855b2aec4db82ad15710d261d6870c84d70e8c4f642578112266a0e4c4490cf905161d1819481f303e40a2833b1ac505165e7835515f503e65df8bc506922be2079c7e907421f6a05bc2b1016d010e07980f9008503ce65880f30086116429e8547028a2d8400083f507f6105c2df8ba104ae1efa0bec44b07dd03ce1358251008614f41358e1d06be011c02080f30b7e11840dd83b900021c240cb831b03922d645cd8afd17822e44254849702f903ce20d80430a7a3804079835f883614f422c83f5078a0332135c26b0086116429e8cb1028a0fd2135c41708c2065c1dc8bda84a303f4079c0f3019901de18e838080e7112c46f404380861fac273804308921f6c128804306be139c135807704fe0afc22481bb0c820bc42b5836103a201ca135c04304d60d7a03bc27f00ee09ae27384490fb60d8c301862704a3373c3f4407380e603fc040826a80e709443bd87b30f7e09d40394251946e1dfc12887b486c70afc3d98ea30ed10d863f484f10f4109461588185857e190432682510c0a06121afc0430f910d7615f8ea2865f0eb41d18aa2802f2c74364801718350c26149884504ea20d217ec3a907462a1214fc4cd00690a56208840d15290a4e13c827b13b9065e1d483a314fd004e00983c51a3505261588cf8825b03f414f40cd8102007204fc4411549010e021809f025a29a415e844b09ce035c066819705261a0c184814885270af422586410c9a310430286e1190a12344ee8295130d065e43288350e1621ea0a4c68308de0e8c555412d825a027c02184e70896035c0668149087e1104554885f042230fc01589b1052a289a0a4c0d7019a139c165844b0292065c14986410c9a31043028e0b1d4627544bf829585aa3232149c12f0d062a720cbcc3f1bb2062615889fe829320bc36f886c828b0f1406b412d813e010c62782fd0c8231046d0808709ce1184121812d082e334c1e081cd0e1104b623083bd033a2984096884a82071034530409f88c2106c081809f039a139c18e80d5010200740a2829507822f545d48211159e102c54d414787462a9204fc10308c2297c53884e7063a29f406a8081028a294c1e0809e828b007420d82928207106c0218103039a139c18e80d50102007414a8145087e11041978aa8828b112c230846f09fe1904043868d00820ef438441038086313c0e684e7063a03540408103003a0a5407e82cb089611bc63f864109d631041788da10ad2021c2988e1d009a07d44cd4103889630fc6e18a5d18820622021c197008623cc081814504220eb40cb804308920c9c35f8b1f194a11bc15884eb0c9a18143fd8c3d111e198c4504145832e010c27388f08207065c02188c88143103455d404388b6040c0408043028a090c050410388b60b6c0a481470206016a17ec449025e11b452b840d109106761d18a54832f0bf40cb819d11a60cbe1088e26833b065c19383ad0a1a11240ce82bf0df20ac44534327887e1104470419d88360674465431788323802184c44115550bf60cb831705fa0c2419383a308822c8c3268605065e0afc63f84eb0562061413a8663066b139c51b431785fa0c241d18441062e08141938b1f05620cbe27388ae864f139c483431789ce2272184c4e711cd0bf627388d08527380413fc541015d067618e80d50102007413f8e010526018c193819c84ff231c23088c5078209fa129c4fd04a50a7e079801c852b0e6400d841900c60c9c1be4293883200740318d7284ff102c611419d8aa60e0207cc0d50102007407e80ad8a7a02b470e40778836363407c8e1d0d26011c03b419788363634147857501aa01de03b801c832b112c2c486e082a3028c597407b80320a4c06a81511a5a04241e38195061614ac03d8d4f1c49065614980191a5a0734084827f1d2e15240ca8d4f083e31741dd41958fca054400c8293021235ac16780d1032a34b40e681fd051a09fc72281971d2e31442a48c69033a1d4c4c84195832a10fc47a429381ae0994656801884e313ec296424587123892121c00d01ad08e656485771595079e43b840d1595072e43a840d1591055e00980cd02ad06764e485771395065e14f8b6315a1054610d801994c600640e584e70fca00f4264819d03fa065c27d81711cba05442a784be833b0c7401e84c901da139c3f2819d03ce107c23e8cb91c8a14ac1968bad174e2e9419d8a8883cf21a4149896313f609ec6e681df9a9a17f20ceceb3015606720e5cabf153e298c00c80ed039602ac18e87e50422077c560857910d2) (ReplayFast.packedGroup 6 0x94c2258441000608742368dcf082201ac546421d843a000c3208c41091211ca10ec2530896120c24f80030906151c2a2840514d101ae142821d02da01ac72944058c8231042028e4284a7112c24184410006089412982bd007a13ec264852d073211bc27f86410c9a021c62086051a5e3214246817913a9101606c840484a7094c112844b088200f427d84c916b614b46f983991c5a11b4320864318820bc430a8621094e1b6c0bc8a19081e284a253ca71081e294a252c4a50af615f448344a591a215dc46943718af615f4563408d86e20e842bb808c86e311041b880a108d5122606c848889431a0c475449f9b9e299a24ec4170927373c478449189062322245cc41190a285a242c44b08b1120e6938002890319046208c85146d11fe1d088f088e30e8423285cf1aad119e2068a9c88cb110431385f91abd118e1d08ac688b720344978957123e11662068e6488730e6c1d187d2884b0e6c1d1878a845708ac68c4417889223ca1fcc8050822237214ac29510b6102c43943ed90f61034567400380060f5668f83d087972654716889e878b0e841d1876c86c71044540419d833a1f22113c2270fd50bf617e8b2c839315ec0e443618afa1c02073c57901cd09262238248865f0f2c05383c481e70cbc079434b81660c12030c21f00c10d261ff8eaa862315dc1a44189858a0622187c2bd06c50ab6021807a82b706c40ad4249887e33a20eec2bd0f9d07662038e2e8313038c3404147889e335a081c2bb057e0af444f40db85760af444e408b85760afc3d4400381b6000c045810308c6119c2bd885d154a1c742a388df144a39944f641038206036e00180db01160e6c42b814708c6119c2bd8a8f0e3a151c46b8a211cca27aa0a3c08b00060e6c06d89a70576215c2208a87081a0f8c46b844b08da1934302848d13d5036e06d83e30116000c0a3846308ce15ec2be885d03122a920a3c0db02070f8c04589af10ba237c15d844b153a27b4206843f0205036e00183a107c6022c20b80db08c6119c2bd8147031223cc5638a0104f639942b98a3901b23334192803c8313151c1bc88f1146e09e406f8572828f3af41bc886e81b7105c00183a107c6022c1cc814703b2036c22088f1031226f4563836107e6103415641d9882e0e6406d8ebc828f11041d08547028e0de40dfc8f1146e2ae42068e2c828f0de475e4123828e1faa081c27b05620e5a06ec2c70266382c06f823b04ee16b42d78dfb0b0617ac0ec408b94aa000c1cd808b0732292c20b80db89a200f418e8d8681430e84533408b800600ae53383a114a9000e001808b0afa15ec01583e30142227c4da882913a2112c22089c5081a11ac32186450c2a18841f8803d063a13244c3840f04f626b40918417064a0d2a050c003011615f401583e30a8e35f415b8c2f0142225c1bc89c3081a040a050c379104d022e015800307c6266440e88930896110404589a50aee0b2c4d1899d081a1c6423580d901be190c4c486150c4200f42078997082e0c94666408b8a8e262416180df0e3210344ce402b80060f8c015857d0af6022c0ca80db0af602840ca40db811623cc06e809f089611ac32686050576139c50080db12d106562bd886e81bb21ec55a844108960aec567840d0e320e5423580dd0c8619143268a110bba185431083f10c0a09ec158840f05ce0604124812303fe16e206dc27b05623342045c08b01b60de42a382bb026a040c2068ab8826b110421f8aa882071c6406f8a3681b70de4436408b86f223c2015ca5500060fe4015884b14d215dc2208561058e112c0998a670df62784530803d09ce103424d893f0e3211ac0d582b501ba036c32086430c9a17dc6208621047e36841ea83cf0116002421984f3026902363b9846a80570fe44258c4f058e151c081871901be285a001c02b000602346178821057a112c237864d0c0a12344bf408d80060f8c44b402b9336000e001843f08822a72001c0030576077401583e3011a112c237864d0c0a0fec2468195037e076e2738920837f1afc4ff419580060aec1f1802b03ba0234225846f0c9a181424683fb032a24ac087c0830f6d023615d88f308921afc237864d0c0a0fec24688f109ce21fa001cc4f03ba0fe418783e30056309423786411882390c06d82c918fe05f40ed808b011a043c09984f509e6158432183ed0c42172453089e1081a139c49f82b5086e06041e781bf0a5e000a187c02b14d10026188830f00110fe61f188c883bb00ac1f1884b084a2004225846f0c9a18141fd83f909ce203a015c1dd08b200ac40f85471316037c617875880570de401540b783fe2552015c45903ba112c21c8547016e00ac5168aa901be10fc3ac402b8896081c0158a24816f218c42f843f016e20b222cc43903ba112c220846f0c9a181415e8459091a19046208c810a8e275222cc43903ba112c220846f0c9a18142a3883b029220ba0eec3e3112e10e41f183790a8e200447888b9040e30f4301862703ba23aa21dc849190a285221cc54714aa0f8c21c884b088211bc3208c41142e3214464443988962322212c441087e217a20cc1ff102910061598e0887f70aec0ff8e3687f321b435f886e87eb070c1f7c63108d50fb653386bf14d10fa61598c9487c700141e8c04305b107660ec8258800b116c1c4814d00090f3652e857714bd))))) (q (q (q (ReplayFast.packedGroup 6 0x3a84298844908c20e5c214827303fa157c5ad8422813727ec028c44904f60afc22082b1072e10342038ab68093026c534804902420b62007c285043e003c68a80511c9d04860018049013600643e4812f0c820bc46918a170092026c00184e70f9204840a9899b02b3003c0ad41538882009c533412188820d9c00c409b8092048416c800300f611040ac809b04ce101c220822d07460a2c0dc83cb03b2054a04dc07b013608c4086809b1cfe0a2c15b8eb71162230c071827716ed0566220800300f6111c203846d0c86188420384410fde0f0c1e741218092118409083a31bbe049e27382d882431104001807b03a6086c3bd40c98a6a3472024c1a9009229a40018083158235642038ac712d226fc23882b5140101260d484410006112402480c902420e84531840708d2190417883ae824328dc53a86bb13cd04065d786408193012422481a90882000c06481ed0056299c531840708d2190417886951336040475a40c9888203241b383a10892110446682cb0fc2373c35f817d18fe14c4320899f010e13ac6208e4301b23952064c8d103a629d2024c4490352110400183d105020f541d08dcf0d7e190432282f107e201242038d23131a3ad417a80d904e60482024c3a108821afc4dc82211d6a0bd409380490192056451943d58502110451b82c507aa2afa1e8c4490882000c14083d10742373c35f864118820bc41f181d31a46356444843e38742110435f8449000635644c88c8511310f462208a37058a0f441eac4070a6a1dc21e8c44111fe072c71643b985ae0f8c0a141a98882000c0d483b91b1e0f44203846d0c820bc41ea840f99623ad21f1c1ed0203040405443d5880e0ee422083d511a638b42028a1e87ab0ee422081d31a46101445943d194c60ee61128d24835311040018d1f1b1e06a4531840708da190432182f10c42139c1dc8d8314e10ee62208d230772360c50c43b985ae00f406b848702ad0ebe6918a16835311040d48a6306cf074c46442fd9b06232a0e9c2cb1d6d06a646989a514ee010e1638eb68007010c42e80430006074c6bf81a90af615f455a84e712be027c55589f704f60bf41b38a2f05e612142ee88e90bfa0c1c6e687e285fb103401e84fb080a05e43f183af05fa2a141dc8e0c8353000c02183d503a635fc1e68a5f09ce15846278a5713be24f420682b507a228541628277090a08ec463843505b606a443c43d187aa010c0e980031afe0f34273840505b1074e0e983d086430c842144367857e0ae45174321872e09e41f141d3800635fc02183670006020c0e98307081e0f141b188e912be2ad404f8aab08960834190436388920f144f6827b06c60fe621f8a9c86c7119c1cb41d380860d9c0018307081e020c1128417007a13ec1e281b716b6074c1b1844907f210fc1cb41d3881e23a4517844b03a506de13d81b6882f1014001440f857e0af447443f9944e2edc47043e38f7a082c49743c585660ac448f4377857a074a1b3c3d5008629520dbc27913a502861d080a10af62b1a0c0c1810afa15dc42a418190f615ec429404387c6010a049c277024101ae15982b10f09010e021806b1001010e049806b10de010c03580030af615dc0c08d5910a50606021857b00d60604425404380d611041b38377036e0f14225846f0c9a18140218769101e123c42541b786ee0d9c225806b0882000c0db885510f60e846e784ff0c9a021c30286b7102e02f44228149106906de035836707f2193430282cb06ee000c04181b7101e388442541b78c8231046d080870c9a1814165881510a638dc15981fd030a06dc421437786ce01ac24183c506ce120c1bb43f98896110475e846e87db082c1598eb886cf0f44035886f000608941b38399007a13ec264852c86cf000c165844118fe05f427580871a5e05c401e42e585ca25242be897885cb15ec2bb8946852b087c27d8e38843b1e242bd87968303088c00140939afe000a035c06b07a102361d1877a80d7000c6bf806b090611040c08093094a112c046857b0afa0fb4231846a811b11040464093830201ac241844100060894049803d09f613245ad852d0732105c464857b07f211aa049c003044a1104225821d0af600f427d84c916b614b414a8092843b112c0018225088200f427d84c916b614b46f98092830301ac24180030c8231040c084a50896321410e857d08e6122451b421d8896321410e8a370aee287a10ec00305aa020c74b81bf85ca2d920c0c6430bba01ac2418003044a0604202803d09f613245ad852d073206fc2bd88c305e622c20dfc6210c2a232c20788c4830319046208003089632140c082bd0af604fc0438a39044a06da0c0c6411882112c6428003044a190c3108405007a286427d840d16b60d9c0c0406b800601ac0df8d7f11e6112425041bf837e087403580031afe1934302848a892322bc710887e89170c3c24688a6843b01ac001821d080a151c24e421d80d6000c323864d0b0e18140df848b074215140418547043a083428d829109d609cc6bb421d843a2232245c1bf0c9a181403580030a8e1014483835d115d1016112803d09f613240bc81f504a702ec296421d86ba21fa0dfc49100d71104225825300d608746e781be843b01ac129844b0c8219346208605190a28dc10e86b7010624c210ec06b0906112c245864080d7) (ReplayFast.packedGroup 6 0x190c38c8621058e360c4ce422180a2026c6258a6682b7016465e409b80a2009c00182a10136056c53e83a10499056e0018027054211040ad83a107460e9c4838d2713a20b1c74e8ace82b7000c01382a102b6378c220846b0c82190c6208621049611046e482c71ab208e204dc003004e014415084410aee026c252828b0e81026e013857700060a840ad8de30882088404d856102661d042d6862105720f0c1c58594857316bc2f58a0503120a0451b42218aee088404dc8af11f2360c30f85e70502062404d42a184560aa2145c5ad14de097e3108d82849b0764538424b9b0623ea11ccd83138908c60ec88f8844303841658718838314d4218415b880e103411c409b918215dc461405181362b34028409b80a202cc001809b038200642038447088206742358641188223240ad87c883833964028409b800601441258a630122092c203844109c600f402b824d09f215bc15b8dc90b5a18846c18a6080a3139c16c825f09ce01440e08003007a035c2438ad519623ad40ab82b713c229a42b084410516026c15a8a1714c208c44cd409b81363184110428b9286286c535899f056a08c613b823084bf139c02882d9012f00f424382d7012e066e0ab80d680a3139c16c84e7045a000c2208a63080e0144126819b13d2287c2428a70849b22cc46588a301c6024c7098d8283371d042d785eb0335090629a85d680a3000c273822d14c611042028051048229c44d282c71d390146465805103b10906203844101c20b2c0288718846308ec0d58434845b347c16c422b9a3e01ea110c92d128214d407185628337285c0c489e0813724b40c4891a80a30e64024c4d304660a142968d9b1cb900d66f189011596290422c8a0a804f000c0138049045608c401a8acd044100d60138acd0006009c024822b0462110402881ed0c82190c62086211b8a3a5c01a84db197a026c15c8d831175026e246849080a308c422080510c8231041168075197a026c0cd8e21048108c656682308483221c64089348463110411885fb0c06310431381ed11da32040488a328463110411881ed0c8231046e2803d012214ec27c856f056e1234450840110fd08c6059822d849a123449283fb130108ae273808308c20ef40798bda844317ec3018c410c4e01442238dc509250146150805083db111c75641db8566072e1d0820d1cd9072619787a683732274106887c82d3159c67740498092029c16c846100920e8c27380a71bbd056e12b813a8117038c07087748093009c5668441004e01240ad8169088e101c23686430c42022c0d4c00309d2136c65e810d05fa101c75b80e1056e2e342a6856e811705a4024815b004e1104223840708da19141f880910166285c0a9808a82d3000c0248a6302b7009c00184611a3e1f942038e59077a03cc2748c3909b6153439a410f84960b4c6938d67019631dc5f88735055e097c688404980921104001810f14c6111c203846d0c8a0fc404187b90f5a054e07180928093009c18180270006043c70784410092020c3cd80430eed043e73780268117228c021897a80931f941158a62804f000c02482e3004e022c05383a30032371c3268605021e054c149815b05223934105893a82a7054c08780490116000c17180a700320e8c6e3864d0c0a11040a3802702d206a413d892b001e082c1808a1083530124013808b00060b8c053801908820e8c0a38dc70c9a1814087816902a6101c1b082910416003c4bc4169911a05a44584153821e012400182e30116029c00c83a31b8e1934302802702a6261c48b816984f6082c148410f8092022c00182e3014e0064013810f0746371c3268605080e0a4c1b0816909ce28420b4c1490669043e024808b00060b8c0538019074611040a38027021e0564479410f8092009c087827b1401043e024802700060b8c04580a700320e8c6e3864d0c0a101c1b08291040a139c4e8408b804e0124001808b021e056c14984411582111c203835f072d056e15982b11255043e0ad8293021d056e15c80830f85043e220815b088e101c1cb82b1021d056e04187e48117000c0248027011611045608447080e11b4320864d188218146e2815302b61ea43c087b70f2e09ec148820d001e1fd20adc15b02d2025e04b83b882d3056c44688b104f60a441068405120d056e4df815385760fec246892a81172b042208447080e11b43208c411b8a022c16a81b101061e04157824100b6056a045cac10882111c203846d0c9a181404187b70116123204dc1cb147e38b447f40519b9e2afa013c049088201441d1812f03e61934302835d1242026c0248051025e1934302835d08820e8c00182e3014e00640e4853513aa11041d186eb09d6198c097864d0c0a0d744bf812f0c9a18141ae8441004e27fa04dc04900a204bc326860506ba11041d181f303b5014602482bf0882000c028809b080e3a8468b853509d6054c3d5816909ce1ed41d086bf0cc61e620b4cdcb0c9a181415f8d1709d63a8429884490f0a01ac1fd8e37072e1e640fe827302d1054e22084071d4214d40a9808303520acc49041a98882372c3268605057e345c2758ea10a6211241cb842904e607f40d483fb041a276c0b4898483531104494891907421afc0b4890882a711042038dcb0c861884273803d099204841598d831245048615f8d1709d6)) (q (ReplayFast.packedGroup 6 0x5aa024c2331bfd00b64358093005a21ac0498ca9076a035c271815700920b8206dc2bb04ea08ec428809a812721ac04980b9995a08b2049c093017103260ff8028817321b442580c909d2136c05c80d385ee153469d40b981a602e2064c84b1d2e0aac05581e31a52035c658824318da319416a8549000203242bc8159102e20d443b8845041a00a2064cb6119d62f4a049c86d10ba024c06d809309ca032414f841d0106389c6948be117ce32c403d850f16c22fac1ee80b10001040664b80d68193051c0648101061a073409a41598ffe15e44024135863a020c69585570269051e0e68083063a0eec42b839d1812309c186884d04221daa09dc1b105aa364a09acba50a2e2f1205cc0a517d602e44104121962630a45874101909a15e443940dd899e061c70f40db9096034e2bc886e8193211c2bc885a817313c4437409399b2020c0c6407399121c740644051804e003c0488acd000602e40698043080e01cc27380b301b6024c45289df123e25f402882790275024e01380b9001e2b3403980910006034c203804301b602cc273827701ba231c44a8883013616a404940dd804e02e40078acd00e6024400180d3080e010c06d82770166139c028845b090a310452b89b10bf6026a06dca15116e06dc2b940d3959a238c51489f1090a2a9a064c45d01a501466e2843a806b00d400780270006032403d8acd021a0142064c00f159a00d400780270006043408780c9080e010c5c6855b16ee06dc4638a15189e38b2064ca2913e209dc51488e313e2296406f844b05620772028cb610087038c07088b6806b003c566802711be00d421f8003004e03240288a57080627ba01ac003004e032406d805103da19043268c410c0a010c01a88a5118e09ec0908291041a020c44140358006009c00780c901b601440f686430c4219046208dc5006a0c0c0d4405194b2238c4f882bd08961234301862700a1036e048800e8193003c048800f1cde056a05cce59001d010e4738dc514b900d66e280431331003e0138aa5001e009c05c80c901b6009c0018a9f144a101c22482c50a6a00d4213877081b7003c05c80270192037408084070892050c15f813501b6051c3d881cf075a19346a0860512fa38840ac891e828f101c13d83610fb504d615f8407089227d4158827b026a0e5a0a1c02714a90406013810114a90486203840304f60d843bc4101804e27b4013840311bd0376013800f017203240018a590032036e15f808306c503262bd83cc81730324168826705f20b6465880b902850326007802700060a0406480db0aee239c5168aa90596090206dc027080e112406d8427087e037401a88b681bb385c51340db83a607b408088b6819311244718aaf145215dc6428c410c8201463418aa6801f003c21f8027153900d669180e30191003e01a802709ce257c0018ab100a2037452f89f7155609ec6c186290c0a179404d82f3136a003c51740518006009c01a8ab111d2014452f8dc501b616b2028c035004e23a44fb8051153228ba028c485155500d601a84e70af6009c001812100a203744ef8a571b06076430f85e70312285404b819c824300d42bd80270242101c0a38281118e295c1658e9c828f051c45288e1116e360c0c485ef0c51051e07087410596051c4f781c113a5051e2d785eb0b5a18846c18189144d04862bd8027000608ac52c4035806a009c0018ab103da190c06dc6211b062aaa01ac035057e11240138003007a139c26483c501b6101c0908429072e0c840fe827304f9036e013800300f62a9c2068120806b009c001803500a207b4320864305e2188469180db142a037627387d705b1036e001802700a20a046c18a5680a301ec3eb8a58806b01440e988a50d7600d445b40518ac201ec52c89f111c608d4273822305f225644d982cd056a037451440358502231a013c003004e014401a81df159a000c0138051006a077c2be8441157e051c06d8a3708fe27fc2428ab881b711040a38cbd00ea036c23f8e9d1571051e0a3823083bf15f42bd82e305522b3c05081d8806b01442208003006a138c2738acd012202cc01e805709f213242b6856f088a0adc0ef824b073214b40fe8239049a24844ea822112fd093613d82b105cd08e62fd85fd188218846e282388497101c220814708d6190c31082399b0623aa0efc07b03be10442068a9104662d6a0efc8ed146639944fd4035804e139c01a80510af611040018ac1088e101c0ef864308d6048c11c8a01012e18a451c85e505e5077e2208621047100d601380510af611040018de309ce00d420381df07320e8c125850311e5092e13d830900921eda11ccd831575077e203846b028e190c12f88fa806b01ec4b98a0b006a09ec20289cb03fe077c04d422184f2026a09dcc4301370acc15d8cd080a3009c0018051013604ec56682a904420e842bb824c844329bc01581d88277086c04dc0510136312c22080030276234446683a1088e101c235864304be232a09dc0510136312c22080030896088427484df09b604ec1d08239080e038423587190c82190c15b862b0c2a15bc29883e708660e4a11cccbd13c629ac2428a1a827729d401580e1080e112c220846b0e32190424082b7058e310463c82af134604ec1318c528443112c04d8c4b0882000c11083a106062b54531846b01c2) (q (ReplayFast.packedGroup 6 0x1bca077c05501de258c054890d013624c405480f102ca0ac44b481b7040e354c4b340ef81de03d4149c0a9013603c402a818d146503d60548055137103be1ff83c301de10fc1e781591af503be1e183ff087e026c05480f1079e18a42f282f3131902a675a80f501de02a2148c1ff036f09d40db428b850e35e213ec3af14c509de69187be84e329e4330426784aa2862131c957028a1e42130cdc118860fea12fcb551c421dfa12cca1f04ab0b0c70b80eb1ade29c2126c6411882370450b424b92e2373c4ac405789fa015c6fb4247861e0bb2120c0eb03b9065e09181971a460d920f3c8770af6213a0e8c1d103cd0486589812118521b34753423996422bcc1f08b18846b11841df801b17b508c6137855e845b2024691881683ab075442a422b970a0f84616422998560f845bd41579092055c42a422180a221a210cc1e30fb10826100826083eb23cc27888f083e700d443040b7816e32ea0f6c1ed040e07fc44541ed91a2080c44041eb9d761dea0f2c40b075211aa0f1c39b052d07863cd857b0f5106ce419802713e906261178c5881e306246dd80f08297369c0d9814a81e303c44f041df875a27fa0ecc209040224a20cdc3ff14c1055e164885302ae066a0eacd23106d074620383ff10e503c64bf8acd01e106fe1ff89f881e303c40df81cf13da280415d8083124227fc0ff819a839f15f463e41bf83123a7c07841ad924a0ffc4914189959a06220cdc44909e235920c4c00f105d061e4d989c1061a26a20b9c44710d105560078180829b189c23540f18f6603c44bf814d062205520a6c4e713fd03c6078814d0f4215f43c283fb0bf60bc434a8acd0f6d0536078897f029a05565668a0081e31ecc4bf80f105c605542bd814f00322b344fb8a0702d30e8c124415585c6053c00c815512520fec3018627069228120aac20506460e8c2aa891e829f32bc6c641398af6112410282bb05660fec0f984290bf60e8c1ff82f11a46289a078c82f027203c20a6c3ad0afa1c3209cc57d006903c6078886d027215ec0b4883482731d8c40c820505760b8c001882d003211041d1844719060acc273880681e301444ff40db857a1b9205dc23b058210dc2f4409b81aa086204ac0f11cc50016041800480af00f425d81f480630ecc06340079a222fca002c0051a4204540ef40059a3e036c003803d005a00c44a28927126e256c4b682b104f608ec22182470bb6178c620861b1b0625bc00281d51112382c4bb4031800e00c4112803d099213ec29680bb052900c601680db00622b3400280d707120534222805713ca260c4f98a030136282202bc057143a29ec53980e30129015e15a805702720bcc2ed81cf0bce06244e34139932628ec5158a3d013735ec22181591b05015e15a89cf03b22912018c007005a00f406d805713ca27644c188ad04f2026c06f85fb188200c472181d5141d015e00384e301b6015c170819a80af00f426484e3005a015c0ea84f903ca15bc15b823316b6108c2af824304e60cb425f816714ca0ad409c823b1ada0bca09cc993117e07fc0f0413589a6397206dc0070466059414284d31ba200f204ac535031217b43178c4d14d9001e0038cab045e001e0038a64806327646e08a08800f2a845618965012a001c10682b305c605cc0188ac50af204d41838a3501b62af209ac579146a26ec13c813481b709e40db4031800e025417181731cc2029c06d81d1006215e471085fb188223bc7058a348063398410682b3120a291450782930266037c126823b0b2217ec62085e7190a04e412c842f095200c42f8814f035a166206dce61041a036c2bc8e210bf631040aa8e0b030d05560aa88be81b739844828a45141e273c099824d01b617ec21786c6812b0b8c0b98115012a0b5c20780d702b72fc46364095800e0acc17181731d2e056c04a88ee82b7045416a81be812b02544dd4007856608340ad82e302e62b3402c8def1a8e078447e88bf115a23dc22180071b0507860f08c410bf60b9c126863a83c3372455e4135856604d20b7c4eb1ca902567608ac501ce2b0a02fc163012a017c0b78df083bf00b4733817283b3073c17941d397e2341a0e7c1ab03fe17842e681c282e705cc53241b7857e239209ec287027a04c20aac579057e226c44488ad040e13c415981ab04ea07842fd8154830f24dc4c981eb13b105ce0168173010606da0b9c02d030e05cc70381cf158626ec1148565040e38120e7cac313761554444892700aa0bba0b9c02d030e020c099856102ca058c03381cf0af205ca0e7c9cd12ea283406d8a4282e711444dd80e70aaa0ac44934067851e019c09e81730262154413641c189e2081c6074187830e29920aac15505d2081c48941878106061a01cc0bd012a04ec01c4187830e00b40dbc16302ca06c602e8d80830f2b140c38965137627f40d4ca35031b35ec6aa82f2830f032c0b5cc77197901d603a8cbc82b3186c2e74073822201ca09ac1351aad024e055809282af055c20c885282af081c101880a826b18041f440939a763a5c2a68c7705ed00b60168e51012500b604984e710d6024c09a802c828f06d40424135826a00f40b284fb0992087c0b882950d3200ec0d04135844a0ed469a803d0aae09c2016c86b012600b4410884b01da203c09a8769100235ec2e38c4104aa21ba09ac03d09f2) (ReplayFast.packedGroup 6 0x7e0b28053014e0c7403e8163004a017400f80670045007e286803d160a2e5c5e4849b0992007c24b8be706aa0faa011c055006201a40b18023069600ac02c8bdb17d6030c6238bb3166e075c4cd40238896017403e84410062008c0358421027a00ac237864105e209f412c8a768047112c2208a6b14e229bc13382cb06e6373c143899d0c8205dc011406b8882057c5278a5114a609541ff83a10d7e0b2c3b88a13012a265a034c8cb119a057c1ff88c508422f82033c41b00e9014e52a8031806201a4225805300ce0ac40568441016e0064035803d049e150413981dd1b2a03643018e1d0c4e0c94212846e80d702b403382b1006201a415e844b00a6031c3268605029201ac17640c78882373c23783a30f2902de03382b100d2112c09480ad088200c402980b70842031c3c8826312660e8c75c890f08de0a0c03540c780d2112c056844102660ffc1a483c30c82190c3108ae91d5e0922035c64d0c0a19041788067056200c4034805303920d2c0bd806b0f2d02de158844b02521104212846f09fe39b4320864d010e07f4620860508e6365406c8273016e098c4998e4f121d02de2128248815b00c4056801900a61e3403382b100d20af42258957027e10fc37c895c815b014c034844b00ce0ac4018878d1bb2242c1a5895f025224bc0f686410692255a033c053124100c6034844b00a6058c02e8031083603f409e80ad026209cc0918067088202dc1588d950c06189c0cb40b79246057c48e4067878a255c497895f129610fc2058e8080630c7403482bd0896014c0338441016e0ac40638275025205241cb896b0c060ff42058627129e00c412540c780a6058c02e80c7084204f449840c780ce014c0c8805300d20af403380b7056211040b1805d08c213fc736808703fa031c0f88139076d02de220816300ba248c0d6892502be071448e80eb084204f448c406782c60594034844b00a60f1448f89590252019c497406982ce014e05b8069025a014c22082b3089603fc01e824f0a8209cc0ee8d9501b2180c70e8627064a10e423740ff87da110415981cb0fd101a609680b700a6015407f828f049e01a405682b3020604bc1234103851e093c05685450516040c12f812f8c06189c3bd812f11e503fe0298055025a02dc147824f01fe1104042807903d6344415782b704be17f430186150c4e11bc2168392825b058c02e805300fa04b20c3c4490371057e220839b061a102c0af864308d210b4215819282bf18543108e30825b04b420d8a228247153c18b40b780a6062405b813f0245057602c8d46827f0a3c127412395460acc10683f9057a112c0798c82816f106c0de407582c604b402e8a2280d3082c0f4405380d207c415980530882072c03a8019063a0d2c5e48555030e2724210803080eb110415981cb0896059403a834b011a02dc0918091136e07fc0148a3082471fb46ec89c2816f15546a989c2811b11041e183ff0b3a0d2203ac4410566072c0df82bd056632ec0e281ff01d625fc059807480a701a40f88053003205940b18555036226ca029c2bd08960acc18e8165011a014c1a580b705da00a42fd8c41024604fc3ee8089185d048e641842901e60ffc0488a26816f082c3764053822a029c5e48b9702c6057c0ae802500ba2c14029858d0c120c6418a834f0491023615989ef087e0ffc05b8cbb12fe083405989f480d301540f8812311da111c02a832700d20d2c336808d0566084c237406982ca01546a980688247229447188e10692193430283fb0292048c44a406988fe01642748cbd09be344415782dd00d209041ff88a9117609d414d424188ca173c6bd88968427320c321829d1cb5011e1e38e248063058c02e83b306fa0e0c02385290061081e15e82b307f6081c1f942118ac20af4099834907860ffc32085c507e60eac68b8ea1038a0e141c3802f094613da103c14f0bf507c602a846103df035422f83891c3107b616581f082f70af417681fd04220cbc4bc817b127101ae15e844b00d61904326818518820bc43028787027e1b4c6ca82ed04e6075c0f7878283d308343bf41b9857e0e5a0dbc1f5112d06d616582c7134905ee6b484eb02f5065e23781918736253203ac075146d025629880948313015446f416780aa22120a7cc4105e206447214139812224c2094c2750481048e03a88b680d307b40dc403180d200c204ac28703d20b5404a801c81eb01b426b81a318c60e02077cb89186e0f6c6184055959a015465780f701ea03c40778dbb136e2584518818d14c103d602a807f85b601fc06a8085036a341a077c0f500aa32bc6c6807b01ee04a4091843f1b7603bc1d1819d135e04e44aa40ef87860ffc224843f01dd03d602a8caf1b1a01ec07b812307860ffc21f80f504ed04a602a8b3100f60f0c1ff8123089210fc18e807f079e053c30f862101b204a409282f10c56190c1f28469063e0e641be8196829f0354109412380aa048c0a7807a824701541e183ff088e10fc09180ef8b3a11a202ac0ef00aa36ec530405581de059c02a8dbb14c5059e077809b02ce062450b416787860ffc21f8dbb14d2348c07ac6770c420f3a077c0ef12c202a402a80f50526270207ac09b015203c407a80a9013603c40c68a3081eb37ac15889c5131e348c29a81b7047609d433c81fd041a17ac4e1825b02ce)))) (q (q (ReplayFast.packedGroup 6 0x86c03a807d09ce017c657821d01ee363402b8019031a06741244069805e00546ee800f00d201f401e84e7090e132402f808d011e0b8413281d2811f0a1c022855e811b003c03e8015084202342bd87c703c61f12046c2190fc501f600a87650af61dba03ac01503c101a6017800f002a0a243b4405f802a1f2c2bd87ee80af00543e1857b0f7100be1a5802e80ab00541c8402f959a015c02a802f0afa005423080a302fe03cc73b4057802a00bc1c68055989600bc02a8acd006300542308a67075a0ef40184055989600543e4402f9ca22b340174053919224fc3598a54805f014c00a83790122067400c8c4f119201d40174053959a014c00a83790166139c04880190f421efc3bd80c90f1d014e566801506f2006404884e70166014c44b898d03f22432029c01506f2006404884e7040a014c45c89310d662892029c44704ea00a4028832711be23ac30183a307fe0532028c2b11c7d005668f8014809f21c42bb8872808f21dc2bb8874802b011c027801506e1011e027838f002b0054027808302b9005600a804f05fe011a027c04f1d3e000a003c2e1000d013e00a804f001e3a7c0f3404f802a3a7c1bc8220808f0054531403380ea11aa017c447049a11aa00acd1f0029009e0078cb3004d0056027801502aa00bc02780830196011a00ac04f010600bc065804705ca005406a83d7078e10f4230845f01e2026c019857d0af6291c02889d0806703c415a8033189e0ffc1e18a67079e15dc3128d5d1349011e566816b00a615f451b8055008e27fa02ac89d111606344574053989e266c1eb807513c22984533893f0786080c0d582b5079e05640e1404f87ae1184027810f0fae07bc06b80cf0489013e027800f1d3e065474f803480a306344b4404f9d3e013c0288035105e02440278047107501465668e9f009e00bc04884e70ff61ffc3fb87f9031a1ff2023c2f30bbe3702013c803004e239a01ac143109500be01783051b72089427e8057007a12bc129402f9a4e00bc2be857b006a2ad456780a1049100d6017857b001e017c437402f801e00bc693805f109500be007802f1a4e0f5c23081810196005406a8046806729bc2bb8a70805f02a4207402b9a3e01a401a884b005e01f415e80690896000c01a8033105a20c4220802b10660e846e781db02fa19044038087188202f401ccdc1105500ae01780b3005500ce017807d00d200ac2258003006a0ac4059803310c2218c09488390072203435b86030c4e0d2442f403380fa00ac034802f0166112c001803500a221d41d08dcf054a00ca028c07d005601a401782b10166112c01a812900a600ce220807d005601a401782b101660af4225803502fa11bc73680870c8219340fe8c410c0a11cc6ca80d904e6393c42181db06062022017c069000600d44348069005601f401a802f00a200cc4168833100e11040ed4033806a217422582b1025200d4220805900a632f40198e6c80a300bc034802b00fa00d4048805112fe201c130882a80a301f422582b1025200ac01a8069012220ea017c4e7006a01a4029824910cd00ae0158069006a21ba015c069006a212c034803510ba00bc034803500aa20bc220807d089601a400180350562014443a8dcf03961904015881303ee20fa028c06900fa0ac422082cb089600d4029805103fa320a028c03500a6014202ac069000600d4041808d1062201c1598054811b01a40018035056221a402ac50d088201f42258069014e084401a886680a3385c220844b08de19040a7818704e607ec41d402f80d200d4437807d00a201a42258035011e0234017881f105a218c15880e6805f01a401a802f06e621b2017c44100d2015403e844b006a029c4bf869f104e0ac41d08dcf02fa320c63f8d370c82190c32384ed09de143c620802f08e5023e0348035109601a4001803510d201a401a885d0a1a01f42258069006a029c2208095040e139c04782b10422204204ac4410a1a01f42258069006a029c4bf82b10422208a047c97f040e201a03ec069006a200403e822f11b101f60348035100201f475a8069196101f6566807c811b212440e837310a501560018035104a21d41b9805480fb01a401a807d00d2000c01a80d7010605cc04a8053011a025c047882510ea350443b408f806a0274029808e812f0b5c0ad409580d2025c056408f806a025404740ad806a2084407884b031a20ea04ec81f109220e40c6880c812b000c01a8461013a0ffc0e882b110462044148883c811f119433d85cf045a07546bd8820811b00d40ab881c80fb03c43fd40758336298a035c3c9133501a6041801e805f1584017813307be03942998595070e023c2cb826904ba0c4c0b0849880cf10fc0f240638af2070202ecebf0059015600181f280a73af40164051857a06d2027c11500a1003e08a800e806b045401a4031814e0db2015c57b0309008e1468130803b018c624801c803f008c00f802588420a340b28d6b05020b3c18e80f48047008c144801e804708d468f801f803e00c449f401f803e009400c813f0062298402a8031003e008c61280530882009400c841b063a1f241d1846f0c8e168423081e3077a299c525820f016a013c62f4025803e014c220803100aa111c464808d0f960e8c0a2846f133a19041a58a7103da099a011c461069608dc0e4819d1bc1) (ReplayFast.packedGroup 6 0x1f9a00dc00700f6106c758800700f604fc01a401580062a2a004c00700f609fc003807b04a2387406a80cd065202ba003c0091d66107c00383d7002a006c00e821f051e134c1188e5c803b005400d8007050e087c0b68134803700540038061006d00560048015083e34ac00383d7051e107c03684d701aa04c400d811300b618f200dc04b00ed0056004841f050e001c6958015050e05b40b28e14802b00dc040800d0039002600189fd000e19cc00a8009000e006c013807f02ca009401e84c9020d00960018024804f000c00d80150012001c04c84e7004b0344001877d0f821fc411d827501d6042a00dc00300120054226800707ae006c0b2802701a20092013c2d5007a138c27d81790992150c02f808f020a12fc2108e48804b000c3c982bf0fe215e41068003050e0b540b68e150faa000c3ef8caf028e0e74138401b89ce00ba004c007069600c2003c00912fe00a4003811f0049001e01480c500523acc00d8039000d006e013844d008e00a400482c91d66107c23e8bf1073200cc0e4823700360154457817f0d4900e6143841f006e03ec098803f0071009e02380291d660024458802713d1011e00487b28053000c4fe80098012031400189bb001203140148009008e002401a84e7195e03dc00184e703522592023cdbb002900a600480c5003d009e20f82bd089e022410281830d4900260298003009e00a40238009113600f427384e302ca244c0fc80271325013e0018029008e0024171804f0f4900a60148053808e0024171804f9d662fc401940298006011c004804f11de000c1028dd5005216b427385c909c6059401e80271af624da027c003008e00243be8133009e1fcc2b0803d09ce138c0b28793004e1f04075853504ea02ea027c00309ce1e4c048818d0f81011e00480470f42013c75989bf05c60a8c3ad89bc809f000c4dd404780120b8c0178047009e15942268053040a0a8c02a8d511d1a028c0fa817f167501566a0806307323a3423d4053808e0b8c3bf8d511d1a0a8c031404f801200bc02382e3009e081475982a31aa23a340518227036e2cea027ceb30f01011e171804f008e0a8c6a88e8d00c61fa2027c2e3011208141518df8808f0b8c0238eb3000d011e08887ea807309b42a180ae806b000c068400980120a240048025005f000c068801f80061f9a00dc56501460294035801b1675002600f802f0aca0024273808500f200ce271841f007a1324047802a8013000c22685610e0e233c52d87cd134229b409982cb01120f0c221830b09ce01c44a282b5040206ac68581c3047e08f42e385cb1882174c2e28623028208241c283d301d213d4004402f803e00bc06a8bf1054615943e4841f1aa234ac746802b0146095c143801d010207240358b3a80573444665401f803e0a2401540259a8a0092015cd45005500c60018ac4805f000c06887cc805704240158025883e0094695402b800603443f9401f94d23acc00ac00314c9003e16f8e0f060600546de4003801e00ac001802f003e049a017c4e7005711841de80f300062f6a00dc2570f91005622e814a801f00ac001c01b00060dc4007801b071e000e00d8015000600bc2be8acd115d00be00a800f00062b34451401b8036000c00a802f114d005600180150062073c00a8031001e0e3a018c003002a00c42be89fe806300540078033026e0d2c0184033802a003c02a4015802a006e0078003140215ec4f040158066003c001801501660de44bf826b0032006c0df83948037110421f89ee801f394400d800f006a000c6ac80f0806b000c45785771161006e1a5800f000603c4453400f9ca2000c00a844b0066006c1568c4b001e00d41ff81df087e0e54235897f0c820b3c10b8c411ad6346401c4035989639440018a050aee281a00dcd590066000c4bf801b189600d42bb83ad140e20d421f840d072900d672880030365006e7288033000625fc0ec8015004a006c6284033800600543d9402f8006159c0784003806615dc2be8003005e29a2019c0350af600cc0178003071d00d6019802f158d009e267828f02ea0114047826d0256068a001c02f001e015c01a804f04363564033843f006600bc00a800300ba009c029804680cf00cc01788270aee20a2027c035006600bc0274057806a00bc0078033005e00543b685770edd00d6019801508c200d46dd8d6b1a5a0b3c0e6802500360f046578b2f006600bc17d4035802a00bc01987eb0aee1fa2019c03300ae00bc0078195006900ce01984e7002a01fc01e8e45194e0a5202fc287008a36fa02bc2230067139c019405387fe0e52019ce5100ae00bc00a803300a615ec4e2800f136a20a40b4813f0031014613a805080a739444cd8033805e00cc029857b12d1014e728893f0067394402b802f002a08040d5803300a615ec04f800f0006219400c81d10746111c1f78e4680a700cc0d5805704020ad4728802f189e003c00188491b1e2b541d183f48067015c0178015006615ec01e84e30992014c4798caf031a03dc51c4053856a112c37086b302a2310455582750c8228bc033808f08422a12019c1ab00ae080415a8e51005e0054627806900be11240298caf1b1a070c2e78627033a00ca02fca7114be234c1d18caf1b1a017a034c1ab04020ad43708e5b0b59017e124801880af00bc00a8069001e)) (q (ReplayFast.packedGroup 6 0x12c00084d5004d0006021804b00be030401c8057000201cc0278bc280870e2401880450085017e01c831a80bb2bc4576806715e9000602b8bdd00022f1200ac31b0029007e042801e805300a400f402f805e007a021c043003d01660c5801e80ab353c00f405388a6007a025c475003d0116209801e807b115400f403b88ae007a01cc3b1003d00ce23e801e806311e400f4017883e007a009c41d003d00260048171015d004626983ba8013004c00f80af096a020c004801102020112009c01f015e121c18e80830012000c27380531a62004400b8013002a1564257829f00620154086403187ee012c00c8063010e016403a4013803e004401880af00260112018c08300120402009c01f0022020c0048d3100a60c7400b8033015e133c10a84870936139c0dd80b10abe0eec0c7806501ae329c0188453002500c600c810d007a00c4262805f092a384432b865518e614246d781af00ea2fdc1ee8b688067007c05784cf042a000c23b837b0032043401d807100c6011401980b1006200e403a864b00f5005e00f831d09ce020c004841d0aae0eec00b824300dd014e04180090276035a00ac3810029009e0138aff179a01645e14045842a38e201ec0450079009e029800100c22efa002c233004e001202dc05d00b601a40338b0c80bb304c58580731831016e583804d182900865c3806916f9003e0078bc0800b001402d811501960c7406180bf04863194010801680b7000c00280c31a9d015e580805b15fd014602b805d178a01445e7405d80ce01745df405797962f0402b8bd680e301f403c805700e2300a03dc0ef04560f741ec8b7e80bf017c03d83dd07c22d0a03dcb271649017e5a38b5107b62ca202dc07115f100ce03d80331696016c5a240338066017c5a0407b96922d0c02e8b4e80a72bec0298af8800f001c03d4047834a18e4023408780c608e2042c41d0635020600788ea80ff01fc5e78bdd00a62f1203fc07f00be01c45df407f979a015c5e1407d980230140298c0a80f32ffc02f8bfc80eb08a460e400186a60002039c355000101c61a8800080d70e7c0004069869e0002033c34d0001018e204800080c30d1c000405f868a000202ec3410001016e19f800080b30cf4000405786760002029c3390001014619b8000809f0d6c000404d86b20002019c357000100c601980308093030c66040359a52007e002801f001a00d2023c31b002d011628583db07b22dc2019c03317160f8461d4025804a197a021c4750cb500f65b6850b07ba301a018cb8318660f7461a402f89ae00c4092802e8063107403b83330abe0a34017c21b1a520a040864029897a01342298c64804f34a400240218aae11f200ec39d0001006e07c8000802f0dfc00b8000802b0484000400f861a00060078e51151a000400a400f801e292a000c0010a1a34ac20f855b0aae16cc6da8243010a01bc0e681a680031434018801b010613a426f800f1a522a3c000800301ae007463688c51492293452782b7008d00766938281014a1cec086867116b9006e0078d331495003e00a80270a1a003c00e80830125003e00d8a8f002a0444510800f0f5e34ec013802118b601442ff83f1002a0b8c1fe8413083e00640a98766801f005469d8015004e0444510802f0042316c28682e30826107c2ad8019000600a413c80e31746003c46a810d07760e945ba402f8042269a013c021004e00344d54027803a0054759802700e6000c0068052804f005400e800d005e009c00e800d002a044451080831d6601cc4a8885911b60acc13c80da805f2a5c2098d3a804f008400d8015004e00bc0ff8ca9135900be00a84e7003632a44a94027804e006c00a8cd91535009e00a83b51519008600a80ab003b2a3c00dc0150036000c20a80008037003415f80ed0036236c5518a9308863a746948a968037006c00e80831299007607688d7057e0b8c4f582b104f615e417585fb188200346e480568003159420f800d003a010c74b847d1a56030409e8a210a92000429a8a4f152e006c013401d883e003468f8d2a803708340dd800d01da016400e800301a62a3c00d89ea803b0074759841f08fa2a3c0618e5680370ac446b857908a20ddc5108d29059611441598e2101ce17ec62082f11b42390c3a085691ad2021c06c802f1351002e195848700150036010828f0a1a00f400d8021083e139c7598d2908fa016c2af826f0a563972005c32d001600347194021824e143400d83b50042012201ec4e3009e016c0228021050a157c65c803d02ea12fc689826c80b7132401e404f8502001401e84c9009e001c28280188043143400d851f08fa1474290851f0ab6139c0108ca11cb9015e00c8055877611da029c1111442236c01487e88087020c00440278106253a00dc0270006010c053801a809f00140934027804e001408a81268087001400f4037806e010c514404b80962e0460b81171631012e0258b7302322c22025c11b023a2bba023c4431d3900fe1b7865c80732fe45fd83e116d500ce1ec83db171d005e01980170d921c8201bc04301be238a019c01700660d3c19b8b1a80672c541a18c1e806303b400a402f8a6205ba016c0e101c62302001c003005900a613c80df057a08140448298804f000c561400580060012012cb570e8e000200ec01b0006001c03d841b1d62) (q (ReplayFast.packedGroup 4 0x16cc632832d099a00cc0248db506d60682000c01100a600640078003000a00942a5800d000201dc00482d8801f003c18e80130006362a009c0110006323c00b4009800600ec01e80af039a36d400481c701ba067c015400f80a600ec65a400b8172000c02a800f1a5a00d41ba819900da002a007c28d0026005401a800e80270a340094015802a0a34098802f002f0c6c0134015802a0da402a4015896200d41988022802700bc098400180020eea008c0030071003e2af84b90029002e32e807e800b00cc001c55b0006012c0088013008a002a001c0110026011425c800f007e011c0108013008a004431c80170006007c021801b000a00ec005400580b6045c1368037005a001400e801916220384040402d805a28fc06f88fe801f016401f80470042004c0228011002e000c00f8043097218e41368037001e0104002400f8032038404588eb00d6003a023c0131a260042010c0450042004c26a8010807f011c00840218022007c009804500360084025800a80370044022803e8023155c008801f00260142008c01f0026004400d8001002e090c1534011802600040084047808a004c26a4043802e02e2010c05d004201cc0268b788083010402140058002001402340438002001431b86490a5900e601980018072030402f804300a6) (ReplayFast.packedGroup 0 0x2000c0184001801600440298007000200a400180530486))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20458 : (runProg 6 (evenMask 217) (s20458,get4 s20458 0) p20458).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  intro h14 h16 h39 h78 h80 h84 h102 h103 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u122 := (R (R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126) u128 128)
  have u118 := (R (R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126) u128 128)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u74 := (R (R (R (R u78 (R Z720 u77 77) 78) u80 80) u94 94) u110 110)
  have u70 := (R (R (R (R u78 (R Z721 u77 77) 78) u80 80) u94 94) u110 110)
  have u114 := (R u122 (R u118 (R u113 Z2553 113) 118) 122)
  have u54 := (R u118 Z2734 118)
  have u58 := (R u122 Z2946 122)
  have u121 := (R u126 (R u124 (R u122 Z2973 122) 124) 126)
  have u106 := (R u126 (R u124 (R u122 Z2984 122) 124) 126)
  have u90 := (R u126 (R u124 (R u122 Z2985 122) 124) 126)
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u6 := (R u70 Z247 70)
  have u10 := (R u74 Z459 74)
  have good : Claims4 f s20458 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4929 u39 39) u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1204,(R (R (R Z5631 u39 39) u90 90) u103 103),Z1204,Z1204⟩,⟨Z2244,Z7646,Z2244,Z2244⟩,Z3617⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z5211,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u124 Z1446 124),(R (R Z5754 u102 102) u106 106),(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u49 Z2497 49),Z3994⟩,⟨⟨Z550,Z5302,Z550,Z550⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6787 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2831,(R (R Z4524 u39 39) u103 103)⟩,⟨⟨(R u84 Z1020 84),(R Z5515 u90 90),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1868,Z7363,Z1868,Z1868⟩,Z3320,Z4783⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4971 u39 39) u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1235,(R (R Z5664 u39 39) u103 103),Z1235,Z1235⟩,⟨(R u124 Z2288 124),Z7739,(R u124 Z2288 124),(R u124 Z2288 124)⟩,Z3708⟩,⟨⟨(R Z349 u103 103),(R Z5235 u90 90),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u29 Z1476 29),(R (R (R Z5791 u39 39) u102 102) u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u49 Z2579 49),(R Z4087 u102 102)⟩,⟨⟨(R (R Z588 u10 10) u16 16),(R (R (R Z5435 u39 39) u90 90) u103 103),(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,⟨(R Z1788 u39 39),Z6867,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u118 Z2870 118),(R (R (R Z4592 u39 39) u102 102) u103 103)⟩,⟨⟨(R u84 Z1038 84),Z5537,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z2044,(R (R (R Z7422 u16 16) u80 80) u128 128),Z2044,Z2044⟩,Z3395,(R (R Z4818 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4997,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1292 93),Z5697,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u45 Z2331 45),Z3758⟩,⟨⟨(R u70 Z392 70),Z5254,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u29 Z1564 29),(R (R Z5827 u39 39) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R Z2651 u20 20),(R Z4227 u106 106)⟩,⟨⟨Z750,(R Z5457 u106 106),Z750,Z750⟩,⟨Z1824,Z7137,Z1824,Z1824⟩,(R u124 Z3033 124),(R (R Z4636 u39 39) u103 103)⟩,⟨⟨(R (R Z1118 u6 6) u54 54),(R Z5566 u106 106),(R (R Z1118 u6 6) u54 54),(R (R Z1118 u6 6) u54 54)⟩,⟨(R Z2082 u102 102),(R (R Z7445 u16 16) u80 80),(R Z2082 u102 102),(R Z2082 u102 102)⟩,Z3505,Z4844⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z5023 u102 102),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1393,(R (R (R Z5725 u39 39) u103 103) u106 106),Z1393,Z1393⟩,Z2435,Z3826⟩,⟨⟨Z519,(R (R Z5278 u102 102) u106 106),Z519,Z519⟩,⟨Z1604,(R (R Z6323 u16 16) u80 80),Z1604,Z1604⟩,(R u113 Z2719 113),Z4384⟩,⟨⟨Z903,(R (R (R Z5481 u39 39) u103 103) u106 106),Z903,Z903⟩,⟨Z1846,(R (R (R Z7306 u16 16) u80 80) u128 128),Z1846,Z1846⟩,(R u45 (R u29 Z3121 29) 45),Z4719⟩,⟨⟨Z1170,(R (R (R Z5600 u39 39) u90 90) u103 103),Z1170,Z1170⟩,⟨Z2209,(R (R (R Z7473 u16 16) u80 80) u128 128),Z2209,Z2209⟩,Z3568,(R Z4872 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4954,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1211,(R Z5638 u90 90),Z1211,Z1211⟩,⟨Z2251,(R Z7666 u128 128),Z2251,Z2251⟩,Z3633⟩,⟨⟨Z308,Z5217,Z308,Z308⟩,⟨(R u84 Z1456 84),(R (R Z5762 u39 39) u103 103),(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R u113 Z2513 113),(R (R Z4018 u39 39) u103 103)⟩,⟨⟨Z559,(R Z5418 u90 90),Z559,Z559⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6830,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2837 u103 103),Z4536⟩,⟨⟨(R u84 Z1024 84),Z5521,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R (R Z1920 u102 102) u103 103),Z7375,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,Z3339,Z4802⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4978,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1239 84),(R Z5674 u102 102),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u45 Z2299 45),Z7748,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3715⟩,⟨⟨Z359,(R (R Z5240 u90 90) u106 106),Z359,Z359⟩,⟨(R u93 Z1489 93),(R (R Z5798 u102 102) u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2590 49),Z4099⟩,⟨⟨(R u74 Z595 74),(R Z5439 u90 90),(R u74 Z595 74),(R u74 Z595 74)⟩,⟨Z1811,Z7066,Z1811,Z1811⟩,(R u118 Z2879 118),(R Z4606 u102 102)⟩,⟨⟨Z1042,Z5545,Z1042,Z1042⟩,⟨Z2048,(R (R Z7426 u16 16) u80 80),Z2048,Z2048⟩,Z3437,Z4825⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5003 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1333 u10 10) u58 58),(R Z5708 u102 102),(R (R Z1333 u10 10) u58 58),(R (R Z1333 u10 10) u58 58)⟩,(R u45 Z2385 45),Z3762⟩,⟨⟨Z406,(R (R Z5260 u39 39) u103 103),Z406,Z406⟩,⟨(R u29 Z1568 29),(R Z5839 u106 106),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u124 Z2659 124),Z4238⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z5463,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1828,Z7145,Z1828,Z1828⟩,(R Z3051 u121 121),(R Z4651 u106 106)⟩,⟨⟨(R u70 Z1133 70),Z5573,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2138,(R (R (R Z7452 u16 16) u80 80) u128 128),Z2138,Z2138⟩,Z3528,(R (R Z4851 u39 39) u103 103)⟩⟩,⟨⟨⟨Z185,(R (R Z5030 u39 39) u103 103),Z185,Z185⟩,⟨Z1408,(R (R Z5731 u39 39) u103 103),Z1408,Z1408⟩,Z2456,Z3857⟩,⟨⟨Z530,(R Z5284 u102 102),Z530,Z530⟩,⟨Z1628,(R Z6651 u128 128),Z1628,Z1628⟩,(R u118 (R (R Z2783 u102 102) u114 114) 118),Z4418⟩,⟨⟨(R Z959 u20 20),(R (R Z5487 u39 39) u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1850,Z7322,Z1850,Z1850⟩,Z3234,(R (R Z4743 u39 39) u103 103)⟩,⟨⟨Z1181,(R Z5607 u90 90),Z1181,Z1181⟩,⟨Z2217,(R (R Z7484 u16 16) u80 80),Z2217,Z2217⟩,Z3574,(R (R Z4879 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4959 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1221,(R Z5649 u90 90),Z1221,Z1221⟩,⟨Z2260,Z7688,Z2260,Z2260⟩,Z3654⟩,⟨⟨Z328,Z5223,Z328,Z328⟩,⟨(R u29 Z1468 29),(R Z5768 u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R (R (R u113 Z2521 113) u114 114) u121 121),Z4027⟩,⟨⟨Z563,Z5425,Z563,Z563⟩,⟨Z1730,Z6840,Z1730,Z1730⟩,Z2849,(R (R Z4559 u39 39) u103 103)⟩,⟨⟨(R u84 Z1030 84),Z5526,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R (R Z1947 u6 6) u54 54),(R (R Z7403 u16 16) u80 80),(R (R Z1947 u6 6) u54 54),(R (R Z1947 u6 6) u54 54)⟩,Z3357,(R Z4806 u106 106)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4985 u90 90),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1245 84),(R (R (R Z5680 u39 39) u103 103) u106 106),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u45 Z2305 45),Z7774,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3722⟩,⟨⟨(R (R Z374 u6 6) u16 16),(R Z5246 u90 90),(R (R Z374 u6 6) u16 16),(R (R Z374 u6 6) u16 16)⟩,⟨(R u29 Z1501 29),(R Z5806 u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2604 113),Z4207⟩,⟨⟨(R Z616 u80 80),(R (R Z5446 u39 39) u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1815,(R (R Z7075 u16 16) u80 80),Z1815,Z1815⟩,Z2999,(R (R (R Z4624 u39 39) u103 103) u106 106)⟩,⟨⟨(R u93 Z1070 93),(R (R Z5552 u102 102) u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2074,(R (R Z7432 u16 16) u80 80),Z2074,Z2074⟩,Z3464,(R (R Z4829 u90 90) u102 102)⟩⟩,⟨⟨⟨Z159,Z5007,Z159,Z159⟩,⟨Z1370,Z5713,Z1370,Z1370⟩,(R u45 Z2398 45),Z3773⟩,⟨⟨(R u65 Z446 65),Z5264,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1582 93),Z5853,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u124 Z2671 124),(R Z4319 u90 90)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5469,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1832,Z7156,Z1832,Z1832⟩,(R u124 Z3086 124),Z4675⟩,⟨⟨Z1148,Z5583,Z1148,Z1148⟩,⟨(R (R Z2160 u10 10) u58 58),(R (R Z7459 u16 16) u80 80),(R (R Z2160 u10 10) u58 58),(R (R Z2160 u10 10) u58 58)⟩,Z3534,(R Z4859 u102 102)⟩⟩,⟨⟨⟨Z194,(R Z5038 u106 106),Z194,Z194⟩,⟨Z1412,(R Z5737 u106 106),Z1412,Z1412⟩,(R Z2460 u16 16),Z3875⟩,⟨⟨Z541,(R (R Z5288 u39 39) u103 103),Z541,Z541⟩,⟨(R Z1632 u16 16),Z6771,(R Z1632 u16 16),(R Z1632 u16 16)⟩,Z2796,(R (R Z4483 u39 39) u103 103)⟩,⟨⟨(R u84 Z969 84),Z5495,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1854,Z7341,Z1854,Z1854⟩,(R (R Z3260 u125 125) u128 128),Z4769⟩,⟨⟨Z1195,(R (R Z5619 u90 90) u102 102),Z1195,Z1195⟩,⟨Z2235,Z7537,Z2235,Z2235⟩,Z3589,Z4894⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4966 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1230,(R Z5656 u106 106),Z1230,Z1230⟩,⟨Z2277,Z7706,Z2277,Z2277⟩,Z3675⟩,⟨⟨Z340,Z5229,Z340,Z340⟩,⟨(R u29 Z1472 29),Z5779,(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R (R Z2548 u54 54) u58 58),Z4046⟩,⟨⟨Z574,(R Z5431 u90 90),Z574,Z574⟩,⟨Z1737,Z6849,Z1737,Z1737⟩,Z2859,Z4572⟩,⟨⟨(R u84 Z1034 84),(R Z5533 u102 102),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z2030,(R (R Z7411 u16 16) u80 80),Z2030,Z2030⟩,Z3385,(R Z4813 u90 90)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4993 u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1254,(R (R Z5686 u39 39) u103 103),Z1254,Z1254⟩,⟨(R u45 Z2312 45),(R Z7802 u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3737⟩,⟨⟨(R u70 Z382 70),(R (R Z5250 u39 39) u103 103),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u29 Z1554 29),(R (R (R Z5819 u39 39) u103 103) u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2615 113),(R Z4219 u102 102)⟩,⟨⟨(R Z745 u16 16),Z5450,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1820,(R Z7094 u128 128),Z1820,Z1820⟩,(R Z3023 u60 60),(R (R Z4631 u39 39) u103 103)⟩,⟨⟨Z1091,(R (R Z5560 u39 39) u103 103),Z1091,Z1091⟩,⟨(R (R Z2078 u102 102) u103 103),(R (R Z7436 u16 16) u80 80),(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,Z3489,Z4838⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5017,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1381,(R Z5719 u102 102),Z1381,Z1381⟩,(R u109 Z2420 109),Z3799⟩,⟨⟨Z512,Z5271,Z512,Z512⟩,⟨(R u93 Z1592 93),(R (R Z6311 u16 16) u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R Z2705 u54 54),Z4352⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5475 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1837,(R (R Z7299 u16 16) u80 80),Z1837,Z1837⟩,(R u124 (R u122 Z3093 122) 124),Z4694⟩,⟨⟨Z1161,(R Z5593 u90 90),Z1161,Z1161⟩,⟨Z2197,(R (R Z7466 u16 16) u80 80),Z2197,Z2197⟩,Z3547,Z4867⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z5047,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1419,Z5743,Z1419,Z1419⟩,(R (R (R Z2484 u80 80) u110 110) u128 128),Z3883⟩,⟨⟨Z545,(R Z5294 u106 106),Z545,Z545⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z6783 u16 16) u80 80),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,Z2818,Z4496⟩,⟨⟨Z980,Z5505,Z980,Z980⟩,⟨Z1862,Z7354,Z1862,Z1862⟩,Z3273,(R Z4775 u102 102)⟩,⟨⟨Z1199,(R (R (R (R Z5625 u39 39) u90 90) u103 103) u106 106),Z1199,Z1199⟩,⟨Z2240,Z7598,Z2240,Z2240⟩,Z3613,Z4923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4933,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1205,(R (R Z5633 u90 90) u106 106),Z1205,Z1205⟩,⟨Z2246,Z7653,Z2246,Z2246⟩,Z3618⟩,⟨⟨(R u78 (R u70 Z287 70) 78),(R Z5213 u102 102),(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨(R u84 Z1447 84),(R Z5757 u102 102),(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u49 Z2502 49),Z4006⟩,⟨⟨Z551,Z5303,Z551,Z551⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6791 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2834 u103 103),(R Z4527 u106 106)⟩,⟨⟨(R u84 Z1021 84),(R Z5516 u90 90),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1870,Z7364,Z1870,Z1870⟩,Z3325,Z4799⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4972 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1236,Z5666,Z1236,Z1236⟩,⟨(R Z2290 u106 106),Z7741,(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3710⟩,⟨⟨(R Z350 u103 103),(R Z5236 u90 90),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u29 Z1477 29),(R (R (R Z5792 u39 39) u102 102) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2586 49),(R (R Z4091 u39 39) u103 103)⟩,⟨⟨(R (R Z591 u10 10) u16 16),(R (R Z5436 u90 90) u106 106),(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,⟨Z1789,(R (R Z7053 u16 16) u80 80),Z1789,Z1789⟩,Z2872,(R (R Z4595 u102 102) u106 106)⟩,⟨⟨(R u84 Z1039 84),Z5538,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z2045,(R (R Z7423 u16 16) u80 80),Z2045,Z2045⟩,Z3430,(R Z4819 u106 106)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4998,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1304 u90 90) u121 121),Z5698,(R (R Z1304 u90 90) u121 121),(R (R Z1304 u90 90) u121 121)⟩,(R u45 Z2334 45),Z3759⟩,⟨⟨(R u70 Z395 70),Z5257,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R u29 Z1565 29),(R (R Z5828 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R (R Z2652 u20 20) u60 60),Z4231⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z5458,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1825,Z7138,Z1825,Z1825⟩,(R u124 Z3034 124),(R (R Z4646 u39 39) u103 103)⟩,⟨⟨(R (R Z1119 u6 6) u54 54),(R Z5568 u106 106),(R (R Z1119 u6 6) u54 54),(R (R Z1119 u6 6) u54 54)⟩,⟨(R u45 Z2084 45),(R (R Z7446 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3506,Z4848⟩⟩,⟨⟨⟨Z176,(R Z5025 u102 102),Z176,Z176⟩,⟨Z1401,(R (R Z5726 u39 39) u103 103),Z1401,Z1401⟩,Z2443,Z3829⟩,⟨⟨Z522,(R Z5279 u102 102),Z522,Z522⟩,⟨Z1606,(R (R Z6341 u16 16) u80 80),Z1606,Z1606⟩,(R u126 (R u118 Z2762 118) 126),(R (R Z4390 u39 39) u103 103)⟩,⟨⟨(R Z906 u20 20),(R (R Z5482 u39 39) u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1847,Z7311,Z1847,Z1847⟩,(R u45 (R u29 Z3125 29) 45),(R Z4738 u90 90)⟩,⟨⟨Z1172,(R Z5602 u90 90),Z1172,Z1172⟩,⟨Z2210,(R (R Z7475 u16 16) u80 80),Z2210,Z2210⟩,Z3569,(R Z4875 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4955,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1215,(R Z5642 u90 90),Z1215,Z1215⟩,⟨Z2253,Z7667,Z2253,Z2253⟩,Z3642⟩,⟨⟨Z314,Z5218,Z314,Z314⟩,⟨(R u124 (R u84 Z1457 84) 124),(R (R Z5763 u39 39) u103 103),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,(R u113 Z2514 113),(R (R Z4019 u39 39) u103 103)⟩,⟨⟨Z560,(R Z5422 u102 102),Z560,Z560⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6831,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2838 u103 103),Z4538⟩,⟨⟨(R u84 Z1025 84),(R Z5523 u102 102),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1925,Z7377,Z1925,Z1925⟩,Z3351,Z4803⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4979 u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1241,(R Z5675 u102 102),Z1241,Z1241⟩,⟨(R u45 Z2302 45),Z7752,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3716⟩,⟨⟨Z360,(R Z5241 u90 90),Z360,Z360⟩,⟨(R u93 Z1490 93),(R (R Z5801 u102 102) u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2591 49),Z4107⟩,⟨⟨Z600,(R Z5442 u90 90),Z600,Z600⟩,⟨(R Z1812 u103 103),(R (R Z7069 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u118 Z2882 118),(R Z4619 u102 102)⟩,⟨⟨(R u29 Z1044 29),Z5547,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2049,(R (R Z7427 u16 16) u80 80),Z2049,Z2049⟩,Z3460,(R Z4826 u90 90)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5004 u39 39) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1362,(R (R Z5709 u39 39) u103 103),Z1362,Z1362⟩,(R u45 Z2386 45),Z3763⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z5261 u106 106),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u29 Z1569 29),(R Z5842 u106 106),(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2660,Z4239⟩,⟨⟨(R Z776 u77 77),(R Z5464 u102 102),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1829,Z7146,Z1829,Z1829⟩,(R u124 (R u122 Z3080 122) 124),(R Z4655 u106 106)⟩,⟨⟨(R u118 Z1134 118),Z5576,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R Z2157 u58 58),(R (R Z7453 u16 16) u80 80),(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3530,(R Z4852 u106 106)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z5031 u39 39) u103 103),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1409,(R Z5732 u106 106),Z1409,Z1409⟩,(R Z2457 u16 16),Z3861⟩,⟨⟨Z531,(R (R (R Z5285 u39 39) u103 103) u106 106),Z531,Z531⟩,⟨(R Z1629 u16 16),(R (R Z6733 u16 16) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,Z2787,(R Z4432 u90 90)⟩,⟨⟨(R Z960 u20 20),(R Z5488 u106 106),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1851,Z7325,Z1851,Z1851⟩,Z3235,(R Z4744 u106 106)⟩,⟨⟨Z1184,(R (R (R Z5609 u39 39) u90 90) u103 103),Z1184,Z1184⟩,⟨Z2220,(R (R (R Z7485 u16 16) u80 80) u128 128),Z2220,Z2220⟩,Z3575,(R (R Z4882 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4960,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1226 u20 20),Z5653,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u124 Z2274 124),Z7689,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3671⟩,⟨⟨Z331,Z5224,Z331,Z331⟩,⟨(R u29 Z1469 29),(R Z5770 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u49 Z2525 49),Z4030⟩,⟨⟨Z564,Z5426,Z564,Z564⟩,⟨Z1731,Z6841,Z1731,Z1731⟩,Z2850,(R (R Z4560 u39 39) u103 103)⟩,⟨⟨(R u84 Z1031 84),Z5527,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R (R Z1948 u6 6) u54 54),(R (R Z7404 u16 16) u80 80),(R (R Z1948 u6 6) u54 54),(R (R Z1948 u6 6) u54 54)⟩,Z3359,Z4808⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4987 u90 90),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1246 84),(R (R Z5681 u39 39) u103 103),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨(R u45 Z2306 45),Z7776,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3724⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z5247,(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨(R u29 Z1502 29),(R Z5807 u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2612 113),Z4210⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5447 u106 106),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1817 u103 103),(R (R Z7078 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z3011,(R (R Z4627 u39 39) u103 103)⟩,⟨⟨(R u93 Z1077 93),(R Z5553 u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2075,(R (R (R Z7433 u16 16) u80 80) u128 128),Z2075,Z2075⟩,Z3465,(R (R (R Z4830 u39 39) u90 90) u103 103)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5008,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1374,Z5716,Z1374,Z1374⟩,(R u109 Z2409 109),Z3780⟩,⟨⟨(R u65 Z447 65),Z5267,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1583 93),Z5859,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u124 (R u84 Z2672 84) 124),Z4326⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5472,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1833,(R Z7162 u128 128),Z1833,Z1833⟩,(R u124 Z3087 124),Z4676⟩,⟨⟨Z1154,(R (R Z5589 u90 90) u102 102),Z1154,Z1154⟩,⟨(R (R Z2161 u10 10) u58 58),(R (R (R Z7460 u16 16) u80 80) u128 128),(R (R Z2161 u10 10) u58 58),(R (R Z2161 u10 10) u58 58)⟩,Z3536,(R (R Z4860 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5041 u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1413,Z5738,Z1413,Z1413⟩,(R Z2461 u16 16),Z3880⟩,⟨⟨Z542,(R (R Z5291 u39 39) u103 103),Z542,Z542⟩,⟨Z1637,Z6772,Z1637,Z1637⟩,Z2802,(R (R Z4484 u39 39) u103 103)⟩,⟨⟨(R u84 Z970 84),Z5498,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1856,Z7344,Z1856,Z1856⟩,(R (R Z3261 u125 125) u128 128),Z4770⟩,⟨⟨Z1196,(R (R Z5620 u90 90) u102 102),Z1196,Z1196⟩,⟨Z2236,Z7550,Z2236,Z2236⟩,Z3591,Z4897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4967,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1232 84),Z5657,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u124 Z2278 124),Z7733,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3677⟩,⟨⟨Z343,Z5230,Z343,Z343⟩,⟨(R u29 Z1473 29),Z5785,(R u29 Z1473 29),(R u29 Z1473 29)⟩,Z2575,Z4055⟩,⟨⟨Z575,(R Z5432 u90 90),Z575,Z575⟩,⟨(R (R (R Z1762 u66 66) u106 106) u114 114),Z6850,(R (R (R Z1762 u66 66) u106 106) u114 114),(R (R (R Z1762 u66 66) u106 106) u114 114)⟩,(R Z2864 u54 54),Z4587⟩,⟨⟨(R u84 Z1035 84),(R (R Z5534 u39 39) u103 103),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z2041,(R (R Z7415 u16 16) u80 80),Z2041,Z2041⟩,Z3388,Z4815⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4994 u39 39) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1255 29),(R Z5688 u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2318 109),Z7821,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3738⟩,⟨⟨(R u70 Z383 70),(R Z5251 u106 106),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u29 Z1555 29),(R (R (R Z5822 u39 39) u103 103) u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2616 113),(R (R Z4222 u39 39) u103 103)⟩,⟨⟨(R Z746 u16 16),Z5453,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1821,Z7114,Z1821,Z1821⟩,(R u124 Z3030 124),(R (R Z4632 u39 39) u103 103)⟩,⟨⟨Z1095,(R (R Z5561 u39 39) u103 103),Z1095,Z1095⟩,⟨(R (R Z2079 u102 102) u103 103),(R (R Z7442 u16 16) u80 80),(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,Z3495,Z4839⟩⟩,⟨⟨⟨(R Z167 u20 20),Z5020,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1382,(R Z5720 u102 102),Z1382,Z1382⟩,(R u109 Z2421 109),Z3800⟩,⟨⟨Z513,Z5273,Z513,Z513⟩,⟨(R u93 Z1593 93),(R (R Z6313 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u118 (R u113 Z2708 113) 118),Z4354⟩,⟨⟨Z883,(R Z5476 u102 102),Z883,Z883⟩,⟨Z1838,(R (R Z7300 u16 16) u80 80),Z1838,Z1838⟩,(R u124 (R u122 Z3094 122) 124),Z4696⟩,⟨⟨Z1164,(R Z5594 u90 90),Z1164,Z1164⟩,⟨Z2198,(R (R (R Z7467 u16 16) u80 80) u128 128),Z2198,Z2198⟩,Z3563,(R (R (R Z4868 u39 39) u102 102) u103 103)⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z5053,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1425,Z5746,Z1425,Z1425⟩,(R (R (R Z2485 u80 80) u110 110) u128 128),Z3885⟩,⟨⟨Z546,(R Z5297 u106 106),Z546,Z546⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R Z6784 u16 16) u80 80),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,Z2820,(R (R Z4521 u39 39) u103 103)⟩,⟨⟨Z988,(R Z5510 u90 90),Z988,Z988⟩,⟨Z1865,Z7355,Z1865,Z1865⟩,Z3274,(R (R Z4776 u39 39) u103 103)⟩,⟨⟨Z1200,(R (R (R Z5626 u39 39) u90 90) u103 103),Z1200,Z1200⟩,⟨Z2241,Z7616,Z2241,Z2241⟩,Z3614,(R Z4924 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4936,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1209,(R (R Z5634 u90 90) u106 106),Z1209,Z1209⟩,⟨Z2247,Z7654,Z2247,Z2247⟩,Z3619⟩,⟨⟨(R (R u70 (R Z296 u66 66) 70) u102 102),(R (R Z5214 u39 39) u103 103),(R (R u70 (R Z296 u66 66) 70) u102 102),(R (R u70 (R Z296 u66 66) 70) u102 102)⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z5760 u102 102),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,(R u49 Z2505 49),Z4007⟩,⟨⟨Z555,Z5306,Z555,Z555⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2835,Z4531⟩,⟨⟨(R u84 Z1022 84),(R Z5517 u90 90),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u45 Z1879 45),Z7370,(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z3333,(R Z4800 u90 90)⟩⟩,⟨⟨⟨Z88,Z4973,Z88,Z88⟩,⟨Z1237,(R (R (R Z5672 u39 39) u102 102) u103 103),Z1237,Z1237⟩,⟨(R u45 Z2297 45),Z7742,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3712⟩,⟨⟨(R Z351 u103 103),(R (R Z5238 u90 90) u102 102),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u29 Z1478 29),(R (R (R Z5795 u39 39) u102 102) u103 103),(R u29 Z1478 29),(R u29 Z1478 29)⟩,(R u49 Z2587 49),(R (R Z4092 u39 39) u103 103)⟩,⟨⟨(R u74 Z593 74),(R Z5437 u90 90),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1799,Z7059,Z1799,Z1799⟩,Z2876,(R Z4599 u102 102)⟩,⟨⟨(R u84 Z1040 84),Z5541,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z2046,(R (R Z7424 u16 16) u80 80),Z2046,Z2046⟩,Z3433,Z4821⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5001,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1309,Z5701,Z1309,Z1309⟩,Z2382,Z3760⟩,⟨⟨Z398,Z5258,Z398,Z398⟩,⟨(R u29 Z1566 29),(R (R Z5831 u39 39) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R (R Z2653 u20 20) u60 60),Z4235⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z5459,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1826,Z7139,Z1826,Z1826⟩,(R u124 Z3035 124),(R (R Z4647 u39 39) u103 103)⟩,⟨⟨(R (R Z1121 u6 6) u54 54),(R Z5571 u106 106),(R (R Z1121 u6 6) u54 54),(R (R Z1121 u6 6) u54 54)⟩,⟨(R u109 Z2122 109),(R (R Z7447 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3524,Z4849⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z5028 u102 102),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1402,(R (R Z5727 u39 39) u103 103),Z1402,Z1402⟩,Z2447,Z3830⟩,⟨⟨Z525,(R Z5280 u102 102),Z525,Z525⟩,⟨Z1624,(R (R Z6343 u16 16) u80 80),Z1624,Z1624⟩,(R u126 (R u118 Z2769 118) 126),(R (R Z4392 u39 39) u103 103)⟩,⟨⟨(R (R (R Z934 u66 66) u90 90) u114 114),(R (R Z5483 u39 39) u103 103),(R (R (R Z934 u66 66) u90 90) u114 114),(R (R (R Z934 u66 66) u90 90) u114 114)⟩,⟨Z1848,Z7313,Z1848,Z1848⟩,Z3211,Z4740⟩,⟨⟨Z1178,(R Z5603 u90 90),Z1178,Z1178⟩,⟨Z2211,(R (R Z7477 u16 16) u80 80),Z2211,Z2211⟩,Z3570,(R (R Z4877 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4957 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1216,(R Z5643 u90 90),Z1216,Z1216⟩,⟨Z2255,Z7671,Z2255,Z2255⟩,Z3649⟩,⟨⟨Z317,Z5221,Z317,Z317⟩,⟨(R u124 Z1458 124),(R (R Z5764 u39 39) u103 103),(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u113 Z2516 113),(R (R Z4020 u39 39) u103 103)⟩,⟨⟨Z561,(R (R Z5423 u39 39) u103 103),Z561,Z561⟩,⟨Z1723,Z6833,Z1723,Z1723⟩,Z2840,Z4550⟩,⟨⟨(R u84 Z1027 84),(R (R Z5524 u39 39) u103 103),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1945 u54 54),(R Z7382 u128 128),(R Z1945 u54 54),(R Z1945 u54 54)⟩,Z3352,(R Z4804 u102 102)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4982 u90 90) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1242,(R Z5676 u102 102),Z1242,Z1242⟩,⟨(R u45 Z2303 45),Z7769,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3718⟩,⟨⟨Z363,(R Z5242 u90 90),Z363,Z363⟩,⟨(R u93 Z1493 93),(R Z5802 u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2602 113),Z4119⟩,⟨⟨(R u74 Z606 74),Z5443,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R Z1813 u103 103),(R (R Z7070 u16 16) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R Z2891 u128 128),(R (R (R Z4622 u39 39) u103 103) u106 106)⟩,⟨⟨(R u29 Z1050 29),Z5550,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2050,(R (R Z7428 u16 16) u80 80),Z2050,Z2050⟩,Z3462,(R Z4827 u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5005 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1368,(R Z5710 u106 106),Z1368,Z1368⟩,(R u45 Z2394 45),Z3764⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z5262,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u93 Z1580 93),(R Z5843 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u124 Z2662 124),Z4250⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5465 u39 39) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1830,(R Z7151 u128 128),Z1830,Z1830⟩,(R u124 (R u122 Z3081 122) 124),(R Z4659 u106 106)⟩,⟨⟨(R u118 (R u70 Z1137 70) 118),Z5577,(R u118 (R u70 Z1137 70) 118),(R u118 (R u70 Z1137 70) 118)⟩,⟨(R Z2158 u10 10),(R (R Z7454 u16 16) u80 80),(R Z2158 u10 10),(R Z2158 u10 10)⟩,Z3531,Z4854⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z5032 u39 39) u103 103),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1410,(R Z5733 u106 106),Z1410,Z1410⟩,(R Z2458 u16 16),Z3866⟩,⟨⟨Z538,(R (R Z5286 u39 39) u103 103),Z538,Z538⟩,⟨(R Z1630 u16 16),Z6769,(R Z1630 u16 16),(R Z1630 u16 16)⟩,Z2789,(R Z4452 u90 90)⟩,⟨⟨(R u84 Z967 84),(R Z5489 u106 106),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1852,Z7334,Z1852,Z1852⟩,(R (R Z3258 u125 125) u128 128),Z4747⟩,⟨⟨Z1192,(R (R (R (R Z5617 u39 39) u90 90) u102 102) u103 103),Z1192,Z1192⟩,⟨Z2224,(R (R (R Z7488 u16 16) u80 80) u128 128),Z2224,Z2224⟩,Z3578,(R Z4885 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4962,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1228 84),(R Z5654 u102 102),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2275,Z7691,Z2275,Z2275⟩,Z3672⟩,⟨⟨Z332,(R Z5226 u102 102),Z332,Z332⟩,⟨(R u29 Z1470 29),(R Z5773 u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u49 Z2526 49),Z4034⟩,⟨⟨Z565,Z5427,Z565,Z565⟩,⟨Z1735,Z6842,Z1735,Z1735⟩,Z2857,(R Z4563 u106 106)⟩,⟨⟨(R u84 Z1032 84),Z5531,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R (R Z1949 u6 6) u54 54),(R (R Z7409 u16 16) u80 80),(R (R Z1949 u6 6) u54 54),(R (R Z1949 u6 6) u54 54)⟩,Z3370,Z4809⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4990 u90 90),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1247,(R (R Z5682 u39 39) u103 103),Z1247,Z1247⟩,⟨(R u45 Z2308 45),Z7785,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3733⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z5248,(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨(R u29 Z1505 29),(R Z5813 u102 102),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2613 113),Z4215⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5448,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1818,(R (R Z7080 u16 16) u80 80),Z1818,Z1818⟩,Z3018,(R (R Z4628 u39 39) u103 103)⟩,⟨⟨(R u93 Z1082 93),(R Z5558 u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2076,(R (R Z7434 u16 16) u80 80),Z2076,Z2076⟩,Z3467,(R Z4834 u90 90)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5011,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1375,(R (R (R Z5717 u39 39) u102 102) u103 103),Z1375,Z1375⟩,(R u109 Z2411 109),Z3793⟩,⟨⟨(R u78 (R u74 Z486 74) 78),(R Z5268 u102 102),(R u78 (R u74 Z486 74) 78),(R u78 (R u74 Z486 74) 78)⟩,⟨(R u93 Z1590 93),Z5865,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u84 Z2673 84),Z4332⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5473 u39 39) u102 102) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1834,(R (R Z7296 u16 16) u80 80),Z1834,Z1834⟩,(R u124 Z3088 124),Z4679⟩,⟨⟨Z1155,(R (R (R Z5590 u39 39) u90 90) u103 103),Z1155,Z1155⟩,⟨(R (R Z2162 u10 10) u58 58),(R (R Z7461 u16 16) u80 80),(R (R Z2162 u10 10) u58 58),(R (R Z2162 u10 10) u58 58)⟩,Z3540,Z4863⟩⟩,⟨⟨⟨(R Z218 u6 6),Z5043,(R Z218 u6 6),(R Z218 u6 6)⟩,⟨Z1414,Z5739,Z1414,Z1414⟩,Z2466,Z3881⟩,⟨⟨Z543,(R Z5292 u106 106),Z543,Z543⟩,⟨(R (R Z1653 u80 80) u94 94),Z6773,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,Z2805,(R Z4487 u106 106)⟩,⟨⟨(R u84 Z971 84),Z5499,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1857,Z7345,Z1857,Z1857⟩,(R Z3263 u125 125),Z4772⟩,⟨⟨Z1197,(R (R Z5621 u90 90) u102 102),Z1197,Z1197⟩,⟨Z2238,Z7588,Z2238,Z2238⟩,Z3595,Z4900⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4968,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u84 Z1233 84),Z5658,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u124 Z2285 124),Z7734,(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3679⟩,⟨⟨Z347,Z5231,Z347,Z347⟩,⟨(R u29 Z1474 29),(R (R (R (R Z5789 u39 39) u102 102) u103 103) u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2576 49),Z4063⟩,⟨⟨Z585,(R Z5433 u90 90),Z585,Z585⟩,⟨(R (R (R (R Z1763 u66 66) u102 102) u106 106) u114 114),Z6857,(R (R (R (R Z1763 u66 66) u102 102) u106 106) u114 114),(R (R (R (R Z1763 u66 66) u102 102) u106 106) u114 114)⟩,(R u118 Z2867 118),Z4588⟩,⟨⟨(R u84 Z1036 84),(R Z5535 u106 106),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z2042,(R (R Z7416 u16 16) u80 80),Z2042,Z2042⟩,Z3390,Z4816⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4995 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1260 29),Z5693,(R u29 Z1260 29),(R u29 Z1260 29)⟩,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),Z3741⟩,⟨⟨Z386,Z5252,Z386,Z386⟩,⟨(R u29 Z1556 29),(R (R Z5823 u39 39) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2617 113),(R (R Z4223 u39 39) u103 103)⟩,⟨⟨(R Z747 u16 16),(R Z5455 u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1822,(R Z7117 u128 128),Z1822,Z1822⟩,(R u124 Z3031 124),(R (R Z4634 u39 39) u103 103)⟩,⟨⟨Z1096,(R (R Z5562 u39 39) u103 103),Z1096,Z1096⟩,⟨(R (R Z2080 u102 102) u103 103),(R (R (R Z7443 u16 16) u80 80) u128 128),(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,Z3498,(R Z4840 u102 102)⟩⟩,⟨⟨⟨Z172,(R (R (R Z5021 u39 39) u102 102) u103 103),Z172,Z172⟩,⟨Z1383,(R Z5721 u102 102),Z1383,Z1383⟩,(R u109 Z2424 109),Z3803⟩,⟨⟨Z517,Z5276,Z517,Z517⟩,⟨(R u93 Z1594 93),(R (R Z6315 u16 16) u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u118 (R u113 Z2713 113) 118),Z4355⟩,⟨⟨Z900,(R Z5477 u102 102),Z900,Z900⟩,⟨Z1840,(R (R Z7303 u16 16) u80 80),Z1840,Z1840⟩,(R u124 Z3098 124),Z4707⟩,⟨⟨Z1167,(R Z5597 u90 90),Z1167,Z1167⟩,⟨Z2199,(R (R Z7468 u16 16) u80 80),Z2199,Z2199⟩,Z3564,(R (R Z4869 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u78 (R u70 Z275 70) 78),Z5208,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨(R u84 Z1444 84),Z5749,(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R (R (R Z2487 u80 80) u110 110) u128 128),Z3886⟩,⟨⟨Z547,Z5298,Z547,Z547⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6785 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2822,(R (R Z4522 u39 39) u103 103)⟩,⟨⟨(R u84 Z1018 84),(R (R Z5512 u90 90) u102 102),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1866,Z7356,Z1866,Z1866⟩,Z3284,Z4779⟩,⟨⟨Z1201,(R (R (R Z5627 u39 39) u90 90) u103 103),Z1201,Z1201⟩,⟨Z2242,Z7643,Z2242,Z2242⟩,Z3615,Z4925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4953 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1210,(R (R Z5637 u90 90) u106 106),Z1210,Z1210⟩,⟨Z2249,Z7658,Z2249,Z2249⟩,Z3620⟩,⟨⟨Z300,Z5216,Z300,Z300⟩,⟨(R u124 Z1449 124),(R (R (R Z5761 u39 39) u103 103) u106 106),(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u113 Z2511 113),Z4011⟩,⟨⟨Z556,Z5309,Z556,Z556⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6829,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2836 u103 103),Z4533⟩,⟨⟨(R u84 Z1023 84),(R Z5520 u90 90),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u45 Z1880 45),Z7371,(R u45 Z1880 45),(R u45 Z1880 45)⟩,Z3335,Z4801⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4975,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1238 84),(R (R Z5673 u102 102) u106 106),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u45 Z2298 45),(R Z7747 u128 128),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3713⟩,⟨⟨Z353,(R (R (R Z5239 u39 39) u90 90) u103 103),Z353,Z353⟩,⟨(R u29 Z1483 29),(R (R Z5796 u102 102) u106 106),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u49 Z2588 49),(R Z4095 u106 106)⟩,⟨⟨(R u74 Z594 74),(R Z5438 u90 90),(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1800,Z7061,Z1800,Z1800⟩,(R u118 Z2878 118),(R Z4603 u102 102)⟩,⟨⟨(R u84 Z1041 84),(R (R Z5543 u39 39) u103 103),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z2047,(R (R Z7425 u16 16) u80 80),Z2047,Z2047⟩,Z3434,Z4822⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5002,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1330 u10 10) u58 58),Z5704,(R (R Z1330 u10 10) u58 58),(R (R Z1330 u10 10) u58 58)⟩,(R u45 Z2383 45),Z3761⟩,⟨⟨(R Z404 u80 80),(R Z5259 u102 102),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z5834 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R (R Z2654 u20 20) u60 60),Z4236⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z5460,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1827,Z7143,Z1827,Z1827⟩,Z3044,(R (R Z4648 u39 39) u103 103)⟩,⟨⟨(R u118 (R u70 Z1131 70) 118),Z5572,(R u118 (R u70 Z1131 70) 118),(R u118 (R u70 Z1131 70) 118)⟩,⟨(R (R Z2133 u106 106) u121 121),(R (R Z7451 u16 16) u80 80),(R (R Z2133 u106 106) u121 121),(R (R Z2133 u106 106) u121 121)⟩,Z3527,(R Z4850 u102 102)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R (R Z5029 u39 39) u103 103) u106 106),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1407,(R (R Z5728 u39 39) u103 103),Z1407,Z1407⟩,Z2452,Z3854⟩,⟨⟨Z529,(R Z5281 u102 102),Z529,Z529⟩,⟨(R Z1627 u16 16),Z6541,(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u126 (R u118 Z2775 118) 126),Z4406⟩,⟨⟨Z936,(R (R Z5484 u39 39) u103 103),Z936,Z936⟩,⟨Z1849,Z7318,Z1849,Z1849⟩,Z3233,Z4741⟩,⟨⟨Z1180,(R Z5604 u90 90),Z1180,Z1180⟩,⟨Z2212,(R (R (R Z7478 u16 16) u80 80) u128 128),Z2212,Z2212⟩,Z3572,(R (R Z4878 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4958 u39 39) u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1217,(R Z5646 u90 90),Z1217,Z1217⟩,⟨Z2257,(R Z7684 u128 128),Z2257,Z2257⟩,Z3651⟩,⟨⟨(R Z323 u39 39),(R Z5222 u90 90),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R Z5767 u39 39) u103 103),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,(R u113 Z2517 113),(R Z4023 u106 106)⟩,⟨⟨Z562,(R Z5424 u106 106),Z562,Z562⟩,⟨Z1729,Z6839,Z1729,Z1729⟩,Z2847,(R Z4555 u102 102)⟩,⟨⟨(R u84 Z1029 84),(R Z5525 u106 106),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1946 u6 6),Z7386,(R Z1946 u6 6),(R Z1946 u6 6)⟩,Z3353,(R (R Z4805 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z4983 u39 39) u90 90) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1244 84),(R Z5679 u102 102),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u45 Z2304 45),Z7770,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3719⟩,⟨⟨Z372,(R Z5243 u90 90),Z372,Z372⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R Z5803 u102 102),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125)⟩,(R u113 Z2603 113),(R Z4203 u90 90)⟩,⟨⟨Z611,(R Z5445 u102 102),Z611,Z611⟩,⟨(R Z1814 u103 103),(R (R Z7074 u16 16) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u49 Z2913 49),(R (R (R Z4623 u39 39) u103 103) u106 106)⟩,⟨⟨Z1065,(R (R (R Z5551 u39 39) u102 102) u103 103),Z1065,Z1065⟩,⟨Z2073,(R (R Z7430 u16 16) u80 80),Z2073,Z2073⟩,Z3463,(R Z4828 u90 90)⟩⟩,⟨⟨⟨Z141,Z5006,Z141,Z141⟩,⟨Z1369,Z5711,Z1369,Z1369⟩,(R u45 Z2395 45),Z3767⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5263,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u93 Z1581 93),(R Z5849 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u124 (R u84 Z2663 84) 124),Z4251⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5467,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1831,Z7152,Z1831,Z1831⟩,(R u124 (R u122 Z3082 122) 124),(R Z4671 u106 106)⟩,⟨⟨(R u118 (R u70 Z1140 70) 118),Z5580,(R u118 (R u70 Z1140 70) 118),(R u118 (R u70 Z1140 70) 118)⟩,⟨(R (R Z2159 u10 10) u58 58),(R (R Z7455 u16 16) u80 80),(R (R Z2159 u10 10) u58 58),(R (R Z2159 u10 10) u58 58)⟩,Z3533,Z4855⟩⟩,⟨⟨⟨(R Z189 u66 66),(R (R Z5035 u39 39) u103 103),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1411,(R Z5734 u106 106),Z1411,Z1411⟩,(R Z2459 u16 16),Z3868⟩,⟨⟨Z539,(R (R Z5287 u39 39) u103 103),Z539,Z539⟩,⟨(R Z1631 u16 16),Z6770,(R Z1631 u16 16),(R Z1631 u16 16)⟩,Z2792,Z4476⟩,⟨⟨(R u84 Z968 84),Z5494,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1853,Z7336,Z1853,Z1853⟩,(R (R Z3259 u125 125) u128 128),Z4750⟩,⟨⟨Z1193,(R (R (R Z5618 u90 90) u102 102) u106 106),Z1193,Z1193⟩,⟨Z2233,Z7532,Z2233,Z2233⟩,Z3579,(R Z4888 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4965,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1229,(R (R Z5655 u39 39) u103 103),Z1229,Z1229⟩,⟨(R u124 Z2276 124),Z7698,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3674⟩,⟨⟨Z334,(R (R Z5227 u39 39) u103 103),Z334,Z334⟩,⟨(R u29 Z1471 29),Z5775,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u49 Z2532 49),Z4035⟩,⟨⟨Z573,Z5430,Z573,Z573⟩,⟨Z1736,Z6848,Z1736,Z1736⟩,Z2858,Z4567⟩,⟨⟨(R u84 Z1033 84),Z5532,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R (R Z1950 u6 6) u54 54),(R (R (R Z7410 u16 16) u80 80) u128 128),(R (R Z1950 u6 6) u54 54),(R (R Z1950 u6 6) u54 54)⟩,Z3384,Z4812⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4991,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1251,(R (R Z5683 u39 39) u103 103),Z1251,Z1251⟩,⟨(R u45 Z2310 45),Z7801,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3735⟩,⟨⟨(R u70 Z380 70),(R Z5249 u102 102),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1553,(R (R (R Z5817 u39 39) u103 103) u106 106),Z1553,Z1553⟩,(R u113 Z2614 113),Z4216⟩,⟨⟨Z724,Z5449,Z724,Z724⟩,⟨Z1819,(R (R (R Z7081 u16 16) u80 80) u128 128),Z1819,Z1819⟩,(R Z3020 u60 60),(R (R Z4630 u39 39) u103 103)⟩,⟨⟨(R u93 Z1083 93),(R (R (R Z5559 u39 39) u103 103) u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z2077 u102 102) u103 103),(R (R Z7435 u16 16) u80 80),(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,Z3488,(R Z4837 u90 90)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5013 u39 39) u103 103),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1380,(R (R Z5718 u102 102) u106 106),Z1380,Z1380⟩,(R u109 Z2412 109),Z3794⟩,⟨⟨(R (R (R u74 (R Z509 u66 66) 74) u90 90) u106 106),(R (R Z5269 u39 39) u103 103),(R (R (R u74 (R Z509 u66 66) 74) u90 90) u106 106),(R (R (R u74 (R Z509 u66 66) 74) u90 90) u106 106)⟩,⟨(R u93 Z1591 93),(R (R Z6309 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u124 (R u84 Z2674 84) 124),(R (R Z4338 u39 39) u103 103)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5474 u102 102) u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1835,(R (R Z7298 u16 16) u80 80),Z1835,Z1835⟩,(R u124 (R u122 Z3092 122) 124),Z4691⟩,⟨⟨Z1158,(R Z5592 u90 90),Z1158,Z1158⟩,⟨Z2189,(R (R Z7462 u16 16) u80 80),Z2189,Z2189⟩,Z3542,Z4864⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z5046,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1416,Z5742,Z1416,Z1416⟩,(R (R Z2483 u80 80) u110 110),Z3882⟩,⟨⟨Z544,(R Z5293 u106 106),Z544,Z544⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R Z6781 u16 16) u80 80),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,(R Z2810 u39 39),Z4495⟩,⟨⟨Z979,Z5502,Z979,Z979⟩,⟨Z1860,(R Z7352 u128 128),Z1860,Z1860⟩,Z3272,Z4773⟩,⟨⟨Z1198,(R (R Z5624 u90 90) u102 102),Z1198,Z1198⟩,⟨Z2239,Z7595,Z2239,Z2239⟩,Z3596,Z4922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4970 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1234 84),Z5662,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u124 Z2287 124),Z7735,(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3707⟩,⟨⟨(R Z348 u103 103),Z5234,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u29 Z1475 29),(R (R (R Z5790 u39 39) u102 102) u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u49 Z2578 49),Z4065⟩,⟨⟨(R (R Z587 u10 10) u16 16),(R (R Z5434 u90 90) u102 102),(R (R Z587 u10 10) u16 16),(R (R Z587 u10 10) u16 16)⟩,⟨Z1765,Z6863,Z1765,Z1765⟩,(R u118 Z2869 118),(R (R (R Z4591 u39 39) u102 102) u103 103)⟩,⟨⟨(R u84 Z1037 84),Z5536,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z2043,(R (R Z7421 u16 16) u80 80),Z2043,Z2043⟩,Z3394,(R Z4817 u102 102)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4996,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1261 29),Z5694,(R u29 Z1261 29),(R u29 Z1261 29)⟩,(R u45 Z2330 45),Z3756⟩,⟨⟨(R u70 Z391 70),Z5253,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u29 Z1557 29),(R (R Z5824 u39 39) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2626,(R (R Z4224 u39 39) u103 103)⟩,⟨⟨(R Z748 u16 16),(R (R Z5456 u39 39) u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1823,(R Z7136 u128 128),Z1823,Z1823⟩,(R u124 Z3032 124),(R (R Z4635 u39 39) u103 103)⟩,⟨⟨(R Z1117 u54 54),(R (R Z5565 u39 39) u103 103),(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨(R Z2081 u103 103),(R (R Z7444 u16 16) u80 80),(R Z2081 u103 103),(R Z2081 u103 103)⟩,Z3501,(R (R Z4841 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z5022 u102 102) u106 106),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1390,(R Z5724 u102 102),Z1390,Z1390⟩,(R Z2433 u103 103),Z3825⟩,⟨⟨Z518,(R (R (R Z5277 u39 39) u102 102) u103 103),Z518,Z518⟩,⟨(R u93 Z1595 93),(R (R Z6321 u16 16) u80 80),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u118 (R u113 Z2714 113) 118),Z4378⟩,⟨⟨Z901,(R Z5480 u102 102),Z901,Z901⟩,⟨Z1845,(R (R Z7305 u16 16) u80 80),Z1845,Z1845⟩,(R (R u124 Z3103 124) u128 128),Z4718⟩,⟨⟨Z1169,(R (R Z5599 u90 90) u102 102),Z1169,Z1169⟩,⟨Z2205,(R (R Z7472 u16 16) u80 80),Z2205,Z2205⟩,Z3566,(R Z4871 u102 102)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z5209 u90 90),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1445,(R (R (R Z5753 u39 39) u102 102) u103 103),Z1445,Z1445⟩,(R u49 Z2490 49),Z3990⟩,⟨⟨Z548,Z5299,Z548,Z548⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6786 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2828,(R (R Z4523 u39 39) u103 103)⟩,⟨⟨(R u84 Z1019 84),(R (R (R Z5513 u39 39) u90 90) u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1867,Z7362,Z1867,Z1867⟩,Z3319,Z4780⟩,⟨⟨Z1203,(R (R (R Z5628 u39 39) u90 90) u103 103),Z1203,Z1203⟩,⟨Z2243,Z7645,Z2243,Z2243⟩,Z3616,Z4926⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20458 ok20458)
